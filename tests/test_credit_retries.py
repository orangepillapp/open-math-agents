"""Exercise retry interruption, concurrent intake and restore through the actual CLI."""
import os
from pathlib import Path
import signal
import subprocess
import sys
import tempfile
import time
import unittest

HELPER = Path(__file__).resolve().parents[1] / "tools/credit_retries.py"


class RetryRecovery(unittest.TestCase):
    def test_interrupted_batch_and_handoff(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            tool = root / "base/tools/credit.sh"
            tool.parent.mkdir(parents=True)
            tool.write_text('case "$1" in 10) exit 0;; 11) exit 1;; 12) touch "$ROOT/started"; sleep 60;; esac\n')
            inbox = root / "credit_retry.txt"
            inbox.write_text("10\n11\n12\n13\n13\n")
            (root / "credit_todo.txt").write_text("14\n10\n")
            env = {**os.environ, "ROOT": tmp, "CREDIT_RETRY_FILE": str(inbox)}
            cmd = [sys.executable, "-I", str(HELPER)]
            def snapshot():
                return subprocess.check_output([*cmd, "snapshot"], env=env, text=True)
            process = subprocess.Popen([*cmd, "retry"], env=env, start_new_session=True)
            try:
                for _ in range(200):
                    if (root / "started").exists():
                        break
                    time.sleep(0.025)
                self.assertTrue((root / "started").exists())
                with inbox.open("a") as stream:
                    stream.write("15\n")
                saved = snapshot()
                self.assertEqual(saved, "13\n15\n14\n11\n12\n")
            finally:
                if process.poll() is None:
                    os.killpg(process.pid, signal.SIGTERM)
                process.wait()
            self.assertEqual(snapshot(), saved)
            # New runners restore precisely the existing, one-number-per-line file.
            (root / "credit_attempts.log").unlink()
            (root / "credit_todo.txt").unlink()
            inbox.write_text(saved)
            self.assertEqual(snapshot(), saved)
            tool.write_text("exit 0\n")
            subprocess.run([*cmd, "retry"], env=env, check=True)
            self.assertEqual(snapshot(), "")

    def test_initial_credit_records_a_failed_file_read(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            gh = root / "gh"
            gh.write_text("#!/bin/sh\nexit 1\n")
            gh.chmod(0o755)
            pr = root / "pr.json"
            pr.write_text('{"number":17}')
            inbox = root / "credit_retry.txt"
            env = {**os.environ, "PATH": f"{root}:{os.environ['PATH']}",
                   "REPO": "owner/repo", "CREDIT_PR": str(pr), "CREDIT_FILES": "",
                   "CREDIT_RETRY_FILE": str(inbox), "MERGE_SHA": "a" * 40}
            result = subprocess.run(["bash", HELPER.with_name("credit.sh"), "17"],
                                    cwd=root, env=env)
            self.assertNotEqual(result.returncode, 0)
            self.assertEqual(inbox.read_text(), "17\n")

    def test_limit_and_retry_rotation(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            tool = root / "base/tools/credit.sh"
            tool.parent.mkdir(parents=True)
            tool.write_text('echo "$1" >> "$ROOT/started"; exit 1\n')
            inbox = root / "credit_retry.txt"
            inbox.write_text("".join(f"{n}\n" for n in range(1, 42)))
            env = {**os.environ, "ROOT": tmp, "CREDIT_RETRY_FILE": str(inbox)}
            for _ in range(2):
                subprocess.run([sys.executable, "-I", HELPER, "retry"], env=env, check=True)
            seen = (root / "started").read_text().splitlines()
            self.assertEqual(len(seen), 60)
            self.assertEqual(seen[:41], [str(n) for n in range(1, 42)])


if __name__ == "__main__":
    unittest.main()
