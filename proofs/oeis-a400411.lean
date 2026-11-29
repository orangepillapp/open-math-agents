import OMAStatements.S_oeis_a400411

namespace OMA.A400411

open OMA.S_oeis_a400411

private def deal : Position :=
  ([19,15,11,7,3,34,20,21,16,17,12,13,8,9,4,5,1],
   [26,32,27,33,28,22,18,29,14,23,10,30,6,24,2,31,25])

private def cycle : Position :=
  ([34,20,21,16,17,12,13,8,9,4,5,1],
   [22,18,29,14,23,10,30,6,24,2,31,25,26,19,32,15,27,11,33,7,28,3])

private theorem certified_deal : ordinary 34 deal := by
  unfold ordinary legal
  decide

private theorem entry : after 5 deal = cycle := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
private theorem certified_return : returns cycle 2160 := by
  unfold returns
  decide

private theorem mixed_runs : ¬spiveyType cycle := by
  rintro ⟨k,hk⟩
  have h1 := hk 1 1 (by unfold completeRun; decide)
  have h2 := hk 9 2 (by unfold completeRun; decide)
  omega

private theorem size_excluded : ¬listedSize 34 := by
  rintro ⟨m,v,hm,hmod,hv,he⟩
  have hsv : v=1 := by
    by_contra hn
    have hp : (4:ℕ) ∣ 2^v := pow_dvd_pow 2 (by omega : 2≤v)
    have hd : 4 ∣ m * 2^v := dvd_mul_of_dvd_right hp m
    have hbad : 4 ∣ (34:ℕ) := he.symm ▸ hd
    exact (by decide : ¬ (4:ℕ) ∣ 34) hbad
  subst v
  change 34 = m*2 at he
  omega

end OMA.A400411

open OMA.S_oeis_a400411 OMA.A400411 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a400411.main) := by
  intro h
  apply size_excluded
  have hret : returns (after 5 deal) 2160 := by simpa only [entry] using certified_return
  have hnot : ¬spiveyType (after 5 deal) := by simpa only [entry] using mixed_runs
  exact h.1 34 deal 5 2160 certified_deal hret hnot

