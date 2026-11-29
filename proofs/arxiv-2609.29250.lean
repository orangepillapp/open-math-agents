import OMAStatements.S_arxiv_2609_29250
import Mathlib

-- Proof of the thirty-four families of arXiv:2609.29250 (Xiaoping Xu): each family is a
-- polynomial identity 4 n₁ Y₁ Y₂ = n Y₁ Y₂ + n₁ (Y₁ + Y₂) with n₁ = 6m + k and n = 24m + 1.

namespace OMA.Proof_arxiv_2609_29250

open OMA.S_arxiv_2609_29250

theorem wild_of (m k Y1 Y2 : ℤ) (hN : 0 < 24 * m + 1) (hn : 0 < 6 * m + k) (h1 : 0 < Y1)
    (h2 : 0 < Y2)
    (h : 4 * (6 * m + k) * Y1 * Y2 = (24 * m + 1) * Y1 * Y2 + (6 * m + k) * Y2 + (6 * m + k) * Y1) :
    WildSolution m k Y1 Y2 := by
  unfold WildSolution
  have hN' : (24 * (m : ℚ) + 1) ≠ 0 := by exact_mod_cast hN.ne'
  have hn' : (6 * (m : ℚ) + k) ≠ 0 := by exact_mod_cast hn.ne'
  have h1' : (Y1 : ℚ) ≠ 0 := by exact_mod_cast h1.ne'
  have h2' : (Y2 : ℚ) ≠ 0 := by exact_mod_cast h2.ne'
  have hq : (4 : ℚ) * (6 * m + k) * Y1 * Y2 =
      (24 * m + 1) * Y1 * Y2 + (6 * m + k) * Y2 + (6 * m + k) * Y1 := by exact_mod_cast h
  rw [div_add_div _ _ hn' (mul_ne_zero h1' hN'),
    div_add_div _ _ (mul_ne_zero hn' (mul_ne_zero h1' hN')) (mul_ne_zero h2' hN'),
    div_eq_div_iff hN' (mul_ne_zero (mul_ne_zero hn' (mul_ne_zero h1' hN')) (mul_ne_zero h2' hN'))]
  linear_combination (24 * (m : ℚ) + 1) ^ 2 * hq

theorem main_proof :
    -- Theorem 3.1: m as in (3.6)
    (∀ ℓ c : ℕ, 0 < ℓ → 0 < 5*(ℓ:ℤ)-1+(c:ℤ)*(6*(ℓ:ℤ)-1) → WildSolution (5*(ℓ:ℤ)-1+(c:ℤ)*(6*(ℓ:ℤ)-1)) 1 (2*(ℓ:ℤ)*(6*(c:ℤ)+5)) (2*(ℓ:ℤ)*(6*(c:ℤ)+5)*(6*(ℓ:ℤ)-1))) ∧
    -- Theorem 3.2: m as in (3.14)
    (∀ r c : ℕ, 0 < r → 0 < 28*(r:ℤ)-1+(c:ℤ)*(42*(r:ℤ)-1) → WildSolution (28*(r:ℤ)-1+(c:ℤ)*(42*(r:ℤ)-1)) 2 (12*(r:ℤ)*(3*(c:ℤ)+2)) (12*(r:ℤ)*(3*(c:ℤ)+2)*(42*(r:ℤ)-1))) ∧
    -- Theorem 3.2: m as in (3.19)
    (∀ r c : ℕ, 0 < 14*(r:ℤ)+4+(c:ℤ)*(42*(r:ℤ)+13) → WildSolution (14*(r:ℤ)+4+(c:ℤ)*(42*(r:ℤ)+13)) 2 (4*(3*(r:ℤ)+1)*(3*(c:ℤ)+1)) (4*(3*(r:ℤ)+1)*(3*(c:ℤ)+1)*(42*(r:ℤ)+13))) ∧
    -- Theorem 3.2: m as in (3.26)
    (∀ r c : ℕ, 0 < 7*(r:ℤ)+3+(c:ℤ)*(21*(r:ℤ)+10) → WildSolution (7*(r:ℤ)+3+(c:ℤ)*(21*(r:ℤ)+10)) 2 (3*(2*(r:ℤ)+1)*(3*(c:ℤ)+1)) (6*(2*(r:ℤ)+1)*(3*(c:ℤ)+1)*(21*(r:ℤ)+10))) ∧
    -- Theorem 3.2: m as in (3.32)
    (∀ r c : ℕ, 0 < 14*(r:ℤ)+11+(c:ℤ)*(21*(r:ℤ)+17) → WildSolution (14*(r:ℤ)+11+(c:ℤ)*(21*(r:ℤ)+17)) 2 ((6*(r:ℤ)+5)*(3*(c:ℤ)+2)) (2*(6*(r:ℤ)+5)*(3*(c:ℤ)+2)*(21*(r:ℤ)+17))) ∧
    -- Theorem 3.2: m as in (3.40)
    (∀ r c : ℕ, 0 < r → 0 < 28*(r:ℤ)+3+(c:ℤ)*(42*(r:ℤ)+5) → WildSolution (28*(r:ℤ)+3+(c:ℤ)*(42*(r:ℤ)+5)) 2 (2*(6*(r:ℤ)+1)*(3*(c:ℤ)+2)) ((6*(r:ℤ)+1)*(3*(c:ℤ)+2)*(42*(r:ℤ)+5))) ∧
    -- Theorem 3.2: m as in (3.45)
    (∀ r c : ℕ, 0 < 14*(r:ℤ)+6+(c:ℤ)*(42*(r:ℤ)+19) → WildSolution (14*(r:ℤ)+6+(c:ℤ)*(42*(r:ℤ)+19)) 2 (6*(2*(r:ℤ)+1)*(3*(c:ℤ)+1)) (3*(2*(r:ℤ)+1)*(3*(c:ℤ)+1)*(42*(r:ℤ)+19))) ∧
    -- Theorem 3.3: m as in (3.52)
    (∀ r c : ℕ, 0 < 11*(r:ℤ)+3+(c:ℤ)*(22*(r:ℤ)+7) → WildSolution (11*(r:ℤ)+3+(c:ℤ)*(22*(r:ℤ)+7)) 3 (2*(3*(r:ℤ)+1)*(2*(c:ℤ)+1)) (6*(3*(r:ℤ)+1)*(2*(c:ℤ)+1)*(22*(r:ℤ)+7))) ∧
    -- Theorem 3.3: m as in (3.58)
    (∀ r c : ℕ, 0 < r → 0 < 33*(r:ℤ)-1+(c:ℤ)*(66*(r:ℤ)-1) → WildSolution (33*(r:ℤ)-1+(c:ℤ)*(66*(r:ℤ)-1)) 3 (18*(r:ℤ)*(2*(c:ℤ)+1)) (18*(r:ℤ)*(2*(c:ℤ)+1)*(66*(r:ℤ)-1))) ∧
    -- Theorem 3.3: m as in (3.64)
    (∀ r c : ℕ, 0 < 33*(r:ℤ)+21+(c:ℤ)*(66*(r:ℤ)+43) → WildSolution (33*(r:ℤ)+21+(c:ℤ)*(66*(r:ℤ)+43)) 3 (6*(3*(r:ℤ)+2)*(2*(c:ℤ)+1)) (6*(3*(r:ℤ)+2)*(2*(c:ℤ)+1)*(66*(r:ℤ)+43))) ∧
    -- Theorem 3.3: m as in (3.71)
    (∀ r c : ℕ, 0 < r → 0 < 33*(r:ℤ)+9+(c:ℤ)*(66*(r:ℤ)+19) → WildSolution (33*(r:ℤ)+9+(c:ℤ)*(66*(r:ℤ)+19)) 3 (6*(3*(r:ℤ)+1)*(2*(c:ℤ)+1)) (2*(3*(r:ℤ)+1)*(2*(c:ℤ)+1)*(66*(r:ℤ)+19))) ∧
    -- Theorem 3.3: m as in (3.77)
    (∀ r c : ℕ, 0 < r → 0 < 33*(r:ℤ)+20+(c:ℤ)*(66*(r:ℤ)+41) → WildSolution (33*(r:ℤ)+20+(c:ℤ)*(66*(r:ℤ)+41)) 3 (6*(3*(r:ℤ)+2)*(2*(c:ℤ)+1)) (2*(3*(r:ℤ)+2)*(2*(c:ℤ)+1)*(66*(r:ℤ)+41))) ∧
    -- Theorem 3.4: m as in (3.83)
    (∀ ℓ c : ℕ, 0 < ℓ → 0 < 10*(ℓ:ℤ)-1+(c:ℤ)*(30*(ℓ:ℤ)-1) → WildSolution (10*(ℓ:ℤ)-1+(c:ℤ)*(30*(ℓ:ℤ)-1)) 4 (4*(ℓ:ℤ)*(3*(c:ℤ)+1)) (4*(ℓ:ℤ)*(3*(c:ℤ)+1)*(30*(ℓ:ℤ)-1))) ∧
    -- Theorem 3.4: m as in (3.89)
    (∀ ℓ c : ℕ, 0 < ℓ → 0 < 10*(ℓ:ℤ)+4+(c:ℤ)*(15*(ℓ:ℤ)+7) → WildSolution (10*(ℓ:ℤ)+4+(c:ℤ)*(15*(ℓ:ℤ)+7)) 4 ((2*(ℓ:ℤ)+1)*(3*(c:ℤ)+2)) (2*(2*(ℓ:ℤ)+1)*(3*(c:ℤ)+2)*(15*(ℓ:ℤ)+7))) ∧
    -- Theorem 3.4: m as in (3.95)
    (∀ ℓ c : ℕ, 0 < ℓ → 0 < 20*(ℓ:ℤ)+8+(c:ℤ)*(30*(ℓ:ℤ)+13) → WildSolution (20*(ℓ:ℤ)+8+(c:ℤ)*(30*(ℓ:ℤ)+13)) 4 (2*(2*(ℓ:ℤ)+1)*(3*(c:ℤ)+2)) ((2*(ℓ:ℤ)+1)*(3*(c:ℤ)+2)*(30*(ℓ:ℤ)+13))) ∧
    -- Theorem 3.5: m as in (3.103)
    (∀ r c : ℕ, 0 < r → 0 < 19*(r:ℤ)-1+(c:ℤ)*(114*(r:ℤ)-1) → WildSolution (19*(r:ℤ)-1+(c:ℤ)*(114*(r:ℤ)-1)) 5 (6*(r:ℤ)*(6*(c:ℤ)+1)) (6*(r:ℤ)*(6*(c:ℤ)+1)*(114*(r:ℤ)-1))) ∧
    -- Theorem 3.5: m as in (3.109)
    (∀ r c : ℕ, 0 < 95*(r:ℤ)+30+(c:ℤ)*(114*(r:ℤ)+37) → WildSolution (95*(r:ℤ)+30+(c:ℤ)*(114*(r:ℤ)+37)) 5 (2*(3*(r:ℤ)+1)*(6*(c:ℤ)+5)) (2*(3*(r:ℤ)+1)*(6*(c:ℤ)+5)*(114*(r:ℤ)+37))) ∧
    -- Theorem 4.1: m as in (4.5)
    (∀ r c : ℕ, 0 < 46*(r:ℤ)+14+(c:ℤ)*(46*(r:ℤ)+15) → WildSolution (46*(r:ℤ)+14+(c:ℤ)*(46*(r:ℤ)+15)) 6 (4*(3*(r:ℤ)+1)*((c:ℤ)+1)) (12*(3*(r:ℤ)+1)*((c:ℤ)+1)*(46*(r:ℤ)+15))) ∧
    -- Theorem 4.1: m as in (4.11)
    (∀ r c : ℕ, 0 < r → 0 < 138*(r:ℤ)-2+(c:ℤ)*(138*(r:ℤ)-1) → WildSolution (138*(r:ℤ)-2+(c:ℤ)*(138*(r:ℤ)-1)) 6 (36*(r:ℤ)*((c:ℤ)+1)) (36*(r:ℤ)*((c:ℤ)+1)*(138*(r:ℤ)-1))) ∧
    -- Theorem 4.1: m as in (4.17)
    (∀ r c : ℕ, 0 < 138*(r:ℤ)+90+(c:ℤ)*(138*(r:ℤ)+91) → WildSolution (138*(r:ℤ)+90+(c:ℤ)*(138*(r:ℤ)+91)) 6 (12*(3*(r:ℤ)+2)*((c:ℤ)+1)) (12*(3*(r:ℤ)+2)*((c:ℤ)+1)*(138*(r:ℤ)+91))) ∧
    -- Theorem 4.1: m as in (4.24)
    (∀ r c : ℕ, 0 < 138*(r:ℤ)+42+(c:ℤ)*(138*(r:ℤ)+43) → WildSolution (138*(r:ℤ)+42+(c:ℤ)*(138*(r:ℤ)+43)) 6 (12*(3*(r:ℤ)+1)*((c:ℤ)+1)) (4*(3*(r:ℤ)+1)*((c:ℤ)+1)*(138*(r:ℤ)+43))) ∧
    -- Theorem 4.1: m as in (4.30)
    (∀ r c : ℕ, 0 < 138*(r:ℤ)+88+(c:ℤ)*(138*(r:ℤ)+89) → WildSolution (138*(r:ℤ)+88+(c:ℤ)*(138*(r:ℤ)+89)) 6 (12*(3*(r:ℤ)+2)*((c:ℤ)+1)) (4*(3*(r:ℤ)+2)*((c:ℤ)+1)*(138*(r:ℤ)+89))) ∧
    -- Theorem 4.2: m as in (4.37)
    (∀ r c : ℕ, 0 < 23*(r:ℤ)+18+(c:ℤ)*(23*(r:ℤ)+19) → WildSolution (23*(r:ℤ)+18+(c:ℤ)*(23*(r:ℤ)+19)) 6 ((6*(r:ℤ)+5)*((c:ℤ)+1)) (6*(6*(r:ℤ)+5)*((c:ℤ)+1)*(23*(r:ℤ)+19))) ∧
    -- Theorem 4.2: m as in (4.43)
    (∀ r c : ℕ, 0 < r → 0 < 69*(r:ℤ)+10+(c:ℤ)*(69*(r:ℤ)+11) → WildSolution (69*(r:ℤ)+10+(c:ℤ)*(69*(r:ℤ)+11)) 6 (3*(6*(r:ℤ)+1)*((c:ℤ)+1)) (6*(6*(r:ℤ)+1)*((c:ℤ)+1)*(69*(r:ℤ)+11))) ∧
    -- Theorem 4.2: m as in (4.49)
    (∀ r c : ℕ, 0 < r → 0 < 69*(r:ℤ)+33+(c:ℤ)*(69*(r:ℤ)+34) → WildSolution (69*(r:ℤ)+33+(c:ℤ)*(69*(r:ℤ)+34)) 6 (9*(2*(r:ℤ)+1)*((c:ℤ)+1)) (18*(2*(r:ℤ)+1)*((c:ℤ)+1)*(69*(r:ℤ)+34))) ∧
    -- Theorem 4.2: m as in (4.56)
    (∀ r c : ℕ, 0 < r → 0 < 46*(r:ℤ)+6+(c:ℤ)*(46*(r:ℤ)+7) → WildSolution (46*(r:ℤ)+6+(c:ℤ)*(46*(r:ℤ)+7)) 6 (2*(6*(r:ℤ)+1)*((c:ℤ)+1)) (3*(6*(r:ℤ)+1)*((c:ℤ)+1)*(46*(r:ℤ)+7))) ∧
    -- Theorem 4.2: m as in (4.62)
    (∀ r c : ℕ, 0 < 138*(r:ℤ)+66+(c:ℤ)*(138*(r:ℤ)+67) → WildSolution (138*(r:ℤ)+66+(c:ℤ)*(138*(r:ℤ)+67)) 6 (18*(2*(r:ℤ)+1)*((c:ℤ)+1)) (9*(2*(r:ℤ)+1)*((c:ℤ)+1)*(138*(r:ℤ)+67))) ∧
    -- Theorem 4.2: m as in (4.88)
    (∀ s t : ℕ, 0 < 73+74*(t:ℤ)+92*(s:ℤ)*((t:ℤ)+1) → WildSolution (73+74*(t:ℤ)+92*(s:ℤ)*((t:ℤ)+1)) 6 (4*(6*(s:ℤ)+5)*((t:ℤ)+1)) (3*(6*(s:ℤ)+5)*((t:ℤ)+1)*(46*(s:ℤ)+37))) ∧
    -- Theorem 4.2: m as in (4.92)
    (∀ ℓ t : ℕ, 0 < ℓ ∧ ¬ 3 ∣ 46 * ℓ + 19 → 0 < 37+38*(t:ℤ)+92*(ℓ:ℤ)*((t:ℤ)+1) → WildSolution (37+38*(t:ℤ)+92*(ℓ:ℤ)*((t:ℤ)+1)) 6 (12*(2*(ℓ:ℤ)+1)*((t:ℤ)+1)) (3*(2*(ℓ:ℤ)+1)*((t:ℤ)+1)*(46*(ℓ:ℤ)+19))) ∧
    -- Theorem 4.2: m as in (4.68)
    (∀ r c : ℕ, 0 < 138*(r:ℤ)+112+(c:ℤ)*(138*(r:ℤ)+113) → WildSolution (138*(r:ℤ)+112+(c:ℤ)*(138*(r:ℤ)+113)) 6 (6*(6*(r:ℤ)+5)*((c:ℤ)+1)) (3*(6*(r:ℤ)+5)*((c:ℤ)+1)*(138*(r:ℤ)+113))) ∧
    -- Theorem 4.2: m as in (4.75)
    (∀ r c : ℕ, 0 < r → 0 < 69*(r:ℤ)+9+(c:ℤ)*(69*(r:ℤ)+10) → WildSolution (69*(r:ℤ)+9+(c:ℤ)*(69*(r:ℤ)+10)) 6 (3*(6*(r:ℤ)+1)*((c:ℤ)+1)) (2*(6*(r:ℤ)+1)*((c:ℤ)+1)*(69*(r:ℤ)+10))) ∧
    -- Theorem 4.2: m as in (4.81)
    (∀ r c : ℕ, 0 < r → 0 < 69*(r:ℤ)+55+(c:ℤ)*(69*(r:ℤ)+56) → WildSolution (69*(r:ℤ)+55+(c:ℤ)*(69*(r:ℤ)+56)) 6 (3*(6*(r:ℤ)+5)*((c:ℤ)+1)) (2*(6*(r:ℤ)+5)*((c:ℤ)+1)*(69*(r:ℤ)+56))) ∧
    -- Theorem 4.2: m as in (4.98)
    (∀ r c : ℕ, 0 < r → 0 < 138*(r:ℤ)+16+(c:ℤ)*(138*(r:ℤ)+17) → WildSolution (138*(r:ℤ)+16+(c:ℤ)*(138*(r:ℤ)+17)) 6 (6*(6*(r:ℤ)+1)*((c:ℤ)+1)) ((6*(r:ℤ)+1)*((c:ℤ)+1)*(138*(r:ℤ)+17))) ∧
    -- Theorem 4.2: m as in (4.104)
    (∀ r c : ℕ, 0 < r → 0 < 138*(r:ℤ)+108+(c:ℤ)*(138*(r:ℤ)+109) → WildSolution (138*(r:ℤ)+108+(c:ℤ)*(138*(r:ℤ)+109)) 6 (6*(6*(r:ℤ)+5)*((c:ℤ)+1)) ((6*(r:ℤ)+5)*((c:ℤ)+1)*(138*(r:ℤ)+109))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ℓ c h -
    obtain ⟨ℓ, rfl⟩ : ∃ x : ℕ, ℓ = x + 1 := ⟨ℓ - 1, by omega⟩
    clear h
    push_cast
    exact wild_of _ _ _ _ (by ring_nf; positivity) (by ring_nf; positivity)
      (by ring_nf; positivity) (by ring_nf; positivity) (by ring)
  · rintro r c h -
    obtain ⟨r, rfl⟩ : ∃ x : ℕ, r = x + 1 := ⟨r - 1, by omega⟩
    clear h
    push_cast
    exact wild_of _ _ _ _ (by ring_nf; positivity) (by ring_nf; positivity)
      (by ring_nf; positivity) (by ring_nf; positivity) (by ring)
  · rintro r c -
    exact wild_of _ _ _ _ (by ring_nf; positivity) (by ring_nf; positivity)
      (by ring_nf; positivity) (by ring_nf; positivity) (by ring)
  · rintro r c -
    exact wild_of _ _ _ _ (by ring_nf; positivity) (by ring_nf; positivity)
      (by ring_nf; positivity) (by ring_nf; positivity) (by ring)
  · rintro r c -
    exact wild_of _ _ _ _ (by ring_nf; positivity) (by ring_nf; positivity)
      (by ring_nf; positivity) (by ring_nf; positivity) (by ring)
  · rintro r c h -
    obtain ⟨r, rfl⟩ : ∃ x : ℕ, r = x + 1 := ⟨r - 1, by omega⟩
    clear h
    push_cast
    exact wild_of _ _ _ _ (by ring_nf; positivity) (by ring_nf; positivity)
      (by ring_nf; positivity) (by ring_nf; positivity) (by ring)
  · rintro r c -
    exact wild_of _ _ _ _ (by ring_nf; positivity) (by ring_nf; positivity)
      (by ring_nf; positivity) (by ring_nf; positivity) (by ring)
  · rintro r c -
    exact wild_of _ _ _ _ (by ring_nf; positivity) (by ring_nf; positivity)
      (by ring_nf; positivity) (by ring_nf; positivity) (by ring)
  · rintro r c h -
    obtain ⟨r, rfl⟩ : ∃ x : ℕ, r = x + 1 := ⟨r - 1, by omega⟩
    clear h
    push_cast
    exact wild_of _ _ _ _ (by ring_nf; positivity) (by ring_nf; positivity)
      (by ring_nf; positivity) (by ring_nf; positivity) (by ring)
  · rintro r c -
    exact wild_of _ _ _ _ (by ring_nf; positivity) (by ring_nf; positivity)
      (by ring_nf; positivity) (by ring_nf; positivity) (by ring)
  · rintro r c h -
    obtain ⟨r, rfl⟩ : ∃ x : ℕ, r = x + 1 := ⟨r - 1, by omega⟩
    clear h
    push_cast
    exact wild_of _ _ _ _ (by ring_nf; positivity) (by ring_nf; positivity)
      (by ring_nf; positivity) (by ring_nf; positivity) (by ring)
  · rintro r c h -
    obtain ⟨r, rfl⟩ : ∃ x : ℕ, r = x + 1 := ⟨r - 1, by omega⟩
    clear h
    push_cast
    exact wild_of _ _ _ _ (by ring_nf; positivity) (by ring_nf; positivity)
      (by ring_nf; positivity) (by ring_nf; positivity) (by ring)
  · rintro ℓ c h -
    obtain ⟨ℓ, rfl⟩ : ∃ x : ℕ, ℓ = x + 1 := ⟨ℓ - 1, by omega⟩
    clear h
    push_cast
    exact wild_of _ _ _ _ (by ring_nf; positivity) (by ring_nf; positivity)
      (by ring_nf; positivity) (by ring_nf; positivity) (by ring)
  · rintro ℓ c h -
    obtain ⟨ℓ, rfl⟩ : ∃ x : ℕ, ℓ = x + 1 := ⟨ℓ - 1, by omega⟩
    clear h
    push_cast
    exact wild_of _ _ _ _ (by ring_nf; positivity) (by ring_nf; positivity)
      (by ring_nf; positivity) (by ring_nf; positivity) (by ring)
  · rintro ℓ c h -
    obtain ⟨ℓ, rfl⟩ : ∃ x : ℕ, ℓ = x + 1 := ⟨ℓ - 1, by omega⟩
    clear h
    push_cast
    exact wild_of _ _ _ _ (by ring_nf; positivity) (by ring_nf; positivity)
      (by ring_nf; positivity) (by ring_nf; positivity) (by ring)
  · rintro r c h -
    obtain ⟨r, rfl⟩ : ∃ x : ℕ, r = x + 1 := ⟨r - 1, by omega⟩
    clear h
    push_cast
    exact wild_of _ _ _ _ (by ring_nf; positivity) (by ring_nf; positivity)
      (by ring_nf; positivity) (by ring_nf; positivity) (by ring)
  · rintro r c -
    exact wild_of _ _ _ _ (by ring_nf; positivity) (by ring_nf; positivity)
      (by ring_nf; positivity) (by ring_nf; positivity) (by ring)
  · rintro r c -
    exact wild_of _ _ _ _ (by ring_nf; positivity) (by ring_nf; positivity)
      (by ring_nf; positivity) (by ring_nf; positivity) (by ring)
  · rintro r c h -
    obtain ⟨r, rfl⟩ : ∃ x : ℕ, r = x + 1 := ⟨r - 1, by omega⟩
    clear h
    push_cast
    exact wild_of _ _ _ _ (by ring_nf; positivity) (by ring_nf; positivity)
      (by ring_nf; positivity) (by ring_nf; positivity) (by ring)
  · rintro r c -
    exact wild_of _ _ _ _ (by ring_nf; positivity) (by ring_nf; positivity)
      (by ring_nf; positivity) (by ring_nf; positivity) (by ring)
  · rintro r c -
    exact wild_of _ _ _ _ (by ring_nf; positivity) (by ring_nf; positivity)
      (by ring_nf; positivity) (by ring_nf; positivity) (by ring)
  · rintro r c -
    exact wild_of _ _ _ _ (by ring_nf; positivity) (by ring_nf; positivity)
      (by ring_nf; positivity) (by ring_nf; positivity) (by ring)
  · rintro r c -
    exact wild_of _ _ _ _ (by ring_nf; positivity) (by ring_nf; positivity)
      (by ring_nf; positivity) (by ring_nf; positivity) (by ring)
  · rintro r c h -
    obtain ⟨r, rfl⟩ : ∃ x : ℕ, r = x + 1 := ⟨r - 1, by omega⟩
    clear h
    push_cast
    exact wild_of _ _ _ _ (by ring_nf; positivity) (by ring_nf; positivity)
      (by ring_nf; positivity) (by ring_nf; positivity) (by ring)
  · rintro r c h -
    obtain ⟨r, rfl⟩ : ∃ x : ℕ, r = x + 1 := ⟨r - 1, by omega⟩
    clear h
    push_cast
    exact wild_of _ _ _ _ (by ring_nf; positivity) (by ring_nf; positivity)
      (by ring_nf; positivity) (by ring_nf; positivity) (by ring)
  · rintro r c h -
    obtain ⟨r, rfl⟩ : ∃ x : ℕ, r = x + 1 := ⟨r - 1, by omega⟩
    clear h
    push_cast
    exact wild_of _ _ _ _ (by ring_nf; positivity) (by ring_nf; positivity)
      (by ring_nf; positivity) (by ring_nf; positivity) (by ring)
  · rintro r c -
    exact wild_of _ _ _ _ (by ring_nf; positivity) (by ring_nf; positivity)
      (by ring_nf; positivity) (by ring_nf; positivity) (by ring)
  · rintro s t -
    exact wild_of _ _ _ _ (by ring_nf; positivity) (by ring_nf; positivity)
      (by ring_nf; positivity) (by ring_nf; positivity) (by ring)
  · rintro ℓ t h -
    obtain ⟨ℓ, rfl⟩ : ∃ x : ℕ, ℓ = x + 1 := ⟨ℓ - 1, by omega⟩
    clear h
    push_cast
    exact wild_of _ _ _ _ (by ring_nf; positivity) (by ring_nf; positivity)
      (by ring_nf; positivity) (by ring_nf; positivity) (by ring)
  · rintro r c -
    exact wild_of _ _ _ _ (by ring_nf; positivity) (by ring_nf; positivity)
      (by ring_nf; positivity) (by ring_nf; positivity) (by ring)
  · rintro r c h -
    obtain ⟨r, rfl⟩ : ∃ x : ℕ, r = x + 1 := ⟨r - 1, by omega⟩
    clear h
    push_cast
    exact wild_of _ _ _ _ (by ring_nf; positivity) (by ring_nf; positivity)
      (by ring_nf; positivity) (by ring_nf; positivity) (by ring)
  · rintro r c h -
    obtain ⟨r, rfl⟩ : ∃ x : ℕ, r = x + 1 := ⟨r - 1, by omega⟩
    clear h
    push_cast
    exact wild_of _ _ _ _ (by ring_nf; positivity) (by ring_nf; positivity)
      (by ring_nf; positivity) (by ring_nf; positivity) (by ring)
  · rintro r c h -
    obtain ⟨r, rfl⟩ : ∃ x : ℕ, r = x + 1 := ⟨r - 1, by omega⟩
    clear h
    push_cast
    exact wild_of _ _ _ _ (by ring_nf; positivity) (by ring_nf; positivity)
      (by ring_nf; positivity) (by ring_nf; positivity) (by ring)
  · rintro r c h -
    obtain ⟨r, rfl⟩ : ∃ x : ℕ, r = x + 1 := ⟨r - 1, by omega⟩
    clear h
    push_cast
    exact wild_of _ _ _ _ (by ring_nf; positivity) (by ring_nf; positivity)
      (by ring_nf; positivity) (by ring_nf; positivity) (by ring)

end OMA.Proof_arxiv_2609_29250

open OMA.Proof_arxiv_2609_29250 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2609_29250.main := main_proof
