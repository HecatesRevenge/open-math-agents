import OMAReductions.R_BealConjecture_beal_conjecture_R1_H2_R1_H1_R1_H4_R1_H2_R1

-- Step BealConjecture.beal_conjecture.R1.H2.R1.H1.R1.H4.R1.H2.R1.H1: hypothesis H1 of reduction BealConjecture.beal_conjecture.R1.H2.R1.H1.R1.H4.R1.H2.R1
-- Credit: @Anthial

/-! Mod 8: odd fourth powers are `1 (mod 8)`, so `A^4 + B^4 ≡ 2 (mod 8)`. An odd `C` makes `C^p`
odd; an even `C` makes `8 ∣ C^3 ∣ C^p` since `p ≥ 3`. Either way `C^p ≢ 2 (mod 8)`. -/

theorem OMA.solution :
    OMA.R_BealConjecture_beal_conjecture_R1_H2_R1_H1_R1_H4_R1_H2_R1.H1 := by
  intro A B C p _ _ _ hp _ _ hA hB h
  have k : ∀ x, x % 2 = 1 → x ^ 4 % 8 = 1 := fun x hx => by
    rcases (by omega : x % 8 = 1 ∨ x % 8 = 3 ∨ x % 8 = 5 ∨ x % 8 = 7) with h | h | h | h <;>
      simp [Nat.pow_mod, h]
  have := k A hA
  have := k B hB
  rcases Nat.even_or_odd C with ⟨m, rfl⟩ | hC
  · have : 8 ∣ (m + m) ^ p := (Dvd.intro (m ^ 3) (by ring)).trans (pow_dvd_pow _ hp)
    omega
  · have : C ^ p % 2 = 1 := Nat.odd_iff.mp hC.pow
    omega
