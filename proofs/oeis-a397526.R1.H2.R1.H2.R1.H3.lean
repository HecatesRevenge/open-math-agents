import OMAReductions.R_oeis_a397526_R1_H2_R1_H2_R1

/-! `C x` says `2 ≤ x < 381 ^ 2` and `x` is coprime to `(min (x - 1) 380)!`; then `x` is prime, as its least
prime factor would divide that factorial. For each `n` the kernel finds `p ≡ 5 (mod 6)` with `p`, `2p + 1`, `q = 6n - p` and `4q + 1` passing `C`. -/

private def C (x : ℕ) : Bool := 2 ≤ x && x < 145161 && Nat.gcd x (min (x - 1) 380).factorial == 1

private theorem pr {n m : ℕ} (h : 2 ≤ n) (h' : n < (m + 1) ^ 2) (hc : Nat.gcd n m.factorial = 1) :
    n.Prime := by
  by_contra hp
  have := Nat.minFac_sq_le_self (by omega) hp
  have h2 := Nat.minFac_prime (show n ≠ 1 by omega)
  have h3 : n.minFac ≤ m := by nlinarith [h2.two_le]
  have := Nat.dvd_gcd (Nat.minFac_dvd n) (Nat.dvd_factorial h2.pos h3)
  rw [hc] at this
  exact h2.one_lt.ne' (Nat.dvd_one.mp this)

private theorem pC {x : ℕ} (h : C x) : x.Prime := by
  simp only [C, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  refine pr h.1.1 ?_ h.2
  rcases le_total x 381 with h5 | h5
  · rw [min_eq_left (by omega), Nat.sub_add_cancel (by omega)]
    nlinarith
  · rw [min_eq_right (by omega)]
    omega

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_oeis_a397526_R1_H2_R1_H2_R1.H3 := by
  have : ∀ i < 2000, ∃ p ∈ List.range' 5 1320 6, C p ∧ C (2 * p + 1) ∧ p < 6 * (4001 + i) ∧
      C (6 * (4001 + i) - p) ∧ C (4 * (6 * (4001 + i) - p) + 1) := by
    decide +kernel
  intro n _ _ _
  obtain ⟨p, -, h1, h2, h0, h3, h4⟩ := this (n - 4001) (by omega)
  rw [show 4001 + (n - 4001) = n by omega] at h0 h3 h4
  exact ⟨_, _, pC h1, pC h3, by omega, pC h2, pC h4⟩
