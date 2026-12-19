import OMAReductions.R_oeis_a072342_R1_H2_R1_H2_R1

/-! `C x` says `2 ≤ x < 522 ^ 2` and `x` is coprime to `(min (x - 1) 521)!`; then `x` is prime, as its least
prime factor would divide that factorial. For each `n` the kernel finds `k ≤ 84` with `k * reverseDigits n + 1` passing `C`. -/

private def C (x : ℕ) : Bool := 2 ≤ x && x < 272484 && Nat.gcd x (min (x - 1) 521).factorial == 1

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
  rcases le_total x 522 with h5 | h5
  · rw [min_eq_left (by omega), Nat.sub_add_cancel (by omega)]
    nlinarith
  · rw [min_eq_right (by omega)]
    omega

theorem OMA.solution : OMA.R_oeis_a072342_R1_H2_R1_H2_R1.H2 := by
  have : ∀ i < 2000, ∃ k ∈ List.range' 1 84, C (k * OMA.S_oeis_a072342.reverseDigits (5001 + i) + 1) := by
    decide +kernel
  intro n _ _
  obtain ⟨k, hk, h⟩ := this (n - 5001) (by omega)
  rw [show 5001 + (n - 5001) = n by omega] at h
  exact ⟨k, by simp at hk; omega, pC h⟩
