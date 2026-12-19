import OMAReductions.R_oeis_a393460_R1_H2_R1

/-! `C x` says `2 ≤ x < 100 ^ 2` and `x` is coprime to `(min (x - 1) 99)!`; then `x` is prime, as its least
prime factor would divide that factorial. For each odd `n` one of the listed primes `p` works. -/

private def C (x : ℕ) : Bool := 2 ≤ x && x < 10000 && Nat.gcd x (min (x - 1) 99).factorial == 1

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
  rcases le_total x 100 with h5 | h5
  · rw [min_eq_left (by omega), Nat.sub_add_cancel (by omega)]
    nlinarith
  · rw [min_eq_right (by omega)]
    omega

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_oeis_a393460_R1_H2_R1.H3 := by
  have : ∀ i < 1500, ∃ p ∈ [4999, 4943, 2, 4957, 4751, 3967, 3, 4937, 4951, 3919, 4889, 4993, 3719, 4003, 4547, 4969, 3257, 4561, 1607, 61, 4931, 3767, 1153, 1151, 4177, 2999, 3049, 3881, 863, 1063, 5, 7, 2129], C p ∧ p < 5000 ∧
      (6001 + 2 * i - p) % 10 ≠ 0 ∧ C (OMA.S_oeis_a393460.reverseDigits (6001 + 2 * i - p)) := by
    decide +kernel
  intro n _ _ ⟨j, hj⟩
  obtain ⟨p, -, h1, h0, h2, h3⟩ := this (j - 3000) (by omega)
  rw [show 6001 + 2 * (j - 3000) = n by omega] at h2 h3
  exact ⟨p, by unfold OMA.S_oeis_a393460.IsWitness; exact ⟨pC h1, by omega, h2, pC h3⟩⟩
