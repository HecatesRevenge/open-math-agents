import OMAReductions.R_oeis_a307818_R1_H2_R1

/-! A number `2 ≤ n < (m + 1) ^ 2` coprime to `m!` is prime: its least prime factor would be at most `m`.
For each `k` the kernel finds an odd prime `p` (coprime to `(p - 1)!`) with `2 * k - p` coprime to `367!`. -/

private theorem pr {n m : ℕ} (h : 2 ≤ n) (h' : n < (m + 1) ^ 2) (hc : Nat.gcd n m.factorial = 1) :
    n.Prime := by
  by_contra hp
  have := Nat.minFac_sq_le_self (by omega) hp
  have h2 := Nat.minFac_prime (show n ≠ 1 by omega)
  have h3 : n.minFac ≤ m := by nlinarith [h2.two_le]
  have := Nat.dvd_gcd (Nat.minFac_dvd n) (Nat.dvd_factorial h2.pos h3)
  rw [hc] at this
  exact h2.one_lt.ne' (Nat.dvd_one.mp this)

theorem OMA.solution : OMA.R_oeis_a307818_R1_H2_R1.H3 := by
  have : ∀ i < 2500, ∃ p ∈ List.range' 3 120 2, 2 ≤ p ∧ p < 361 ∧ Nat.gcd p (p - 1).factorial = 1 ∧
      Nat.gcd (2 * (65001 + i) - p) (Nat.factorial 367) = 1 := by
    decide +kernel
  intro k _ _
  obtain ⟨p, -, h1, h2, h3, h4⟩ := this (k - 65001) (by omega)
  rw [show 65001 + (k - 65001) = k by omega] at h4
  exact ⟨p, _, pr h1 (by rw [Nat.sub_add_cancel (by omega)]; nlinarith) h3, pr (by omega) (by norm_num; omega) h4,
    by omega, by nlinarith [Nat.sub_add_cancel (show 2 ≤ 2 * k by omega)]⟩
