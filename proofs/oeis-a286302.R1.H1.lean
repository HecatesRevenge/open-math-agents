import OMAReductions.R_oeis_a286302_R1

/-! Kernel search for two powerful `v j < v k < n` (`v k = a ^ 2 * b ^ 3`) with `n - v j`, `n - v k` prime;
`C q` certifies `q` prime. -/

namespace A286302s

open OMA.S_oeis_a286302

def C (q : ℕ) : Bool := decide (2 ≤ q) && decide (q < 12321) &&
  (Nat.gcd q (Nat.factorial 110) == 1 || decide (q ≤ 110) && Nat.gcd q (q - 1).factorial == 1)

theorem C_prime {q : ℕ} (h : C q = true) : q.Prime := by
  simp only [C, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at h
  obtain ⟨⟨h0, hq⟩, h⟩ := h
  by_contra hn
  have h2 := Nat.minFac_sq_le_self (by omega) hn
  have hd := Nat.minFac_prime (show q ≠ 1 by omega)
  have h3 := hd.two_le
  have hlt : q.minFac < q := by nlinarith
  have key : ∀ k, q.minFac ≤ k → Nat.gcd q k.factorial = 1 → False := fun k hk hg => by
    have := Nat.dvd_gcd (Nat.minFac_dvd q) (Nat.dvd_factorial hd.pos hk)
    rw [hg, Nat.dvd_one] at this
    exact hd.one_lt.ne' this
  rcases h with h | ⟨-, h⟩
  · exact key 110 (by nlinarith) h
  · exact key (q - 1) (by omega) h

def v (k : ℕ) : ℕ := (k / 23 + 1) ^ 2 * (k % 23 + 1) ^ 3

theorem pw (k : ℕ) : IsPowerful (v k) := by
  refine ⟨Nat.one_le_iff_ne_zero.2 (by unfold v; positivity), fun p hp hd => ?_⟩
  unfold v at hd ⊢
  rcases (Nat.Prime.dvd_mul hp).1 hd with h | h
  · exact Dvd.dvd.mul_right (pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow h) 2) _
  · exact Dvd.dvd.mul_left ((pow_dvd_pow p (by norm_num : 2 ≤ 3)).trans
      (pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow h) 3)) _

set_option maxRecDepth 100000 in
theorem hc : (List.range' 10405 1596).all (fun n => (List.range 2530).any fun j =>
    decide (v j < n) && C (n - v j) && (List.range 2530).any fun k =>
      decide (v j < v k ∧ v k < n) && C (n - v k)) = true := by
  decide +kernel

end A286302s

open OMA.S_oeis_a286302 A286302s in
theorem OMA.solution : OMA.R_oeis_a286302_R1.H1 := by
  intro n h1 h2
  obtain ⟨j, -, h⟩ := List.any_eq_true.1 (List.all_eq_true.1 hc n (List.mem_range'_1.2 ⟨by omega, by omega⟩))
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hj, hcj⟩, h⟩ := h
  obtain ⟨k, -, h⟩ := List.any_eq_true.1 h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have hf : {m : ℕ | m < n ∧ IsPowerful m ∧ Nat.Prime (n - m)}.Finite :=
    (Set.finite_Iio n).subset fun x hx => hx.1
  have := (Set.one_lt_ncard hf).2 ⟨v j, ⟨hj, pw j, C_prime hcj⟩, v k, ⟨h.1.2, pw k, C_prime h.2⟩, by omega⟩
  exact this
