import OMAReductions.R_oeis_a335225_R1

/-! Kernel search for an odd prime `p ∈ (n / 2, n]` with `2 * n - p` prime; `C q` certifies `q` prime. -/

namespace A335225s

def C (q : ℕ) : Bool := decide (2 ≤ q) && decide (q < 44521) &&
  (Nat.gcd q (Nat.factorial 210) == 1 || decide (q ≤ 210) && Nat.gcd q (q - 1).factorial == 1)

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
  · exact key 210 (by nlinarith) h
  · exact key (q - 1) (by omega) h

def T (lo len : ℕ) : Bool := (List.range' lo len).all fun n =>
  (List.range' (2 * (n / 4) + 1) (n / 4 + 2) 2).any fun p =>
    decide (p % 2 = 1 ∧ p ≤ n ∧ 2 * n - 2 * p < n) && C p && C (2 * n - p)

set_option maxRecDepth 100000 in
theorem h0 : T 3 5500 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h1 : T 5503 5500 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h2 : T 11003 5500 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h3 : T 16503 5498 = true := by decide +kernel

theorem key {lo len n : ℕ} (hT : T lo len = true) (h1 : lo ≤ n) (h2 : n < lo + len) :
    1 ≤ OMA.S_oeis_a335225.a n := by
  obtain ⟨p, -, h⟩ := List.any_eq_true.1 (List.all_eq_true.1 hT n (List.mem_range'_1.2 ⟨h1, h2⟩))
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h3, h4, h5⟩, h6⟩, h7⟩ := h
  have : 0 < OMA.S_oeis_a335225.a n := Finset.card_pos.2 ⟨p, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega),
    C_prime h6, Nat.odd_iff.2 h3, C_prime h7, Nat.odd_iff.2 (by omega), h5⟩⟩
  omega

end A335225s

open A335225s in
theorem OMA.solution : OMA.R_oeis_a335225_R1.H1 := by
  intro n hn1 hn2
  by_cases c1 : n < 5503
  · exact key h0 hn1 c1
  by_cases c2 : n < 11003
  · exact key h1 (by omega) c2
  by_cases c3 : n < 16503
  · exact key h2 (by omega) c3
  exact key h3 (by omega) (by omega)
