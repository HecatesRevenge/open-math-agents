import OMAReductions.R_oeis_a143935_R1_H1_R1_H3_R1
import Mathlib

/-!
# A143935 for `1 ≤ n ≤ 13304`, `n ≠ 15`

For each `n` the kernel bisects for the least `p` with `n ^ 3089 ≤ p ^ 1768`, walks to the next prime
(primality by one `gcd` with a product of odd numbers) and checks `p ^ 2828 ≤ (n + 1) ^ 4941`, in blocks of `512`.
-/

namespace OMA.A143935s

/-- The product of `lo, lo + 2, ..., lo + 2 (n - 1)`, split in halves. -/
def bp : ℕ → ℕ → ℕ → ℕ
  | 0, lo, n => if n = 0 then 1 else lo
  | f + 1, lo, n => if n ≤ 1 then (if n = 0 then 1 else lo) else
      bp f lo (n / 2) * bp f (lo + 2 * (n / 2)) (n - n / 2)

theorem bp_dvd : ∀ f lo n, n ≤ 2 ^ f → ∀ i < n, lo + 2 * i ∣ bp f lo n
  | 0, lo, n, hn, i, hi => by
    obtain rfl : i = 0 := by simp at hn; omega
    simp [bp, show n ≠ 0 by omega]
  | f + 1, lo, n, hn, i, hi => by
    rw [bp]
    split_ifs with h1 h0
    · omega
    · obtain rfl : i = 0 := by omega
      simp
    · rw [pow_succ] at hn
      by_cases hi2 : i < n / 2
      · exact Dvd.dvd.mul_right (bp_dvd f lo (n / 2) (by omega) i hi2) _
      · have := bp_dvd f (lo + 2 * (n / 2)) (n - n / 2) (by omega) (i - n / 2) (by omega)
        rw [show lo + 2 * (n / 2) + 2 * (i - n / 2) = lo + 2 * i by omega] at this
        exact Dvd.dvd.mul_left this _

theorem dvd_bp {f d k : ℕ} (h3 : 3 ≤ d) (hd : d ≤ 2 * k + 1) (ho : d % 2 = 1) (hk : k ≤ 2 ^ f) :
    d ∣ bp f 3 k :=
  (show 3 + 2 * ((d - 3) / 2) = d by omega) ▸ bp_dvd f 3 k hk _ (by omega)

/-- An odd `N ≤ m ^ 2` coprime to every odd `3 ≤ d ≤ m` is prime. -/
theorem prime_of_gcd {N m Q : ℕ} (hQ : ∀ d, 3 ≤ d → d ≤ m → d % 2 = 1 → d ∣ Q) (h2 : N % 2 = 1)
    (h3 : 3 ≤ N) (hm : N ≤ m * m) (hg : Nat.gcd N Q = 1) : N.Prime := by
  by_contra hnp
  have hp := Nat.minFac_prime (show N ≠ 1 by omega)
  have hsq := Nat.minFac_sq_le_self (show 0 < N by omega) hnp
  have hdv := Nat.minFac_dvd N
  generalize N.minFac = p at hp hsq hdv
  have hp2 : p % 2 = 1 := by
    rcases Nat.even_or_odd p with ⟨r, hr⟩ | h
    · have : 2 ∣ N := (show 2 ∣ p by rw [hr]; exact ⟨r, by ring⟩).trans hdv
      omega
    · exact Nat.odd_iff.1 h
  have hpm : p ≤ m := Nat.mul_self_le_mul_self_iff.1 (by nlinarith)
  have := Nat.dvd_gcd hdv (hQ p (by have := hp.two_le; omega) hpm hp2)
  rw [hg] at this
  exact hp.one_lt.ne' (Nat.dvd_one.1 this)

/-- Primality for `N ≤ 13001 ^ 2`: one `gcd` with the odd numbers up to `4`, `16`, `256` or `13001`. -/
def isP (N : ℕ) : Bool :=
  N == 2 || N == 3 || (N % 2 == 1 && decide (5 ≤ N) &&
    if N ≤ 16 then Nat.gcd N (bp 0 3 1) == 1 else if N ≤ 256 then Nat.gcd N (bp 3 3 7) == 1
    else if N ≤ 65536 then Nat.gcd N (bp 7 3 127) == 1
    else decide (N ≤ 13001 * 13001) && Nat.gcd N (bp 13 3 6500) == 1)

theorem isP_prime {N : ℕ} (h : isP N = true) : N.Prime := by
  simp only [isP, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  rcases h with (rfl | rfl) | ⟨⟨h2, h5⟩, h⟩
  · exact Nat.prime_two
  · exact Nat.prime_three
  split_ifs at h with c1 c2 c3
  · exact prime_of_gcd (m := 4) (fun d h3 hd ho => dvd_bp (k := 1) h3 (by omega) ho (by norm_num)) h2
      (by omega) (by omega) (beq_iff_eq.1 h)
  · exact prime_of_gcd (m := 16) (fun d h3 hd ho => dvd_bp (k := 7) h3 (by omega) ho (by norm_num)) h2
      (by omega) (by omega) (beq_iff_eq.1 h)
  · exact prime_of_gcd (m := 256) (fun d h3 hd ho => dvd_bp (k := 127) h3 (by omega) ho (by norm_num)) h2
      (by omega) (by omega) (beq_iff_eq.1 h)
  · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    exact prime_of_gcd (m := 13001) (fun d h3 hd ho => dvd_bp (k := 6500) h3 (by omega) ho (by norm_num)) h2
      (by omega) h.1 h.2

/-- The least `p` in `[lo, hi]` with `t ≤ p ^ 1768`, by bisection (only a starting point: nothing depends on it). -/
def thr (t : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, lo, _ => lo
  | f + 1, lo, hi => if lo < hi then
      (if t ≤ ((lo + hi) / 2) ^ 1768 then thr t f lo ((lo + hi) / 2) else thr t f ((lo + hi) / 2 + 1) hi) else lo

/-- `p` is a witness for `n`. -/
def ok (n p : ℕ) : Bool := isP p && decide (n ^ 3089 ≤ p ^ 1768) && decide (p ^ 2828 ≤ (n + 1) ^ 4941)

/-- The first prime from `s` on, checked as a witness for `n`. -/
def wk (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, s => if isP s then ok n s else wk n f (s + 1)

theorem wk_sound (n : ℕ) : ∀ f s, wk n f s = true →
    ∃ p : ℕ, Nat.Prime p ∧ n ^ 3089 ≤ p ^ 1768 ∧ p ^ 2828 ≤ (n + 1) ^ 4941
  | 0, _, h => by simp [wk] at h
  | f + 1, s, h => by
    rw [wk] at h
    split_ifs at h
    · simp only [ok, Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨s, isP_prime h.1.1, h.1.2, h.2⟩
    · exact wk_sound n f (s + 1) h

/-- `n` has a witness: the first prime from the threshold of `n` on. -/
def row (n : ℕ) : Bool := wk n 200 (thr (n ^ 3089) 28 1 (2 ^ 28))

/-- Block `i`: `n = 1 + 512 i, ..., 1 + 512 i + 511`. -/
def ck (i : ℕ) : Bool := (List.range' (1 + 512 * i) 512).all fun n => n == 15 || row n

theorem c0 : ck 0 = true := by decide +kernel
theorem c1 : ck 1 = true := by decide +kernel
theorem c2 : ck 2 = true := by decide +kernel
theorem c3 : ck 3 = true := by decide +kernel
theorem c4 : ck 4 = true := by decide +kernel
theorem c5 : ck 5 = true := by decide +kernel
theorem c6 : ck 6 = true := by decide +kernel
theorem c7 : ck 7 = true := by decide +kernel
theorem c8 : ck 8 = true := by decide +kernel
theorem c9 : ck 9 = true := by decide +kernel
theorem c10 : ck 10 = true := by decide +kernel
theorem c11 : ck 11 = true := by decide +kernel
theorem c12 : ck 12 = true := by decide +kernel
theorem c13 : ck 13 = true := by decide +kernel
theorem c14 : ck 14 = true := by decide +kernel
theorem c15 : ck 15 = true := by decide +kernel
theorem c16 : ck 16 = true := by decide +kernel
theorem c17 : ck 17 = true := by decide +kernel
theorem c18 : ck 18 = true := by decide +kernel
theorem c19 : ck 19 = true := by decide +kernel
theorem c20 : ck 20 = true := by decide +kernel
theorem c21 : ck 21 = true := by decide +kernel
theorem c22 : ck 22 = true := by decide +kernel
theorem c23 : ck 23 = true := by decide +kernel
theorem c24 : ck 24 = true := by decide +kernel
theorem c25 : ck 25 = true := by decide +kernel

theorem main : ∀ n : ℕ, 0 < n → n ≤ 13304 → n ≠ 15 →
    ∃ p : ℕ, Nat.Prime p ∧ n ^ 3089 ≤ p ^ 1768 ∧ p ^ 2828 ≤ (n + 1) ^ 4941 := by
  have hc : ∀ i < 26, ck i = true := by
    intro i hi
    interval_cases i
    exacts [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19, c20, c21, c22, c23, c24, c25]
  intro n h1 h2 h15
  have h := List.all_eq_true.1 (hc ((n - 1) / 512) (by omega)) n (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  simp only [Bool.or_eq_true, beq_iff_eq, h15, false_or] at h
  exact wk_sound n _ _ h

end OMA.A143935s

theorem OMA.solution : OMA.R_oeis_a143935_R1_H1_R1_H3_R1.H1 := OMA.A143935s.main
