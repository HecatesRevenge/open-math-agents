import OMAReductions.R_arxiv_2602_08286_R1_H2_R1
import Mathlib

/-!
# Sun's `x + n y`, `x ^ 2 + n y ^ 2` conjecture for `100 < n ≤ 4196`

For each `n` the kernel tries `y = 1, 2, ...` (`x = n - y`) and tests both numbers for primality with
one `gcd`: an odd `N ≤ m ^ 2` coprime to the product of the odd numbers up to `m` is prime. The products
(`m = 189` and `m = 35531`) are built by binary splitting.
-/

namespace OMA.Sun260208286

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

/-- The odd numbers `3, ..., 35531`. -/
def QB : ℕ := bp 15 3 17765
/-- The odd numbers `3, ..., 189`. -/
def QS : ℕ := bp 15 3 94

theorem dvd_bp {d k : ℕ} (h3 : 3 ≤ d) (hd : d ≤ 2 * k + 1) (ho : d % 2 = 1) (hk : k ≤ 2 ^ 15) :
    d ∣ bp 15 3 k :=
  (show 3 + 2 * ((d - 3) / 2) = d by omega) ▸ bp_dvd 15 3 k hk _ (by omega)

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

/-- `N` is prime (one `gcd`). -/
def isP (N : ℕ) : Bool :=
  N % 2 == 1 && decide (3 ≤ N) &&
    if N ≤ 35721 then Nat.gcd N QS == 1 else decide (N ≤ 35531 * 35531) && Nat.gcd N QB == 1

theorem isP_prime {N : ℕ} (h : isP N = true) : N.Prime := by
  simp only [isP, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨h2, h3⟩, h⟩ := h
  split_ifs at h with hs
  · exact prime_of_gcd (m := 189) (Q := QS) (fun d h3 hd ho => dvd_bp (k := 94) h3 (by omega) ho (by norm_num))
      h2 h3 (by omega) (beq_iff_eq.1 h)
  · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    exact prime_of_gcd (m := 35531) (Q := QB)
      (fun d h3 hd ho => dvd_bp (k := 17765) h3 (by omega) ho (by norm_num)) h2 h3 h.1 h.2

/-- Try `y, y + 1, ...` (at most `f` values) for `n`. -/
def fnd (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, y => (decide (y < n) && isP (n - y + n * y) && isP ((n - y) ^ 2 + n * y ^ 2)) || fnd n f (y + 1)

theorem fnd_sound (n : ℕ) : ∀ f y, 0 < y → fnd n f y = true →
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x + y ∧ Nat.Prime (x + n * y) ∧ Nat.Prime (x ^ 2 + n * y ^ 2)
  | 0, _, _, h => by simp [fnd] at h
  | f + 1, y, hy, h => by
    simp only [fnd, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨hyn, ha⟩, hb⟩ | h
    · exact ⟨n - y, y, by omega, hy, by omega, isP_prime ha, isP_prime hb⟩
    · exact fnd_sound n f (y + 1) (by omega) h

/-- Block `i`: `n = 101 + 512 i, ..., 101 + 512 i + 511`. -/
def ck (i : ℕ) : Bool := (List.range' (101 + 512 * i) 512).all fun n => fnd n 700 1

theorem c0 : ck 0 = true := by decide +kernel
theorem c1 : ck 1 = true := by decide +kernel
theorem c2 : ck 2 = true := by decide +kernel
theorem c3 : ck 3 = true := by decide +kernel
theorem c4 : ck 4 = true := by decide +kernel
theorem c5 : ck 5 = true := by decide +kernel
theorem c6 : ck 6 = true := by decide +kernel
theorem c7 : ck 7 = true := by decide +kernel

theorem main : ∀ n : ℕ, 100 < n → n ≤ 4196 → ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ n = x + y ∧
    Nat.Prime (x + n * y) ∧ Nat.Prime (x ^ 2 + n * y ^ 2) := by
  have hc : ∀ i < 8, ck i = true := by
    intro i hi
    interval_cases i
    exacts [c0, c1, c2, c3, c4, c5, c6, c7]
  intro n h1 h2
  have h := List.all_eq_true.1 (hc ((n - 101) / 512) (by omega)) n
    (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  exact fnd_sound n 700 1 one_pos h

end OMA.Sun260208286

theorem OMA.solution : OMA.R_arxiv_2602_08286_R1_H2_R1.H1 := OMA.Sun260208286.main
