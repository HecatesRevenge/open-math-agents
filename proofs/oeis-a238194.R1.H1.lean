import OMAReductions.R_oeis_a238194_R1

/-! For each unlisted `n` and each prime `p ≤ 83` other than `79`, the kernel checks with natural powers
that `p ^ 2` does not divide `v r = r ^ r + (-1) ^ r (r - 1) ^ (r - 1)` at `r = 2 + (n - 2) % (p (p - 1))`. -/

open OMA.S_oeis_a238194 OMA.R_oeis_a238194_R1

namespace A238194s

/-- `p ^ 2 ∤ v r`, decided with natural numbers. -/
def good (p r : ℕ) : Bool :=
  if r % 2 = 0 then (r ^ r + (r - 1) ^ (r - 1)) % (p * p) != 0
  else (r - 1) ^ (r - 1) % (p * p) != r ^ r % (p * p)

theorem good_sound {p r : ℕ} (hr : 1 ≤ r) (h : good p r = true) : ¬ ((p * p : ℕ) : ℤ) ∣ v r := by
  have e : v r = ((r ^ r : ℕ) : ℤ) + (-1) ^ r * (((r - 1) ^ (r - 1) : ℕ) : ℤ) := by
    simp only [v]; push_cast [Nat.cast_sub hr]; ring
  rw [e]
  unfold good at h
  split_ifs at h with hpar
  · rw [Even.neg_one_pow (Nat.even_iff.2 hpar), one_mul, ← Nat.cast_add, Int.natCast_dvd_natCast,
      Nat.dvd_iff_mod_eq_zero]
    simpa using h
  · rw [Odd.neg_one_pow (Nat.odd_iff.2 (by omega)), neg_one_mul, ← sub_eq_add_neg, ← Nat.modEq_iff_dvd]
    simpa [Nat.ModEq] using h

/-- The primes up to `84` other than `79`. -/
def L : List ℕ := (List.range' 2 83).filter fun p => p != 79 && (List.range' 2 (p - 2)).all fun d => p % d != 0

theorem memL {p : ℕ} (hp : p.Prime) (h79 : p ≠ 79) (h : p ≤ 84) : p ∈ L := by
  refine List.mem_filter.2 ⟨List.mem_range'_1.2 ⟨hp.two_le, by omega⟩, ?_⟩
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, h79, not_false_eq_true, List.all_eq_true,
    List.mem_range'_1, true_and]
  intro d hd h0
  rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero h0) with h1 | h1 <;> omega

def T (lo len : ℕ) : Bool := (List.range' lo len).all fun n =>
  decide (n ∈ listed) || L.all fun p => good p (2 + (n - 2) % (p * (p - 1)))

set_option maxRecDepth 100000 in
theorem h0 : T 2 1775 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h1 : T 1777 1775 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h2 : T 3552 1775 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h3 : T 5327 1775 = true := by decide +kernel

theorem key {lo len n p : ℕ} (hT : T lo len = true) (hl : lo ≤ n) (hn : n < lo + len) (hL : n ∉ listed)
    (hp : p.Prime) (h79 : p ≠ 79) (hp2 : p * (p - 1) ≤ 7100) :
    ¬ ((p * p : ℕ) : ℤ) ∣ v (2 + (n - 2) % (p * (p - 1))) := by
  have h := List.all_eq_true.1 hT n (List.mem_range'_1.2 ⟨hl, hn⟩)
  rw [Bool.or_eq_true, decide_eq_true_eq] at h
  have h84 : p ≤ 84 := by
    by_contra hc
    have : 85 * 84 ≤ p * (p - 1) := Nat.mul_le_mul (by omega) (by omega)
    omega
  exact good_sound (by omega) (List.all_eq_true.1 (h.resolve_left hL) p (memL hp h79 h84))

end A238194s

open A238194s in
theorem OMA.solution : OMA.R_oeis_a238194_R1.H1 := by
  intro n p hn1 hn2 hL hp h79 hp2
  by_cases c1 : n < 1777
  · exact key h0 hn1 c1 hL hp h79 hp2
  by_cases c2 : n < 3552
  · exact key h1 (by omega) c2 hL hp h79 hp2
  by_cases c3 : n < 5327
  · exact key h2 (by omega) c3 hL hp h79 hp2
  exact key h3 (by omega) (by omega) hL hp h79 hp2
