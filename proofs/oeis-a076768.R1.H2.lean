import OMAReductions.R_oeis_a076768_R1
-- Credit: @LordMike (the bit-mask sieve `dbl`/`pm`/`cm` from the project kernel toolkit, KT_Tools)

/-! `cm` marks every multiple `k * p` (`k ≥ 2`) of each `p ∈ [2, 1001]` below `1000001`, so `P`, the bits
below `1000001` that are unmarked and at least `2`, are primes. The kernel checks that the `|||` over
`k < 1415` of `P` shifted by `k (k + 1) / 2` and of the bit `k (k + 1) / 2`, with bit `216`, has every bit up
to `10 ^ 6`. -/

namespace R2W

/-- Bits at the multiples of `p` below `p * 2 ^ j`. -/
def dbl (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | j + 1 => dbl p j ||| (dbl p j <<< (p * 2 ^ j))

theorem dbl_testBit (p : ℕ) (hp : 0 < p) (j i : ℕ) :
    (dbl p j).testBit i = decide (p ∣ i ∧ i < p * 2 ^ j) := by
  induction j generalizing i with
  | zero =>
    show (2 ^ 0).testBit i = _
    rw [Nat.testBit_two_pow, decide_eq_decide]
    constructor
    · rintro rfl
      exact ⟨dvd_zero p, by simpa using hp⟩
    · rintro ⟨⟨k, rfl⟩, h⟩
      have : k = 0 := by
        by_contra hk
        have : p * 1 ≤ p * k := Nat.mul_le_mul_left p (Nat.pos_of_ne_zero hk)
        simp at h
        omega
      simp [this]
  | succ j ih =>
    rw [dbl, Nat.testBit_or, Nat.testBit_shiftLeft, ih, ih, Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, ge_iff_le]
    have h2 : p * 2 ^ (j + 1) = 2 * (p * 2 ^ j) := by rw [pow_succ]; ring
    have hd : p ∣ p * 2 ^ j := ⟨2 ^ j, rfl⟩
    rw [h2]
    generalize p * 2 ^ j = s at hd ⊢
    constructor
    · rintro (⟨h1, h3⟩ | ⟨h1, h3, h4⟩)
      · exact ⟨h1, by omega⟩
      · refine ⟨?_, by omega⟩
        have : p ∣ (i - s) + s := dvd_add h3 hd
        rwa [Nat.sub_add_cancel h1] at this
    · rintro ⟨h1, h3⟩
      by_cases h : i < s
      · left; exact ⟨h1, h⟩
      · right; exact ⟨by omega, Nat.dvd_sub h1 hd, by omega⟩

def pj (N p : ℕ) : ℕ := Nat.log2 (N / p) + 1

def pm (N p : ℕ) : ℕ := dbl p (pj N p) <<< (2 * p)

theorem pm_testBit (N p : ℕ) (hp : 0 < p) (i : ℕ) :
    (pm N p).testBit i = decide (2 * p ≤ i ∧ p ∣ i ∧ i < 2 * p + p * 2 ^ pj N p) := by
  rw [pm, Nat.testBit_shiftLeft, dbl_testBit p hp, Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq, ge_iff_le]
  have hd : p ∣ 2 * p := ⟨2, by ring⟩
  generalize p * 2 ^ pj N p = T
  generalize 2 * p = u at hd ⊢
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, ?_, by omega⟩
    have : p ∣ (i - u) + u := dvd_add h2 hd
    rwa [Nat.sub_add_cancel h1] at this
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, Nat.dvd_sub h2 hd, by omega⟩

/-- The composite mask. -/
def cm (N : ℕ) : List ℕ → ℕ
  | [] => 0
  | p :: L => pm N p ||| cm N L

theorem cm_testBit (N : ℕ) (L : List ℕ) (hL : ∀ p ∈ L, 0 < p) (i : ℕ) :
    (cm N L).testBit i = true ↔
      ∃ p ∈ L, 2 * p ≤ i ∧ p ∣ i ∧ i < 2 * p + p * 2 ^ pj N p := by
  induction L with
  | nil => simp [cm]
  | cons p L ih =>
    rw [cm, Nat.testBit_or, Bool.or_eq_true, pm_testBit N p (hL p (by simp)),
      ih (fun q hq => hL q (by simp [hq]))]
    simp

theorem sp {N B i : ℕ} (h2 : 2 ≤ i) (hN : i < N) (hB : i < (B + 1) ^ 2)
    (hf : (cm N (List.range' 2 B)).testBit i = false) : i.Prime := by
  by_contra hnp
  have hq := Nat.minFac_prime (show i ≠ 1 by omega)
  have hqd := Nat.minFac_dvd i
  have hsq := Nat.minFac_sq_le_self (show 0 < i by omega) hnp
  generalize i.minFac = q at hq hqd hsq
  have hqB : q < B + 1 := by
    by_contra hc
    have : (B + 1) ^ 2 ≤ q ^ 2 := Nat.pow_le_pow_left (by omega) 2
    omega
  have hne : q ≠ i := fun e => hnp (e ▸ hq)
  obtain ⟨m, hm⟩ := hqd
  have hm2 : 2 * q ≤ i := by
    rcases m with _ | _ | m
    · simp at hm; omega
    · simp at hm; omega
    · rw [hm]; nlinarith [hq.two_le]
  have h1 : N / q < 2 ^ pj N q := Nat.lt_log2_self
  have h3 : q * (N / q + 1) ≤ q * 2 ^ pj N q := Nat.mul_le_mul_left q h1
  have := Nat.lt_mul_div_succ N hq.pos
  have := (cm_testBit N (List.range' 2 B) (fun p hp => by have := (List.mem_range'_1.1 hp).1; omega) i).2
    ⟨q, List.mem_range'_1.2 ⟨hq.two_le, by omega⟩, hm2, ⟨m, hm⟩, by linarith⟩
  rw [hf] at this
  cases this

end R2W

open R2W

def U (f : ℕ → ℕ) : List ℕ → ℕ
  | [] => 0
  | a :: l => f a ||| U f l

theorem U_bit (f : ℕ → ℕ) (i : ℕ) : ∀ l, (U f l).testBit i = true → ∃ a ∈ l, (f a).testBit i = true
  | [] => by simp [U]
  | a :: l => by
    rw [U, Nat.testBit_or, Bool.or_eq_true]
    rintro (h | h)
    · exact ⟨a, by simp, h⟩
    · obtain ⟨b, hb, h⟩ := U_bit f i l h
      exact ⟨b, by simp [hb], h⟩

def P : ℕ := (2 ^ 1000001 - 1) ^^^ (cm 1000001 (List.range' 2 1000) ||| 3)

theorem P_bit {j : ℕ} (hj : j < 1000001) (h : P.testBit j = true) : j.Prime := by
  simp [P, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, Nat.testBit_or, hj] at h
  have h' := h.2
  refine sp (B := 1000) ?_ hj (by norm_num <;> omega) h.1
  by_contra hc
  interval_cases j <;> revert h' <;> decide

set_option maxRecDepth 100000 in
theorem hc : (U (fun k => P <<< (k * (k + 1) / 2) ||| 2 ^ (k * (k + 1) / 2)) (List.range 1415) ||| 2 ^ 216) %
    2 ^ 1000001 = 2 ^ 1000001 - 1 := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a076768_R1.H2 := by
  intro n hn h216
  have h := congrArg (Nat.testBit · n) hc
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one, Nat.testBit_or, Nat.testBit_two_pow,
    show n < 1000001 by omega, decide_true, Bool.true_and, Ne.symm h216, decide_false, Bool.or_false] at h
  obtain ⟨k, -, h⟩ := U_bit _ _ _ h
  rw [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
    Nat.testBit_two_pow, decide_eq_true_eq] at h
  rcases h with h | h
  · exact .inr ⟨k, _, P_bit (by omega) h.2, by omega⟩
  · exact .inl ⟨k, h.symm⟩
