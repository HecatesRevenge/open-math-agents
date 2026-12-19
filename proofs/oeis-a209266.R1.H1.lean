import OMAReductions.R_oeis_a209266_R1
-- Credit: @LordMike (the bit-mask sieve `dbl`/`pm`/`cm` from the project kernel toolkit, KT_Tools)

/-! The bits of `P` below `29651` are exactly the primes (`P_bit`, `bit_P`), so `Nat.count Nat.Prime` is a
popcount of `P` and the kernel finds `count Nat.Prime 27450 = 3000`: `p n < 27450` for `n ≤ 3000`. The
kernel then finds for each prime `x ∈ [4, 27450)` an even `j ≤ x` dividing `2 ^ 12 3 ^ 7 5 ^ 4` (so
`5`-smooth) with `x - j` and `x + j` prime. -/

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


def P : ℕ := (2 ^ 29651 - 1) ^^^ (cm 29651 (List.range' 2 172) ||| 3)

theorem P_bit {j : ℕ} (hj : j < 29651) (h : P.testBit j = true) : j.Prime := by
  simp [P, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, Nat.testBit_or, hj] at h
  have h' := h.2
  refine sp (B := 172) ?_ hj (by norm_num <;> omega) h.1
  by_contra hc
  interval_cases j <;> revert h' <;> decide

theorem bit_P {j : ℕ} (hj : j < 29651) (hp : j.Prime) : P.testBit j = true := by
  have h2 := hp.two_le
  have hc : (cm 29651 (List.range' 2 172)).testBit j = false := by
    by_contra hc
    obtain ⟨q, hq, h1, h3, -⟩ := (cm_testBit 29651 (List.range' 2 172) (fun p hp => by
      have := (List.mem_range'_1.1 hp).1; omega) j).1 (by simpa using hc)
    have := (List.mem_range'_1.1 hq).1
    rcases hp.eq_one_or_self_of_dvd q h3 with h | h <;> omega
  have h3 : (3 : ℕ).testBit j = false :=
    Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right (by norm_num) h2))
  simp [P, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, Nat.testBit_or, hj, hc, h3]

def pc (n : ℕ) : ℕ := Nat.rec 0 (fun i acc => acc + if P.testBit i then 1 else 0) n

theorem cnt : ∀ n, n ≤ 29651 → Nat.count Nat.Prime n = pc n
  | 0, _ => by simp [pc]
  | n + 1, h => by
    rw [Nat.count_succ, cnt n (by omega)]
    show pc n + _ = pc n + _
    by_cases hp : n.Prime
    · simp [hp, bit_P (by omega) hp]
    · have : P.testBit n = false := by
        by_contra hb
        exact hp (P_bit (by omega) (by simpa using hb))
      simp [hp, this]

theorem hpc : pc 27450 = 3000 := by decide +kernel

theorem hc : (List.range 27450).all fun x => !P.testBit x || x < 4 ||
    ((List.range 2200).filter fun j => j % 2 == 0 && 5598720000 % j == 0).any fun j =>
      decide (2 ≤ j ∧ j ≤ x) && P.testBit (x - j) && P.testBit (x + j) := by
  decide +kernel

end R2W

open R2W in
theorem OMA.solution : OMA.R_oeis_a209266_R1.H1 := by
  intro n h3 h3000
  have hct : Nat.count Nat.Prime 27450 = 3000 := (cnt 27450 (by norm_num)).trans hpc
  have hlt : OMA.S_oeis_a209266.p n < 27450 := Nat.nth_lt_of_lt_count (by rw [hct]; omega)
  have hp : (OMA.S_oeis_a209266.p n).Prime := Nat.prime_nth_prime _
  have h4 : 4 ≤ OMA.S_oeis_a209266.p n := by
    have hm := Nat.nth_strictMono (p := Nat.Prime) Nat.infinite_setOf_prime
    have := hm (show 0 < 1 by omega)
    have := hm (show 1 < n - 1 by omega)
    have := (Nat.prime_nth_prime 0).two_le
    unfold OMA.S_oeis_a209266.p
    omega
  unfold OMA.S_oeis_a209266.a
  generalize OMA.S_oeis_a209266.p n = x at *
  have h := List.all_eq_true.1 hc x (List.mem_range.2 hlt)
  simp only [bit_P (by omega) hp, Bool.not_true, Bool.false_or, show ¬ x < 4 by omega, decide_false,
    List.any_eq_true, List.mem_filter, List.mem_range, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨j, ⟨hj, h2, hM⟩, ⟨⟨h5, h6⟩, h7⟩, h8⟩ := h
  refine Finset.card_pos.2 ⟨j, ?_⟩
  simp only [Finset.mem_filter]
  refine ⟨Finset.mem_Icc.2 ⟨h5, h6⟩, Nat.dvd_of_mod_eq_zero h2, P_bit (by omega) h7, P_bit (by omega) h8,
    fun q hq => ?_⟩
  have hq' := Nat.prime_of_mem_primeFactors hq
  have hd : q ∣ 2 ^ 12 * 3 ^ 7 * 5 ^ 4 := (Nat.dvd_of_mem_primeFactors hq).trans (Nat.dvd_of_mod_eq_zero hM)
  rcases (Nat.Prime.dvd_mul hq').1 hd with h | h
  · rcases (Nat.Prime.dvd_mul hq').1 h with h | h <;>
      exact (Nat.le_of_dvd (by norm_num) (hq'.dvd_of_dvd_pow h)).trans (by norm_num)
  · exact (Nat.le_of_dvd (by norm_num) (hq'.dvd_of_dvd_pow h)).trans (by norm_num)
