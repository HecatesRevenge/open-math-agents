import OMAReductions.R_oeis_a215642_R1
-- Credit: @LordMike (the bit-mask sieve `dbl`/`pm`/`cm` from the project kernel toolkit, KT_Tools)

/-! `cm` marks every multiple `k * p` (`k ≥ 2`) of each `p ∈ [2, 329]` below `108801`, so `P`, the bits
below `108801` that are unmarked and at least `2`, are primes. For `D ∈ Ds`, bit `p` of `G D` says that
`p ± D` and `p ± 2 D` are in `P`; the kernel checks that every bit in `[34614, 56000]` is in some `G D`
or marked composite. -/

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

def P : ℕ := (2 ^ 108801 - 1) ^^^ (cm 108801 (List.range' 2 329) ||| 3)

theorem P_bit {j : ℕ} (hj : j < 108801) (h : P.testBit j = true) : j.Prime := by
  simp [P, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, Nat.testBit_or, hj] at h
  refine sp (B := 329) ?_ hj (by norm_num; omega) h.1
  have h' := h.2
  by_contra hc
  interval_cases j <;> revert h' <;> decide

def G (D : ℕ) : ℕ := (P >>> D) &&& (P <<< D) &&& (P >>> (2 * D)) &&& (P <<< (2 * D))

def Ds : List ℕ := [2310,11550,13860,10920,11970,16170,19110,9030,14280,16380,8610,9240,3570,5460,1050,8820,17850,15960,9660,10710,19740,2520,13020,14910,4620,14490,3990,1890,12180,840,5040,13260,17010,8400,2100,6510,7770,12810,7980,17430,23100,4290,5250,19530,3780,9450,16590,20790,420,10290,11340,2940,11760,14070,630,6720,7590,18270,18480,18810,4410,5670,6300,8580,10560,15750,14190,15120,15330,11130,16800,18060,2730,4830,8130,17220,20160,22260,210,1020,3360,5940,6240,7260,7650,8970,11670,12390,14760,18690,660,810,3630,5280,6870,7170,8910,9060,9480,13200,18930,150,600,1470,2910,3120,3150,5130,6360,6810,6900,7080,7140,7560,11730,12210,12720,14520,14580,15900,21000,510,1200,1500,1680,1860,2610,4200,4260,5580,7860,8460,11220,11880,13530,13650,14220,14430,14880,16860,17550,18390,19950,21420,26400,990,1110,1170,2790,3030,3240,4980,5340,6030,7620,8070,9330,9570,9630,10050,11580,12300,12960,14010,14250,15060]

set_option maxRecDepth 100000 in
theorem hc : Ds.all (fun D => 0 < D && D < 26401) ∧
    (U G Ds ||| cm 108801 (List.range' 2 329)) &&& ((2 ^ 56001 - 1) ^^^ (2 ^ 34614 - 1)) =
      (2 ^ 56001 - 1) ^^^ (2 ^ 34614 - 1) := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a215642_R1.H1 := by
  intro p hp h1 h2
  have h := congrArg (Nat.testBit · p) hc.2
  have hc' : (cm 108801 (List.range' 2 329)).testBit p = false := by
    by_contra h0
    obtain ⟨q, hq, h3, h4, -⟩ := (cm_testBit 108801 (List.range' 2 329) (fun p hp => by have := (List.mem_range'_1.1 hp).1; omega) p).1
      (by simpa using h0)
    have := (List.mem_range'_1.1 hq).1
    rcases (Nat.dvd_prime hp).1 h4 with rfl | rfl <;> omega
  simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, hc',
    show p < 56001 by omega, show ¬ p < 34614 by omega, decide_true, decide_false, Bool.or_false,
    Bool.true_xor, Bool.not_false, Bool.and_true] at h
  obtain ⟨D, hD, h⟩ := U_bit _ _ _ h
  have hD' := List.all_eq_true.1 hc.1 D hD
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hD'
  simp only [G, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_shiftLeft, Bool.and_eq_true,
    decide_eq_true_eq] at h
  obtain ⟨⟨⟨h3, h4, h5⟩, h6⟩, h7, h8⟩ := h
  have e4 := P_bit (by omega) h5
  have e8 := P_bit (by omega) h8
  exact ⟨D, hD'.1, by have := e8.two_le; omega, by rw [add_comm]; exact P_bit (by omega) h3, e4,
    by rw [add_comm]; exact P_bit (by omega) h6, e8⟩
