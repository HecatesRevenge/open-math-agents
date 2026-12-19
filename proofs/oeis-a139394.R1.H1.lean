import OMAReductions.R_oeis_a139394_R1
-- Credit: @LordMike (the bit-mask sieve `dbl`/`pm`/`cm` from the project kernel toolkit, KT_Tools)

/-! The bits of `P` below `59700` are exactly the primes (`P_bit`, `bit_P`), so `c1 y` and `c5 y` count the
`k < y` with `6 k + 1` prime and with `0 < k`, `6 k - 1` prime. At the `n`-th `k` of the second kind (`B`),
the kernel checks `c1 (B + 1) < n`, so the `n`-th `k` of the first kind is above `B`; for `n = 1, 2, 3, 6, 24`
it checks that `B` is also the `n`-th `k` of the first kind. -/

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


def P : ℕ := (2 ^ 59700 - 1) ^^^ (cm 59700 (List.range' 2 244) ||| 3)

theorem P_bit {j : ℕ} (hj : j < 59700) (h : P.testBit j = true) : j.Prime := by
  simp [P, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, Nat.testBit_or, hj] at h
  have h' := h.2
  refine sp (B := 244) ?_ hj (by norm_num <;> omega) h.1
  by_contra hc
  interval_cases j <;> revert h' <;> decide

theorem bit_P {j : ℕ} (hj : j < 59700) (hp : j.Prime) : P.testBit j = true := by
  have h2 := hp.two_le
  have hc : (cm 59700 (List.range' 2 244)).testBit j = false := by
    by_contra hc
    obtain ⟨q, hq, h1, h3, -⟩ := (cm_testBit 59700 (List.range' 2 244) (fun p hp => by
      have := (List.mem_range'_1.1 hp).1; omega) j).1 (by simpa using hc)
    have := (List.mem_range'_1.1 hq).1
    rcases hp.eq_one_or_self_of_dvd q h3 with h | h <;> omega
  have h3 : (3 : ℕ).testBit j = false :=
    Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right (by norm_num) h2))
  simp [P, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, Nat.testBit_or, hj, hc, h3]

def c1 (y : ℕ) : ℕ := Nat.rec 0 (fun k acc => acc + if P.testBit (6 * k + 1) then 1 else 0) y

def c5 (y : ℕ) : ℕ := Nat.rec 0 (fun k acc => acc + if 0 < k && P.testBit (6 * k - 1) then 1 else 0) y

theorem c1_eq : ∀ y, y ≤ 9940 → Nat.count (fun k => Nat.Prime (6 * k + 1)) y = c1 y
  | 0, _ => by simp [c1]
  | y + 1, h => by
    rw [Nat.count_succ, c1_eq y (by omega)]
    show c1 y + _ = c1 y + _
    by_cases hp : Nat.Prime (6 * y + 1)
    · simp [hp, bit_P (by omega) hp]
    · have : P.testBit (6 * y + 1) = false := by
        by_contra hb
        exact hp (P_bit (by omega) (by simpa using hb))
      simp [hp, this]

theorem c5_eq : ∀ y, y ≤ 9940 → Nat.count (fun k => 0 < k ∧ Nat.Prime (6 * k - 1)) y = c5 y
  | 0, _ => by simp [c5]
  | y + 1, h => by
    rw [Nat.count_succ, c5_eq y (by omega)]
    show c5 y + _ = c5 y + _
    by_cases hp : 0 < y ∧ Nat.Prime (6 * y - 1)
    · simp [hp, bit_P (by omega) hp.2]
    · have : (decide (0 < y) && P.testBit (6 * y - 1)) = false := by
        by_contra hb
        simp only [Bool.not_eq_false, Bool.and_eq_true, decide_eq_true_eq] at hb
        exact hp ⟨hb.1, P_bit (by omega) hb.2⟩
      rw [this]
      simp [hp]

theorem hK : 3000 ≤ c1 9940 ∧ 3000 ≤ c5 9940 := by decide +kernel

theorem hc : (List.range 9940).all fun k => !(decide (0 < k) && P.testBit (6 * k - 1)) || decide (3000 ≤ c5 k) ||
    if c5 k + 1 ∈ [1, 2, 3, 6, 24] then P.testBit (6 * k + 1) && c1 k == c5 k
    else decide (c1 (k + 1) < c5 k + 1) := by
  decide +kernel

end R2W

open R2W in
theorem OMA.solution : OMA.R_oeis_a139394_R1.H1 := by
  intro n h1 h3000
  have hK' := hK
  rw [← c1_eq 9940 le_rfl, ← c5_eq 9940 le_rfl] at hK'
  have f1 : ∀ hf : (Set.ofPred (fun k => Nat.Prime (6 * k + 1))).Finite, n - 1 < hf.toFinset.card :=
    fun hf => lt_of_lt_of_le (by omega) (Nat.count_le_card hf 9940)
  have f5 : ∀ hf : (Set.ofPred (fun k => 0 < k ∧ Nat.Prime (6 * k - 1))).Finite, n - 1 < hf.toFinset.card :=
    fun hf => lt_of_lt_of_le (by omega) (Nat.count_le_card hf 9940)
  unfold OMA.S_oeis_a139394.a OMA.S_oeis_a139394.A024899 OMA.S_oeis_a139394.A024898
  have hBm := Nat.nth_mem _ f5
  have hBc := Nat.count_nth f5
  have hBlt : Nat.nth (fun k => 0 < k ∧ Nat.Prime (6 * k - 1)) (n - 1) < 9940 := Nat.nth_lt_of_lt_count (by omega)
  generalize Nat.nth (fun k => 0 < k ∧ Nat.Prime (6 * k - 1)) (n - 1) = B at *
  have h := List.all_eq_true.1 hc B (List.mem_range.2 hBlt)
  rw [c5_eq B hBlt.le] at hBc
  rw [hBc, show n - 1 + 1 = n by omega] at h
  simp only [bit_P (by omega) hBm.2, hBm.1, decide_true, Bool.true_and, Bool.not_true, Bool.false_or,
    show ¬ 3000 ≤ n - 1 by omega, decide_false] at h
  by_cases hn : n ∈ ({1, 2, 3, 6, 24} : Finset ℕ)
  · have hn' : n ∈ [1, 2, 3, 6, 24] := by simp at hn ⊢; omega
    rw [if_pos hn', Bool.and_eq_true, beq_iff_eq] at h
    have e : Nat.nth (fun k => Nat.Prime (6 * k + 1)) (n - 1) = B := by
      rw [← h.2, ← c1_eq B hBlt.le]
      exact Nat.nth_count (P_bit (by omega) h.1)
    exact ⟨fun _ => by rw [e]; simp, fun h' => absurd hn h'⟩
  · have hn' : n ∉ [1, 2, 3, 6, 24] := by simp at hn ⊢; omega
    rw [if_neg hn', decide_eq_true_eq, ← c1_eq (B + 1) (by omega)] at h
    refine ⟨fun h' => absurd h' hn, fun _ => ?_⟩
    have hAm := Nat.nth_mem _ f1
    have hAc := Nat.count_nth f1
    generalize Nat.nth (fun k => Nat.Prime (6 * k + 1)) (n - 1) = A at *
    rcases Nat.lt_or_ge B A with hl | hl
    · omega
    · have := Nat.count_monotone (fun k => Nat.Prime (6 * k + 1)) (show A + 1 ≤ B + 1 by omega)
      rw [Nat.count_succ _ A, hAc, if_pos hAm] at this
      omega
