import OMAReductions.R_oeis_a235330_R1
-- Credit: @LordMike (the bit-mask sieve `dbl`/`pm`/`cm` from the project kernel toolkit, KT_Tools)

/-! The bits of `P` below `56000` are exactly the primes (`P_bit`, `bit_P`), so `Nat.count Nat.Prime x` is the
popcount `pc x`, and `pc x = k` with `x` prime gives `Nat.nth Nat.Prime k = x` (`nth_eq`). For each `n` the
list `W` holds a pair `p, q = 2n - p` with `x = prime(p)` and `y = prime(q)`, all checked by the kernel. -/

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


def P : ℕ := (2 ^ 56000 - 1) ^^^ (cm 56000 (List.range' 2 236) ||| 3)

theorem P_bit {j : ℕ} (hj : j < 56000) (h : P.testBit j = true) : j.Prime := by
  simp [P, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, Nat.testBit_or, hj] at h
  have h' := h.2
  refine sp (B := 236) ?_ hj (by norm_num <;> omega) h.1
  by_contra hc
  interval_cases j <;> revert h' <;> decide

theorem bit_P {j : ℕ} (hj : j < 56000) (hp : j.Prime) : P.testBit j = true := by
  have h2 := hp.two_le
  have hc : (cm 56000 (List.range' 2 236)).testBit j = false := by
    by_contra hc
    obtain ⟨q, hq, h1, h3, -⟩ := (cm_testBit 56000 (List.range' 2 236) (fun p hp => by
      have := (List.mem_range'_1.1 hp).1; omega) j).1 (by simpa using hc)
    have := (List.mem_range'_1.1 hq).1
    rcases hp.eq_one_or_self_of_dvd q h3 with h | h <;> omega
  have h3 : (3 : ℕ).testBit j = false :=
    Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right (by norm_num) h2))
  simp [P, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, Nat.testBit_or, hj, hc, h3]

def pc (n : ℕ) : ℕ := Nat.rec 0 (fun i acc => acc + if P.testBit i then 1 else 0) n

theorem cnt : ∀ n, n ≤ 56000 → Nat.count Nat.Prime n = pc n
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

theorem nth_eq {x k : ℕ} (h1 : x < 56000) (h2 : P.testBit x = true) (h3 : pc x = k) :
    Nat.nth Nat.Prime k = x := by
  rw [← h3, ← cnt x h1.le]
  exact Nat.nth_count (P_bit h1 h2)

def W : List (ℕ × ℕ × ℕ) := [(3, 5, 48131), (5, 11, 48131), (7, 17, 48131), (827, 6353, 39317), (151, 877, 46619), (13, 41, 48131), (41, 179, 47837), (17, 59, 48131), (463, 3299, 43223), (971, 7649, 37889), (23, 83, 48131), (4561, 43787, 2909), (281, 1823, 45329), (307, 2027, 45061), (31, 127, 48131), (173, 1031, 46619), (61, 283, 47837), (1381, 11447, 33749), (3, 5, 48533), (5, 11, 48533), (7, 17, 48533), (3, 5, 48593), (5, 11, 48593), (7, 17, 48593), (1451, 12113, 33191), (17, 59, 48533), (13, 41, 48593), (83, 431, 47837), (17, 59, 48593), (61, 283, 48131), (89, 461, 47837), (23, 83, 48593), (31, 127, 48533), (563, 4091, 42697), (71, 353, 48131), (31, 127, 48593), (311, 2063, 45541), (41, 179, 48533), (43, 191, 48533), (317, 2099, 45541), (41, 179, 48593), (43, 191, 48593), (971, 7649, 38669), (89, 461, 48131), (541, 3911, 43151), (911, 7109, 39317), (349, 2351, 45329), (61, 283, 48533), (353, 2381, 45329), (241, 1523, 46619), (61, 283, 48593), (1613, 13649, 32143), (71, 353, 48533), (109, 599, 48131), (827, 6353, 40459), (71, 353, 48593), (1531, 12841, 33029), (353, 2381, 45541), (83, 431, 48533), (571, 4153, 43151), (281, 1823, 46441), (83, 431, 48593), (571, 4153, 43223), (1787, 15299, 30557), (89, 461, 48593), (2239, 19777, 25919), (293, 1913, 46441), (277, 1787, 46619), (103, 563, 48533), (281, 1823, 46619), (1093, 8761, 37889), (103, 563, 48593), (173, 1031, 47837), (307, 2027, 46441), (109, 599, 48593), (293, 1913, 46619), (181, 1087, 47837), (601, 4421, 43223), (317, 2099, 46441), (709, 5381, 42181), (1093, 8761, 38153), (2879, 26189, 19819), (307, 2027, 46619), (907, 7057, 40163), (311, 2063, 46619), (173, 1031, 48131), (139, 797, 48533), (317, 2099, 46619), (337, 2269, 46441), (139, 797, 48593), (743, 5651, 42043), (211, 1297, 47837), (151, 877, 48533), (2207, 19463, 26783), (349, 2351, 46441), (151, 877, 48593), (353, 2381, 46441), (223, 1409, 47837), (3, 5, 50177), (5, 11, 50177), (7, 17, 50177), (1231, 10009, 37061), (2081, 18149, 28307), (13, 41, 50177), (211, 1297, 48131), (17, 59, 50177), (173, 1031, 48593), (181, 1087, 48533), (23, 83, 50177), (499, 3559, 45061), (181, 1087, 48593), (719, 5441, 42697), (31, 127, 50177), (673, 5021, 43223), (2579, 23087, 23431), (907, 7057, 40897), (199, 1217, 48533), (41, 179, 50177), (43, 191, 50177), (199, 1217, 48593), (971, 7649, 40277)]

def K (n : ℕ) (t : ℕ × ℕ × ℕ) : Bool :=
  decide (t.1 ≤ 2 * n ∧ t.2.1 < 56000 ∧ t.2.2 + 2 * n < 56000) && P.testBit t.1 && P.testBit (2 * n - t.1) &&
    P.testBit t.2.1 && pc t.2.1 == t.1 - 1 && P.testBit t.2.2 && pc t.2.2 == 2 * n - t.1 - 1 &&
    P.testBit (t.2.1 - t.1 + 1) && P.testBit (t.2.2 + (2 * n - t.1) + 1)

theorem hc : (List.range 121).all fun i => K (i + 2480) (W.getD i (0, 0, 0)) := by
  decide +kernel

end R2W

open R2W in
theorem OMA.solution : OMA.R_oeis_a235330_R1.H1 := by
  intro n h1 h2
  have h := List.all_eq_true.1 hc (n - 2480) (List.mem_range.2 (by omega))
  rw [show n - 2480 + 2480 = n by omega] at h
  generalize W.getD (n - 2480) (0, 0, 0) = t at h
  obtain ⟨p, x, y⟩ := t
  simp only [K, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, and_assoc] at h
  obtain ⟨hle, hx0, hy0, hp, hq, hx, hpx, hy, hpy, hu, hv⟩ := h
  have pp := P_bit (by omega) hp
  have ex : OMA.S_oeis_a235330.pr p = x := nth_eq hx0 hx hpx
  have ey : OMA.S_oeis_a235330.pr (2 * n - p) = y := nth_eq (by omega) hy hpy
  have hs : {t : ℕ × ℕ | OMA.S_oeis_a235330.P n t.1 t.2}.Finite :=
    ((Set.finite_Iic (2 * n)).prod (Set.finite_Iic (2 * n))).subset fun t ht => by
      have := ht.1
      exact Set.mem_prod.2 ⟨Set.mem_Iic.2 (by omega), Set.mem_Iic.2 (by omega)⟩
  unfold OMA.S_oeis_a235330.a
  refine (Set.ncard_pos hs).2 ⟨(p, 2 * n - p), ?_⟩
  simp only [Set.mem_setOf_eq, OMA.S_oeis_a235330.P, ex, ey]
  have := pp.two_le
  exact ⟨by omega, pp, P_bit (by omega) hq, P_bit (by omega) hu, P_bit (by omega) hv⟩
