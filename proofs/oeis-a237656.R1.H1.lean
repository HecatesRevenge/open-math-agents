import OMAReductions.R_oeis_a237656_R1
-- Credit: @LordMike (the bit-mask sieve `dbl`/`pm`/`cm` and `U` from the project kernel toolkit, KT_Tools)

/-! The bits of `P` below `3066100` are exactly the primes (`P_bit`, `bit_P`). `cP x` counts the set bits of
`P` below `x` (`cnt3`): whole `1024`-bit chunks (`pcq`), then whole bytes (`pwr`, by the nibble table `T8`),
then single bits; so `Nat.count Nat.Prime x = cP x` (`cntPr`). For each `n ≤ 150` the list `Q` holds
`p = Nat.nth Nat.Prime n`, and the kernel checks that the residues `cP (k ^ 2 + 1) % n` for `1 ≤ k < 2 p - 2`
fill a mask with all bits below `n`. -/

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

def P : ℕ := (2 ^ 3066100 - 1) ^^^ (cm 3066100 (List.range' 2 1751) ||| 3)

theorem P_bit {j : ℕ} (hj : j < 3066100) (h : P.testBit j = true) : j.Prime := by
  simp [P, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, Nat.testBit_or, hj] at h
  have h' := h.2
  refine sp (B := 1751) ?_ hj (by norm_num <;> omega) h.1
  by_contra hc
  interval_cases j <;> revert h' <;> decide

theorem bit_P {j : ℕ} (hj : j < 3066100) (hp : j.Prime) : P.testBit j = true := by
  have h2 := hp.two_le
  have hc : (cm 3066100 (List.range' 2 1751)).testBit j = false := by
    by_contra hc
    obtain ⟨q, hq, h1, h3, -⟩ := (cm_testBit 3066100 (List.range' 2 1751) (fun p hp => by
      have := (List.mem_range'_1.1 hp).1; omega) j).1 (by simpa using hc)
    have := (List.mem_range'_1.1 hq).1
    rcases hp.eq_one_or_self_of_dvd q h3 with h | h <;> omega
  have h3 : (3 : ℕ).testBit j = false :=
    Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right (by norm_num) h2))
  simp [P, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, Nat.testBit_or, hj, hc, h3]

theorem cadd (x a n : ℕ) : Nat.count (fun i => x.testBit i) (a + n) =
    Nat.count (fun i => x.testBit i) a + Nat.count (fun i => ((x >>> a) % 2 ^ n).testBit i) n := by
  rw [Nat.count_add]
  congr 1
  simp only [Nat.count_eq_card_filter_range]
  congr 1
  refine Finset.filter_congr fun i hi => ?_
  simp [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Finset.mem_range.1 hi]

def T8 : ℕ := U (fun b => Nat.count (fun r => b.testBit r) 8 <<< (4 * b)) (List.range 256)

theorem T8_ok : ∀ b < 256, (T8 >>> (4 * b)) % 16 = Nat.count (fun r => b.testBit r) 8 := by decide +kernel

def pwr (w q : ℕ) : ℕ := Nat.rec 0 (fun j acc => acc + (T8 >>> (4 * ((w >>> (8 * j)) % 2 ^ 8))) % 16) q

theorem pwr_eq (w : ℕ) : ∀ q, pwr w q = Nat.count (fun i => w.testBit i) (8 * q)
  | 0 => by simp [pwr]
  | q + 1 => by
    show pwr w q + _ = _
    rw [pwr_eq w q, show 8 * (q + 1) = 8 * q + 8 by ring, cadd,
      ← T8_ok ((w >>> (8 * q)) % 2 ^ 8) (Nat.mod_lt _ (by norm_num))]

def pcq (q : ℕ) : ℕ := Nat.rec 0 (fun m acc => acc + pwr ((P >>> (1024 * m)) % 2 ^ (8 * 128)) 128) q

theorem pcq_eq : ∀ q, pcq q = Nat.count (fun i => P.testBit i) (1024 * q)
  | 0 => by simp [pcq]
  | q + 1 => by
    show pcq q + _ = _
    rw [pcq_eq q, show 1024 * (q + 1) = 1024 * q + 8 * 128 by ring, cadd, pwr_eq]

def cP (x : ℕ) : ℕ :=
  pcq (x / 1024) + pwr ((P >>> (1024 * (x / 1024))) % 2 ^ (x % 1024)) (x % 1024 / 8) +
    Nat.count (fun i => ((((P >>> (1024 * (x / 1024))) % 2 ^ (x % 1024)) >>> (8 * (x % 1024 / 8))) %
      2 ^ (x % 1024 % 8)).testBit i) (x % 1024 % 8)

theorem cnt3 (x : ℕ) : Nat.count (fun i => P.testBit i) x = cP x := by
  have h1 := cadd P (1024 * (x / 1024)) (x % 1024)
  have h2 := cadd ((P >>> (1024 * (x / 1024))) % 2 ^ (x % 1024)) (8 * (x % 1024 / 8)) (x % 1024 % 8)
  rw [Nat.div_add_mod] at h1 h2
  rw [h1, h2, ← pcq_eq, ← pwr_eq, cP, add_assoc]

theorem cntPr {x : ℕ} (h1 : x ≤ 3066100) : Nat.count Nat.Prime x = cP x := by
  rw [← cnt3, Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
  congr 1
  refine Finset.filter_congr fun i hi => ?_
  have := Finset.mem_range.1 hi
  exact ⟨fun h => bit_P (by omega) h, fun h => P_bit (by omega) h⟩

def Q : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877]

set_option maxHeartbeats 0 in
theorem hc : (List.range 150).all fun i => decide (Q.getD i 0 < 878) && P.testBit (Q.getD i 0) &&
    cP (Q.getD i 0) == i + 1 && (List.range (i + 1)).all fun r =>
      (U (fun k => 2 ^ (cP (k ^ 2 + 1) % (i + 1))) (List.range' 1 (2 * Q.getD i 0 - 3))).testBit r := by
  decide +kernel

end R2W

open R2W in
theorem OMA.solution : OMA.R_oeis_a237656_R1.H1 := by
  intro n h0 h150 r hr
  have h := List.all_eq_true.1 hc (n - 1) (List.mem_range.2 (by omega))
  rw [show n - 1 + 1 = n by omega] at h
  generalize Q.getD (n - 1) 0 = p at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨hp, hb⟩, hq⟩, hR⟩ := h
  have ep : Nat.nth Nat.Prime n = p := by
    rw [← hq, ← cntPr (x := p) (by omega)]
    exact Nat.nth_count (P_bit (by omega) hb)
  obtain ⟨k, hk, hkb⟩ := U_bit _ r _ (hR r hr)
  rw [Nat.testBit_two_pow] at hkb
  rw [List.mem_range'_1] at hk
  have hk2 : k ^ 2 + 1 ≤ 3066100 := by
    have : k ≤ 1751 := by omega
    have h2 : k ^ 2 ≤ 1751 ^ 2 := Nat.pow_le_pow_left this 2
    omega
  refine ⟨k, hk.1, by rw [ep]; omega, ?_⟩
  show Nat.count Nat.Prime (k ^ 2 + 1) % n = r
  rw [cntPr hk2]
  exact of_decide_eq_true hkb
