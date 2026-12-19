import OMAReductions.R_oeis_a238289_R1
-- Credit: @LordMike (the bit-mask sieve `dbl`/`pm`/`cm` and `U` from the project kernel toolkit, KT_Tools)

/-! The bits of `P` below `852000` are exactly the primes (`P_bit`, `bit_P`). `cP x` counts the set bits of
`P` below `x` (`cnt3`): whole `1024`-bit chunks (`pcq`), then whole bytes (`pwr`, by the nibble table `T8`),
then single bits; so `cP x = k` with `x` prime gives `Nat.nth Nat.Prime k = x` (`nth_eq`). For each
`n ≤ 100` the list `W` holds `k` with `prime(n)`, `prime(k n)` and `prime((k + 1) n)`, all checked by the
kernel with `prime((k + 2) n) = 2 prime((k + 1) n) - prime(k n)`. -/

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

def P : ℕ := (2 ^ 852000 - 1) ^^^ (cm 852000 (List.range' 2 923) ||| 3)

theorem P_bit {j : ℕ} (hj : j < 852000) (h : P.testBit j = true) : j.Prime := by
  simp [P, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, Nat.testBit_or, hj] at h
  have h' := h.2
  refine sp (B := 923) ?_ hj (by norm_num <;> omega) h.1
  by_contra hc
  interval_cases j <;> revert h' <;> decide

theorem bit_P {j : ℕ} (hj : j < 852000) (hp : j.Prime) : P.testBit j = true := by
  have h2 := hp.two_le
  have hc : (cm 852000 (List.range' 2 923)).testBit j = false := by
    by_contra hc
    obtain ⟨q, hq, h1, h3, -⟩ := (cm_testBit 852000 (List.range' 2 923) (fun p hp => by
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

theorem nth_eq {x k : ℕ} (h1 : x < 852000) (h2 : P.testBit x = true) (h3 : cP x = k) :
    Nat.nth Nat.Prime k = x := by
  have : Nat.count Nat.Prime x = cP x := by
    rw [← cnt3, Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
    congr 1
    refine Finset.filter_congr fun i hi => ?_
    have := Finset.mem_range.1 hi
    exact ⟨fun h => bit_P (by omega) h, fun h => P_bit (by omega) h⟩
  rw [← h3, ← this]
  exact Nat.nth_count (P_bit h1 h2)

def W : List (ℕ × ℕ × ℕ × ℕ) := [(2, 2, 3, 5), (2, 3, 7, 13), (17, 5, 233, 251), (4, 7, 53, 71), (1, 11, 11, 29), (1, 13, 13, 37), (59, 17, 2843, 2903), (3, 19, 89, 131), (56, 23, 3607, 3673), (1, 29, 29, 71), (39, 31, 2971, 3079), (10, 37, 659, 743), (9, 41, 643, 733), (130, 43, 15607, 15733), (2, 47, 113, 197), (18, 53, 1877, 2003), (11, 59, 1117, 1249), (7, 61, 701, 827), (80, 67, 12739, 12919), (67, 71, 11059, 11251), (2, 73, 181, 307), (19, 79, 2887, 3079), (27, 83, 4591, 4789), (17, 89, 2801, 3011), (92, 97, 20357, 20627), (73, 101, 16363, 16633), (180, 103, 47119, 47389), (65, 107, 15607, 15859), (5, 109, 829, 1033), (110, 113, 30559, 30871), (282, 127, 90263, 90641), (4, 131, 719, 941), (6, 137, 1213, 1453), (8, 139, 1747, 2017), (16, 149, 4057, 4357), (2, 151, 359, 593), (23, 157, 6577, 6907), (198, 163, 76487, 76919), (20, 167, 5939, 6299), (3, 173, 659, 941), (99, 179, 38501, 38921), (83, 181, 32491, 32917), (217, 191, 96953, 97463), (13, 193, 4157, 4547), (110, 197, 48049, 48541), (28, 199, 10531, 10987), (16, 211, 5711, 6131), (6, 223, 1877, 2267), (5, 227, 1553, 1931), (3, 229, 863, 1223), (144, 233, 74449, 75013), (31, 239, 13633, 14143), (9, 241, 3389, 3821), (187, 251, 105913, 106501), (176, 257, 101089, 101653), (145, 263, 83177, 83813), (75, 269, 40829, 41399), (11, 271, 4729, 5233), (43, 277, 22709, 23291), (424, 281, 292703, 293507), (4, 283, 1549, 2011), (54, 293, 31079, 31721), (272, 307, 189617, 190403), (8, 311, 3671, 4211), (26, 313, 14419, 15013), (131, 317, 89269, 89983), (123, 331, 84523, 85333), (107, 337, 73681, 74449), (8, 347, 4003, 4591), (4, 349, 1811, 2357), (52, 353, 34549, 35323), (9, 359, 4813, 5443), (127, 367, 96233, 97103), (84, 373, 61813, 62653), (264, 379, 222289, 223219), (33, 383, 22409, 23159), (145, 389, 118399, 119299), (663, 397, 634937, 635969), (16, 401, 10303, 11083), (285, 409, 259537, 260569), (39, 419, 29033, 29921), (75, 421, 61043, 61991), (42, 431, 32491, 33331), (193, 433, 178603, 179533), (42, 439, 33343, 34213), (73, 443, 62533, 63493), (40, 449, 32423, 33317), (158, 457, 150617, 151637), (27, 461, 21401, 22259), (142, 463, 137251, 138337), (575, 467, 643507, 644647), (351, 479, 379909, 381169), (109, 487, 106349, 107441), (49, 491, 44263, 45307), (711, 499, 848933, 850253), (13, 503, 10163, 11087), (576, 509, 690919, 692221), (55, 521, 52813, 53881), (519, 523, 630593, 631901), (29, 541, 26399, 27449)]

def ok (x i : ℕ) : Bool := decide (x < 852000) && P.testBit x && cP x == i

def K (n : ℕ) (t : ℕ × ℕ × ℕ × ℕ) : Bool :=
  decide (0 < t.1 ∧ t.1 < 3 * t.2.1 + 9 ∧ t.2.2.1 ≤ 2 * t.2.2.2) && ok t.2.1 (n - 1) &&
    ok t.2.2.1 (t.1 * n - 1) && ok t.2.2.2 ((t.1 + 1) * n - 1) && ok (2 * t.2.2.2 - t.2.2.1) ((t.1 + 2) * n - 1)

set_option maxHeartbeats 0 in
theorem hc : (List.range 100).all fun i => K (i + 1) (W.getD i (0, 0, 0, 0)) := by decide +kernel

end R2W

open R2W in
theorem OMA.solution : OMA.R_oeis_a238289_R1.H1 := by
  intro n h1 h2
  have h := List.all_eq_true.1 hc (n - 1) (List.mem_range.2 (by omega))
  rw [show n - 1 + 1 = n by omega] at h
  generalize W.getD (n - 1) (0, 0, 0, 0) = t at h
  obtain ⟨k, x0, x1, x2⟩ := t
  simp only [K, ok, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, and_assoc] at h
  obtain ⟨hk, hb, hle, a1, b1, c1, a2, b2, c2, a3, b3, c3, a4, b4, c4⟩ := h
  have e0 : OMA.S_oeis_a238289.pr n = x0 := nth_eq a1 b1 c1
  have e1 : OMA.S_oeis_a238289.pr (k * n) = x1 := nth_eq a2 b2 c2
  have e2 : OMA.S_oeis_a238289.pr ((k + 1) * n) = x2 := nth_eq a3 b3 c3
  have e3 : OMA.S_oeis_a238289.pr ((k + 2) * n) = 2 * x2 - x1 := nth_eq a4 b4 c4
  have hS : k ∈ {k : ℕ | 0 < k ∧ OMA.S_oeis_a238289.pr (k * n) + OMA.S_oeis_a238289.pr ((k + 2) * n) =
      2 * OMA.S_oeis_a238289.pr ((k + 1) * n)} := ⟨hk, by rw [e1, e2, e3]; omega⟩
  unfold OMA.S_oeis_a238289.a
  refine ⟨(Nat.sInf_mem ⟨k, hS⟩).1, ?_⟩
  rw [e0]
  exact lt_of_le_of_lt (Nat.sInf_le hS) hb
