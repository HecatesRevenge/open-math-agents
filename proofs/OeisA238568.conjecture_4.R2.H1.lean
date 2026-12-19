import OMAReductions.R_OeisA238568_conjecture_4_R2
import Mathlib

/-!
# OEIS A238568, conjecture 4, for `3 ≤ n ≤ 5000`

For every such `n` some `k = n - d` with `d ≤ 65` makes `π(n²) - π(k n)` prime. One bit per odd number, the
kernel sieves the segment `((n - d) n, n²]` of each block of `98` values of `n` (51 blocks), marking the odd
multiples of each prime `p` with the closed form `(2 ^ (p m + s) - 2 ^ s) / (2 ^ p - 1)`, and counts the primes
of each window of at most `8192` bits with a SWAR popcount.
-/

namespace OMA.A238568c4s

open Finset

/-! ### Counting set bits with lane sums (SWAR) -/

/-- The sum of the first `n` lanes of width `w` of `x`. -/
def ls (w : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, x => x % 2 ^ w + ls w n (x / 2 ^ w)

theorem ls_eq (w : ℕ) : ∀ n x, ls w n x = ∑ i ∈ range n, x / 2 ^ (w * i) % 2 ^ w
  | 0, x => by simp [ls]
  | n + 1, x => by
    rw [ls, ls_eq w n, sum_range_succ', add_comm]
    simp only [Nat.div_div_eq_div_mul, ← pow_add, mul_zero, pow_zero, Nat.div_one]
    congr 1
    exact sum_congr rfl fun i _ => by rw [show w * (i + 1) = w + w * i by ring]

theorem ls_add (w : ℕ) : ∀ n A B, (∀ i < n, A / 2 ^ (w * i) % 2 ^ w + B / 2 ^ (w * i) % 2 ^ w < 2 ^ w) →
    ls w n (A + B) = ls w n A + ls w n B
  | 0, _, _, _ => rfl
  | n + 1, A, B, h => by
    have h0 := h 0 (by omega)
    simp only [mul_zero, pow_zero, Nat.div_one] at h0
    have e2 : (A + B) / 2 ^ w = A / 2 ^ w + B / 2 ^ w := by
      rw [Nat.add_div (by positivity), if_neg (by omega), add_zero]
    rw [ls, ls, ls, Nat.add_mod, Nat.mod_eq_of_lt h0, e2, ls_add w n (A / 2 ^ w) (B / 2 ^ w) fun i hi => by
      have := h (i + 1) (by omega)
      rwa [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, ← pow_add, show w + w * i = w * (i + 1) by ring]]
    ring

theorem ls_one (x : ℕ) : ∀ n, ls 1 n x = Nat.count (fun i => x.testBit i) n
  | 0 => rfl
  | n + 1 => by
    rw [ls_eq, sum_range_succ, ← ls_eq, ls_one x n, Nat.count_succ, Nat.testBit_eq_decide_div_mod_eq, one_mul, pow_one]
    rcases Nat.mod_two_eq_zero_or_one (x / 2 ^ n) with h | h <;> simp [h]

/-- Ones in the low half of each of `2 ^ j` lanes of width `2 w`. -/
def mk (w : ℕ) : ℕ → ℕ
  | 0 => 2 ^ w - 1
  | j + 1 => mk w j ||| (mk w j <<< (2 * w * 2 ^ j))

theorem mk_testBit (w : ℕ) : ∀ j t, (mk w j).testBit t = decide (t < 2 * w * 2 ^ j ∧ t % (2 * w) < w)
  | 0, t => by
    rw [mk, Nat.testBit_two_pow_sub_one, pow_zero, mul_one, Bool.eq_iff_iff, decide_eq_true_eq,
      decide_eq_true_eq]
    constructor
    · intro h; exact ⟨by omega, by rwa [Nat.mod_eq_of_lt (by omega)]⟩
    · rintro ⟨h1, h2⟩; rwa [Nat.mod_eq_of_lt h1] at h2
  | j + 1, t => by
    rw [mk, Nat.testBit_or, Nat.testBit_shiftLeft, mk_testBit w j, mk_testBit w j,
      show 2 * w * 2 ^ (j + 1) = 2 * (2 * w * 2 ^ j) by ring]
    have key : 2 * w * 2 ^ j ≤ t → (t - 2 * w * 2 ^ j) % (2 * w) = t % (2 * w) := fun h => Nat.sub_mul_mod h
    rw [Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, ge_iff_le]
    generalize 2 * w * 2 ^ j = s at key ⊢
    rcases Nat.lt_or_ge t s with h | h
    · constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, -⟩) <;> [exact ⟨by omega, h2⟩; omega]
      · rintro ⟨-, h2⟩; exact Or.inl ⟨h, h2⟩
    · rw [key h]
      constructor
      · rintro (⟨h1, -⟩ | ⟨-, h1, h2⟩) <;> [omega; exact ⟨by omega, h2⟩]
      · rintro ⟨h1, h2⟩; exact Or.inr ⟨h, by omega, h2⟩

theorem and_lane (w j x i : ℕ) (hw : 0 < w) (hi : i < 2 ^ j) :
    (x &&& mk w j) / 2 ^ (2 * w * i) % 2 ^ (2 * w) = x / 2 ^ (w * (2 * i)) % 2 ^ w := by
  apply Nat.eq_of_testBit_eq; intro t
  rw [← Nat.shiftRight_eq_div_pow, ← Nat.shiftRight_eq_div_pow, Nat.testBit_mod_two_pow,
    Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.testBit_shiftRight, Nat.testBit_and, mk_testBit,
    show w * (2 * i) = 2 * w * i by ring]
  have hb : 2 * w * i + 2 * w ≤ 2 * w * 2 ^ j := by
    rw [← mul_add_one]; exact Nat.mul_le_mul_left _ hi
  rcases Nat.lt_or_ge t (2 * w) with h | h
  · have hm : (2 * w * i + t) % (2 * w) = t := by
      rw [add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h]
    rw [hm]
    by_cases ht : t < w <;> simp [ht, h, show 2 * w * i + t < 2 * w * 2 ^ j by omega]
  · simp [show ¬ t < 2 * w by omega, show ¬ t < w by omega]

/-- One SWAR step: lanes of width `w` summed in pairs into lanes of width `2 w`. -/
def st (w j x : ℕ) : ℕ := (x &&& mk w j) + ((x >>> w) &&& mk w j)

theorem sum_pairs (f : ℕ → ℕ) : ∀ m, ∑ i ∈ range (2 * m), f i = ∑ i ∈ range m, (f (2 * i) + f (2 * i + 1))
  | 0 => by simp
  | m + 1 => by
    rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, sum_range_succ, sum_range_succ, sum_range_succ, sum_pairs f m]
    ring

theorem st_ls (w j x : ℕ) (hw : 0 < w) : ls (2 * w) (2 ^ j) (st w j x) = ls w (2 * 2 ^ j) x := by
  have hww : 2 ^ w + 2 ^ w ≤ 2 ^ (2 * w) := by
    rw [two_mul, pow_add]; nlinarith [Nat.one_lt_two_pow (n := w) (by omega)]
  have hB : ∀ i < 2 ^ j, ((x >>> w) &&& mk w j) / 2 ^ (2 * w * i) % 2 ^ (2 * w) =
      x / 2 ^ (w * (2 * i + 1)) % 2 ^ w := fun i hi => by
    rw [and_lane w j _ i hw hi, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← pow_add,
      show w + w * (2 * i) = w * (2 * i + 1) by ring]
  rw [st, ls_add, ls_eq, ls_eq, ls_eq, sum_pairs, ← sum_add_distrib]
  · refine sum_congr rfl fun i hi => ?_
    rw [and_lane w j x i hw (mem_range.1 hi), hB i (mem_range.1 hi)]
  · intro i hi
    rw [and_lane w j x i hw hi, hB i hi]
    exact lt_of_lt_of_le (Nat.add_lt_add (Nat.mod_lt _ (by positivity)) (Nat.mod_lt _ (by positivity))) hww

/-- `k` SWAR steps on `2 ^ K` bits. -/
def sw (K : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | k + 1, x => st (2 ^ k) (K - (k + 1)) (sw K k x)

theorem sw_ls (K x : ℕ) : ∀ k ≤ K, ls (2 ^ k) (2 ^ (K - k)) (sw K k x) = ls 1 (2 ^ K) x
  | 0, _ => by simp [sw]
  | k + 1, hk => by
    rw [sw, pow_succ', st_ls _ _ _ (by positivity), ← pow_succ', show K - (k + 1) + 1 = K - k by omega]
    exact sw_ls K x k (by omega)

/-- Lane sums are digit sums: `≡` the number modulo `2 ^ w - 1`. -/
theorem ls_mod (w : ℕ) : ∀ c y, ls w c y % (2 ^ w - 1) = y % 2 ^ (w * c) % (2 ^ w - 1)
  | 0, y => by simp [ls, Nat.mod_one]
  | c + 1, y => by
    have h1 : 1 ≤ 2 ^ w := Nat.one_le_two_pow
    have key : ∀ a b M : ℕ, (a + (M + 1) * b) % M = (a + b) % M := fun a b M => by
      rw [show a + (M + 1) * b = a + b + M * b by ring, Nat.add_mul_mod_self_left]
    rw [ls, show w * (c + 1) = w + w * c by ring, pow_add, Nat.mod_mul,
      show y % 2 ^ w + 2 ^ w * (y / 2 ^ w % 2 ^ (w * c)) =
        y % 2 ^ w + ((2 ^ w - 1) + 1) * (y / 2 ^ w % 2 ^ (w * c)) by rw [Nat.sub_add_cancel h1],
      key, Nat.add_mod, ls_mod w c, ← Nat.add_mod]

/-- The number of set bits of `x` below `2 ^ 13`: four SWAR steps to `16`-bit lanes, then the digit sum. -/
def pc (x : ℕ) : ℕ := sw 13 4 x % 2 ^ 8192 % 65535

theorem pc_eq (x : ℕ) : pc x = Nat.count (fun i => x.testBit i) (2 ^ 13) := by
  have h := sw_ls 13 x 4 (by norm_num)
  rw [ls_one] at h
  have hle : Nat.count (fun i => x.testBit i) (2 ^ 13) ≤ 2 ^ 13 := by
    rw [Nat.count_eq_card_filter_range]
    exact (Finset.card_filter_le _ _).trans (Finset.card_range _).le
  rw [pc, ← h, show (8192 : ℕ) = 2 ^ 4 * 2 ^ (13 - 4) by norm_num, show (65535 : ℕ) = 2 ^ 2 ^ 4 - 1 by norm_num,
    ← ls_mod, Nat.mod_eq_of_lt]
  rw [h]; norm_num at hle ⊢; omega

theorem cadd (x a n : ℕ) : Nat.count (fun i => x.testBit i) (a + n) =
    Nat.count (fun i => x.testBit i) a + Nat.count (fun i => ((x >>> a) % 2 ^ n).testBit i) n := by
  rw [Nat.count_add]
  congr 1
  simp only [Nat.count_eq_card_filter_range]
  congr 1
  refine filter_congr fun i hi => ?_
  simp [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, mem_range.1 hi]

theorem cext {y L M : ℕ} (hy : y < 2 ^ L) (h : L ≤ M) :
    Nat.count (fun i => y.testBit i) M = Nat.count (fun i => y.testBit i) L := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [cadd, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hy]
  simp

/-- Bits at `0, p, ..., p (m - 1)`. -/
def rp (p : ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => 1 ||| (rp p m <<< p)

theorem rp_testBit (p : ℕ) (hp : 0 < p) (m i : ℕ) :
    (rp p m).testBit i = decide (p ∣ i ∧ i < p * m) := by
  induction m generalizing i with
  | zero => simp [rp]
  | succ m ih =>
    rw [rp, Nat.testBit_or, Nat.testBit_shiftLeft, ih, show (1 : ℕ) = 2 ^ 0 from rfl, Nat.testBit_two_pow,
      Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, ge_iff_le, mul_add]
    constructor
    · rintro (h | ⟨h1, h2, h3⟩)
      · subst h; exact ⟨dvd_zero p, by positivity⟩
      · refine ⟨?_, by omega⟩
        have := dvd_add h2 (dvd_refl p)
        rwa [Nat.sub_add_cancel h1] at this
    · rintro ⟨h1, h2⟩
      by_cases h : i = 0
      · left; exact h.symm
      · right
        have hpi : p ≤ i := Nat.le_of_dvd (by omega) h1
        exact ⟨hpi, Nat.dvd_sub h1 (dvd_refl p), by omega⟩

theorem rp_mul (p : ℕ) (hp : 0 < p) : ∀ m, rp p m * (2 ^ p - 1) + 1 = 2 ^ (p * m)
  | 0 => by simp [rp]
  | m + 1 => by
    have ih := rp_mul p hp m
    have h1 : 1 < 2 ^ p := Nat.one_lt_two_pow (by omega)
    rw [rp, Nat.lor_comm, ← Nat.shiftLeft_add_eq_or_of_lt h1, Nat.shiftLeft_eq, mul_add, mul_one, pow_add,
      ← ih]
    obtain ⟨M, hM⟩ : ∃ M, 2 ^ p = M + 1 := ⟨2 ^ p - 1, by omega⟩
    rw [hM, Nat.add_sub_cancel]
    ring

/-- The closed form the kernel computes: `rp p m <<< s` by one power, one difference and one quotient. -/
theorem rp_shift (p m s : ℕ) (hp : 0 < p) : (2 ^ (p * m + s) - 2 ^ s) / (2 ^ p - 1) = rp p m <<< s := by
  have h := rp_mul p hp m
  have hM : 0 < 2 ^ p - 1 := by have : 1 < 2 ^ p := Nat.one_lt_two_pow (by omega); omega
  rw [Nat.shiftLeft_eq, pow_add, ← h, show (rp p m * (2 ^ p - 1) + 1) * 2 ^ s - 2 ^ s =
    rp p m * 2 ^ s * (2 ^ p - 1) by rw [add_mul, one_mul, Nat.add_sub_cancel]; ring, Nat.mul_div_cancel _ hM]


/-! ### Segment sieves: bit `u` of `PS L a len` is set iff `2 (a + u) + 1` is prime -/

/-- The index `(3 p - 1) / 2` of `3 p`. -/
def c3 (p : ℕ) : ℕ := (3 * p - 1) / 2

/-- The least `u` with `a + u ≥ c` and `p ∣ a + u - c`. -/
def fo (a p c : ℕ) : ℕ := (c + p * a - a) % p + p * ((c - a) / p)

theorem fo_iff {a p c u : ℕ} (hp : 0 < p) :
    (fo a p c ≤ u ∧ p ∣ u - fo a p c) ↔ (c ≤ a + u ∧ p ∣ a + u - c) := by
  have hpa : a ≤ p * a := Nat.le_mul_of_pos_left a hp
  by_cases h : a ≤ c
  · have hf : fo a p c = c - a := by
      rw [fo, show c + p * a - a = c - a + p * a by omega, Nat.add_mul_mod_self_left, Nat.mod_add_div]
    rw [hf]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨by omega, by rwa [show a + u - c = u - (c - a) by omega]⟩
    · rintro ⟨h1, h2⟩; exact ⟨by omega, by rwa [show u - (c - a) = a + u - c by omega]⟩
  · have h : c < a := by omega
    have hf : fo a p c = (c + p * a - a) % p := by
      rw [fo, show c - a = 0 by omega, Nat.zero_div, mul_zero, add_zero]
    rw [hf]
    generalize hX : c + p * a - a = X
    have hX' : a + X = c + p * a := by omega
    have k1 : (X % p ≤ u ∧ p ∣ u - X % p) ↔ u % p = X % p := by
      constructor
      · rintro ⟨h1, h2⟩
        have := (Nat.modEq_iff_dvd' h1).2 h2
        unfold Nat.ModEq at this; rw [Nat.mod_mod] at this; exact this.symm
      · intro h1; rw [← h1]; exact ⟨Nat.mod_le u p, Nat.dvd_sub_mod u⟩
    have k2 : (c ≤ a + u ∧ p ∣ a + u - c) ↔ c % p = (a + u) % p := by
      constructor
      · rintro ⟨h1, h2⟩; exact (Nat.modEq_iff_dvd' h1).2 h2
      · intro h1; exact ⟨by omega, (Nat.modEq_iff_dvd' (by omega)).1 h1⟩
    have k3 : c % p = (a + X) % p := by rw [hX', Nat.add_mul_mod_self_left]
    rw [k1, k2, k3]
    exact ⟨fun h => (Nat.ModEq.add_left a h).symm, fun h => (Nat.ModEq.add_left_cancel' a h).symm⟩

def pm (len p : ℕ) : ℕ := len / p + 1

def cmS (a len : ℕ) : List ℕ → ℕ
  | [] => 0
  | p :: L => (2 ^ (p * pm len p + fo a p (c3 p)) - 2 ^ fo a p (c3 p)) / (2 ^ p - 1) ||| cmS a len L

theorem cmS_testBit (a len : ℕ) (L : List ℕ) (hL : ∀ p ∈ L, 0 < p) (u : ℕ) :
    (cmS a len L).testBit u = true ↔ ∃ p ∈ L, fo a p (c3 p) ≤ u ∧ p ∣ u - fo a p (c3 p) ∧
      u - fo a p (c3 p) < p * pm len p := by
  induction L with
  | nil => simp [cmS]
  | cons p L ih =>
    rw [cmS, Nat.testBit_or, Bool.or_eq_true, rp_shift _ _ _ (hL p (by simp)), Nat.testBit_shiftLeft,
      rp_testBit p (hL p (by simp)),
      ih (fun q hq => hL q (by simp [hq]))]
    simp

def PS (L : List ℕ) (a len : ℕ) : ℕ := (2 ^ len - 1) &&& ((2 ^ len - 1) ^^^ cmS a len L)

theorem PS_bit {L : List ℕ} {a len u : ℕ} (hL : ∀ p ∈ L, ∃ r, p = 2 * r + 3)
    (hc : ∀ q, q.Prime → q ≠ 2 → q * q ≤ 2 * (a + u) + 1 → q ∈ L) (h1 : 1 ≤ a + u) (hu : u < len) :
    (PS L a len).testBit u = true ↔ (2 * (a + u) + 1).Prime := by
  have hL0 : ∀ p ∈ L, 0 < p := fun p hp => by obtain ⟨r, rfl⟩ := hL p hp; omega
  have hP : (PS L a len).testBit u = !(cmS a len L).testBit u := by
    simp [PS, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, hu]
  rw [hP, Bool.not_eq_true']
  generalize hx : a + u = x at h1 hc
  constructor
  · intro hcm
    by_contra hnp
    have hq := Nat.minFac_prime (show 2 * x + 1 ≠ 1 by omega)
    have hsq := Nat.minFac_sq_le_self (show 0 < 2 * x + 1 by omega) hnp
    obtain ⟨m, hm⟩ := Nat.minFac_dvd (2 * x + 1)
    generalize (2 * x + 1).minFac = q at hq hsq hm
    have hq2 := hq.two_le
    have hqm : q ≤ m := by
      have : q * q ≤ q * m := by rw [← hm, ← pow_two]; exact hsq
      exact Nat.le_of_mul_le_mul_left this (by omega)
    have hqL := hc q hq (by rintro rfl; omega) (by rw [← pow_two]; exact hsq)
    obtain ⟨r, rfl⟩ := hL q hqL
    obtain ⟨s, rfl⟩ : ∃ s, m = 2 * s + 3 := by
      rcases Nat.even_or_odd m with ⟨s, hs⟩ | ⟨s, hs⟩
      · exfalso; have : 2 ∣ 2 * x + 1 := ⟨(2 * r + 3) * s, by rw [hm, hs]; ring⟩
        omega
      · exact ⟨s - 1, by omega⟩
    have e : x = (2 * r + 3) * s + c3 (2 * r + 3) := by
      have : c3 (2 * r + 3) = 3 * r + 4 := by unfold c3; omega
      rw [this]; nlinarith
    have hfo := (fo_iff (a := a) (p := 2 * r + 3) (c := c3 (2 * r + 3)) (u := u) (by omega)).2
      ⟨by omega, ⟨s, by omega⟩⟩
    have hlen : len < (2 * r + 3) * pm len (2 * r + 3) := Nat.lt_mul_div_succ len (by omega)
    have := (cmS_testBit a len L hL0 u).2 ⟨2 * r + 3, hqL, hfo.1, hfo.2, by omega⟩
    rw [hcm] at this; cases this
  · intro hp
    by_contra hcm
    obtain ⟨p, hp0, hf1, hf2, -⟩ := (cmS_testBit a len L hL0 u).1 (by simpa using hcm)
    obtain ⟨r, rfl⟩ := hL p hp0
    obtain ⟨h3, t, ht⟩ := (fo_iff (by omega)).1 ⟨hf1, hf2⟩
    have hc3 : c3 (2 * r + 3) = 3 * r + 4 := by unfold c3; omega
    rw [hx, hc3] at h3 ht
    have e : 2 * x + 1 = (2 * r + 3) * (2 * t + 3) := by
      have : x = (2 * r + 3) * t + (3 * r + 4) := by omega
      rw [this]; ring
    rcases hp.eq_one_or_self_of_dvd (2 * r + 3) ⟨2 * t + 3, e⟩ with h | h
    · omega
    · rw [e] at h; nlinarith

/-! ### The prime list -/

def P0 : ℕ := PS (List.range' 3 63 2) 0 8192

theorem P0_bit {i : ℕ} (h1 : 1 ≤ i) (h : i < 8192) : P0.testBit i = true ↔ (2 * i + 1).Prime := by
  have := @PS_bit (List.range' 3 63 2) 0 8192 i (fun p hp => by
      obtain ⟨r, -, rfl⟩ := List.mem_range'.1 hp; exact ⟨r, by ring⟩)
    (fun q hq h2 hqq => by
      have hq3 := Nat.odd_iff.1 (hq.odd_of_ne_two h2)
      have : q < 128 := by nlinarith
      exact List.mem_range'.2 ⟨(q - 3) / 2, by have := hq.two_le; omega, by have := hq.two_le; omega⟩)
    (by omega) h
  rw [show P0 = PS (List.range' 3 63 2) 0 8192 from rfl]; simpa using this

/-- The odd primes below `5000`. -/
def L1 : List ℕ := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89,
  97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199,
  211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337,
  347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463,
  467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613,
  617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757,
  761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911,
  919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049,
  1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181,
  1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301,
  1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451,
  1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571,
  1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699,
  1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861,
  1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997,
  1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129,
  2131, 2137, 2141, 2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273,
  2281, 2287, 2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393,
  2399, 2411, 2417, 2423, 2437, 2441, 2447, 2459, 2467, 2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549, 2551,
  2557, 2579, 2591, 2593, 2609, 2617, 2621, 2633, 2647, 2657, 2659, 2663, 2671, 2677, 2683, 2687, 2689, 2693,
  2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749, 2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803, 2819,
  2833, 2837, 2843, 2851, 2857, 2861, 2879, 2887, 2897, 2903, 2909, 2917, 2927, 2939, 2953, 2957, 2963, 2969,
  2971, 2999, 3001, 3011, 3019, 3023, 3037, 3041, 3049, 3061, 3067, 3079, 3083, 3089, 3109, 3119, 3121, 3137,
  3163, 3167, 3169, 3181, 3187, 3191, 3203, 3209, 3217, 3221, 3229, 3251, 3253, 3257, 3259, 3271, 3299, 3301,
  3307, 3313, 3319, 3323, 3329, 3331, 3343, 3347, 3359, 3361, 3371, 3373, 3389, 3391, 3407, 3413, 3433, 3449,
  3457, 3461, 3463, 3467, 3469, 3491, 3499, 3511, 3517, 3527, 3529, 3533, 3539, 3541, 3547, 3557, 3559, 3571,
  3581, 3583, 3593, 3607, 3613, 3617, 3623, 3631, 3637, 3643, 3659, 3671, 3673, 3677, 3691, 3697, 3701, 3709,
  3719, 3727, 3733, 3739, 3761, 3767, 3769, 3779, 3793, 3797, 3803, 3821, 3823, 3833, 3847, 3851, 3853, 3863,
  3877, 3881, 3889, 3907, 3911, 3917, 3919, 3923, 3929, 3931, 3943, 3947, 3967, 3989, 4001, 4003, 4007, 4013,
  4019, 4021, 4027, 4049, 4051, 4057, 4073, 4079, 4091, 4093, 4099, 4111, 4127, 4129, 4133, 4139, 4153, 4157,
  4159, 4177, 4201, 4211, 4217, 4219, 4229, 4231, 4241, 4243, 4253, 4259, 4261, 4271, 4273, 4283, 4289, 4297,
  4327, 4337, 4339, 4349, 4357, 4363, 4373, 4391, 4397, 4409, 4421, 4423, 4441, 4447, 4451, 4457, 4463, 4481,
  4483, 4493, 4507, 4513, 4517, 4519, 4523, 4547, 4549, 4561, 4567, 4583, 4591, 4597, 4603, 4621, 4637, 4639,
  4643, 4649, 4651, 4657, 4663, 4673, 4679, 4691, 4703, 4721, 4723, 4729, 4733, 4751, 4759, 4783, 4787, 4789,
  4793, 4799, 4801, 4813, 4817, 4831, 4861, 4871, 4877, 4889, 4903, 4909, 4919, 4931, 4933, 4937, 4943, 4951,
  4957, 4967, 4969, 4973, 4987, 4993, 4999]

theorem L1_eq : L1 = ((List.range' 1 2499).filter fun i => P0.testBit i).map (2 * · + 1) := by
  decide +kernel

theorem L1_odd : ∀ p ∈ L1, ∃ r, p = 2 * r + 3 := by
  intro p hp
  rw [L1_eq] at hp
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hp
  have := (List.mem_range'_1.1 (List.mem_filter.1 hi).1).1
  exact ⟨i - 1, by omega⟩

theorem mem_L1 {q : ℕ} (hq : q.Prime) (h2 : q ≠ 2) (h5 : q < 5000) : q ∈ L1 := by
  have hq3 := Nat.odd_iff.1 (hq.odd_of_ne_two h2)
  have := hq.two_le
  rw [L1_eq]
  refine List.mem_map.2 ⟨q / 2, List.mem_filter.2 ⟨List.mem_range'_1.2 ⟨by omega, by omega⟩, ?_⟩, by omega⟩
  exact (P0_bit (by omega) (by omega)).2 (by rwa [show 2 * (q / 2) + 1 = q by omega])

/-- The segment `[a, a + len)`, sieved by the primes it needs. -/
def SP (a len : ℕ) : ℕ := PS (L1.filter fun q => q * q ≤ 2 * (a + len)) a len

theorem seg_bit {a len u : ℕ} (h1 : 1 ≤ a + u) (hu : u < len) (hN : a + u < 12500000) :
    (SP a len).testBit u = true ↔ (2 * (a + u) + 1).Prime :=
  PS_bit (fun p hp => L1_odd p (List.mem_filter.1 hp).1)
    (fun q hq h2 hqq => List.mem_filter.2 ⟨mem_L1 hq h2 (by nlinarith), decide_eq_true (by omega)⟩) h1 hu

/-! ### Prime counts -/

def Q (i : ℕ) : Prop := 1 ≤ i ∧ (2 * i + 1).Prime

instance : DecidablePred Q := fun i => inferInstanceAs (Decidable (1 ≤ i ∧ (2 * i + 1).Prime))

theorem cntQ : ∀ x, 3 ≤ x → Nat.count Nat.Prime x = 1 + Nat.count Q (x / 2) := by
  intro x h3
  induction x, h3 using Nat.le_induction with
  | base =>
    rw [show (3 : ℕ) / 2 = 1 from rfl, Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
    simp only [show Finset.range 3 = {0, 1, 2} by rfl, show Finset.range 1 = {0} by rfl]
    rw [Finset.filter_singleton, if_neg (show ¬ Q 0 by simp [Q])]
    norm_num [Finset.filter_insert, Finset.filter_singleton, Nat.prime_two]
  | succ x hx ih =>
    rw [Nat.count_succ, ih]
    rcases Nat.even_or_odd x with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · rw [show (m + m + 1) / 2 = (m + m) / 2 by omega, if_neg, add_zero]
      intro hp
      have := hp.eq_one_or_self_of_dvd 2 ⟨m, by ring⟩
      omega
    · rw [show (2 * m + 1 + 1) / 2 = m + 1 by omega, show (2 * m + 1) / 2 = m by omega, Nat.count_succ]
      have : (if (2 * m + 1).Prime then 1 else 0) = (if Q m then 1 else 0) := by
        have : 1 ≤ m := by omega
        by_cases h : (2 * m + 1).Prime <;> simp [h, Q, this]
      rw [this]; omega

theorem win {a len w L : ℕ} (haw : a ≤ w) (hw : 1 ≤ w) (hL : L ≤ 8192) (hb : w + L ≤ a + len)
    (hN : w + L ≤ 12500000) :
    Nat.count Q (w + L) = Nat.count Q w + pc ((SP a len >>> (w - a)) % 2 ^ L) := by
  rw [Nat.count_add, pc_eq, cext (Nat.mod_lt _ (by positivity)) (by norm_num; omega)]
  congr 1
  simp only [Nat.count_eq_card_filter_range]
  congr 1
  refine Finset.filter_congr fun j hj => ?_
  have hj := Finset.mem_range.1 hj
  rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, decide_eq_true hj, Bool.true_and,
    seg_bit (by omega) (by omega) (by omega), show a + (w - a + j) = w + j by omega]
  exact ⟨fun h => h.2, fun h => ⟨by omega, h⟩⟩

/-! ### The search -/

/-- `pi (k n) = 1 + #(Q below A n d)` with `k = n - d`. -/
def A (n d : ℕ) : ℕ := ((n - d) * n + 1) / 2

/-- `c` is `2` or an odd prime below `16384` (by the bits of `P0`). -/
def tc (c : ℕ) : Bool := c == 2 || (c % 2 == 1 && decide (3 ≤ c ∧ c < 16384) && P0.testBit (c / 2))

theorem tc_prime {c : ℕ} (h : tc c = true) : c.Prime := by
  simp only [tc, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  rcases h with h2 | ⟨⟨hodd, h3, h4⟩, hbit⟩
  · rw [h2]; exact Nat.prime_two
  · have := (P0_bit (by omega) (by omega)).1 hbit
    rwa [show 2 * (c / 2) + 1 = c by omega] at this

/-- With `c` primes in `((n - d + 1) n, n ^ 2]`, look for `d` (`k = n - d`), one window of the segment
`SP a len` per step. -/
def srch (n a len : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | f + 1, d, c => decide (d < n ∧ a ≤ A n d ∧ A n (d - 1) - A n d ≤ 8192) &&
      (tc (c + pc ((SP a len >>> (A n d - a)) % 2 ^ (A n (d - 1) - A n d))) ||
        srch n a len f (d + 1) (c + pc ((SP a len >>> (A n d - a)) % 2 ^ (A n (d - 1) - A n d))))

theorem srch_sound {n a len : ℕ} (h3 : 3 ≤ n) (h5 : n ≤ 5000) (hb : A n 0 ≤ a + len)
    (hN : a + len ≤ 12500000) : ∀ f d c, 1 ≤ d → c + Nat.count Q (A n (d - 1)) = Nat.count Q (A n 0) →
    srch n a len f d c = true → ∃ k : ℕ, 0 < k ∧ k < n ∧
      Nat.Prime (Nat.primeCounting (n ^ 2) - Nat.primeCounting (k * n))
  | 0, _, _, _, _, h => by simp [srch] at h
  | f + 1, d, c, hd, hc, h => by
    simp only [srch, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hdn, haw, hL⟩, h⟩ := h
    have hA : A n d ≤ A n (d - 1) :=
      Nat.div_le_div_right (Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _)
    have hA0 : A n (d - 1) ≤ A n 0 :=
      Nat.div_le_div_right (Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _)
    have h1 : 1 ≤ n - d := by omega
    have hk : 3 ≤ (n - d) * n := by nlinarith
    have hnn : n * n ≤ 25000000 := by nlinarith
    have hA2 : 2 ≤ A n d := by unfold A; omega
    have hA0' : A n 0 ≤ 12500000 := by unfold A; rw [Nat.sub_zero]; omega
    have key := win (a := a) (len := len) (w := A n d) (L := A n (d - 1) - A n d) haw (by omega) hL
      (by omega) (by omega)
    rw [Nat.add_sub_cancel' hA] at key
    generalize e : c + pc ((SP a len >>> (A n d - a)) % 2 ^ (A n (d - 1) - A n d)) = c' at h
    have hc' : c' + Nat.count Q (A n d) = Nat.count Q (A n 0) := by omega
    rcases h with h | h
    · refine ⟨n - d, by omega, by omega, ?_⟩
      have e1 : Nat.primeCounting (n ^ 2) = 1 + Nat.count Q (A n 0) := by
        show Nat.count Nat.Prime (n ^ 2 + 1) = _
        rw [cntQ _ (by nlinarith), A, Nat.sub_zero, pow_two]
      have e2 : Nat.primeCounting ((n - d) * n) = 1 + Nat.count Q (A n d) := cntQ _ (by omega)
      rw [e1, e2, show 1 + Nat.count Q (A n 0) - (1 + Nat.count Q (A n d)) = c' by omega]
      exact tc_prime h
    · exact srch_sound h3 h5 hb hN f (d + 1) c' (by omega) (by simpa using hc') h

/-- The check for `n` on the segment `[a, a + len)`. -/
def ok (n a len : ℕ) : Bool := decide (A n 0 ≤ a + len ∧ a + len ≤ 12500000) && srch n a len 66 1 0

theorem grp {n1 m a len : ℕ} (h : (List.range' n1 m).all (fun n => ok n a len) = true) {n : ℕ}
    (h1 : n1 ≤ n) (h2 : n < n1 + m) (h3 : 3 ≤ n) (h5 : n ≤ 5000) : ∃ k : ℕ, 0 < k ∧ k < n ∧
      Nat.Prime (Nat.primeCounting (n ^ 2) - Nat.primeCounting (k * n)) := by
  have := List.all_eq_true.1 h n (List.mem_range'_1.2 ⟨h1, h2⟩)
  simp only [ok, Bool.and_eq_true, decide_eq_true_eq] at this
  exact srch_sound h3 h5 this.1.1 this.1.2 66 1 0 le_rfl (by simp) this.2

/-- The largest `d` the search needs in block `i`. -/
def dt : List ℕ := [18, 16, 39, 36, 41, 43, 31, 38, 30, 37, 23, 26, 31, 39, 37, 43, 45, 40, 54, 43, 43, 30, 27, 33, 34, 55,
  29, 39, 32, 65, 27, 53, 34, 45, 28, 56, 38, 37, 44, 36, 26, 49, 49, 62, 37, 42, 51, 38, 41, 44, 42]

/-- Block `i`: `n = 3 + 98 i, ..., 3 + 98 i + 97` on one segment, from `A (3 + 98 i) (dt[i])`. -/
def grpOK (i : ℕ) : Bool := (List.range' (3 + 98 * i) 98).all fun n =>
  ok n (A (3 + 98 * i) (dt.getD i 0)) (A (3 + 98 * i + 97) 0 - A (3 + 98 * i) (dt.getD i 0))

theorem g0 : grpOK 0 = true := by decide +kernel
theorem g1 : grpOK 1 = true := by decide +kernel
theorem g2 : grpOK 2 = true := by decide +kernel
theorem g3 : grpOK 3 = true := by decide +kernel
theorem g4 : grpOK 4 = true := by decide +kernel
theorem g5 : grpOK 5 = true := by decide +kernel
theorem g6 : grpOK 6 = true := by decide +kernel
theorem g7 : grpOK 7 = true := by decide +kernel
theorem g8 : grpOK 8 = true := by decide +kernel
theorem g9 : grpOK 9 = true := by decide +kernel
theorem g10 : grpOK 10 = true := by decide +kernel
theorem g11 : grpOK 11 = true := by decide +kernel
theorem g12 : grpOK 12 = true := by decide +kernel
theorem g13 : grpOK 13 = true := by decide +kernel
theorem g14 : grpOK 14 = true := by decide +kernel
theorem g15 : grpOK 15 = true := by decide +kernel
theorem g16 : grpOK 16 = true := by decide +kernel
theorem g17 : grpOK 17 = true := by decide +kernel
theorem g18 : grpOK 18 = true := by decide +kernel
theorem g19 : grpOK 19 = true := by decide +kernel
theorem g20 : grpOK 20 = true := by decide +kernel
theorem g21 : grpOK 21 = true := by decide +kernel
theorem g22 : grpOK 22 = true := by decide +kernel
theorem g23 : grpOK 23 = true := by decide +kernel
theorem g24 : grpOK 24 = true := by decide +kernel
theorem g25 : grpOK 25 = true := by decide +kernel
theorem g26 : grpOK 26 = true := by decide +kernel
theorem g27 : grpOK 27 = true := by decide +kernel
theorem g28 : grpOK 28 = true := by decide +kernel
theorem g29 : grpOK 29 = true := by decide +kernel
theorem g30 : grpOK 30 = true := by decide +kernel
theorem g31 : grpOK 31 = true := by decide +kernel
theorem g32 : grpOK 32 = true := by decide +kernel
theorem g33 : grpOK 33 = true := by decide +kernel
theorem g34 : grpOK 34 = true := by decide +kernel
theorem g35 : grpOK 35 = true := by decide +kernel
theorem g36 : grpOK 36 = true := by decide +kernel
theorem g37 : grpOK 37 = true := by decide +kernel
theorem g38 : grpOK 38 = true := by decide +kernel
theorem g39 : grpOK 39 = true := by decide +kernel
theorem g40 : grpOK 40 = true := by decide +kernel
theorem g41 : grpOK 41 = true := by decide +kernel
theorem g42 : grpOK 42 = true := by decide +kernel
theorem g43 : grpOK 43 = true := by decide +kernel
theorem g44 : grpOK 44 = true := by decide +kernel
theorem g45 : grpOK 45 = true := by decide +kernel
theorem g46 : grpOK 46 = true := by decide +kernel
theorem g47 : grpOK 47 = true := by decide +kernel
theorem g48 : grpOK 48 = true := by decide +kernel
theorem g49 : grpOK 49 = true := by decide +kernel
theorem g50 : grpOK 50 = true := by decide +kernel

theorem main : ∀ n : ℕ, 2 < n → n ≤ 5000 → ∃ k : ℕ, 0 < k ∧ k < n ∧
    Nat.Prime (Nat.primeCounting (n ^ 2) - Nat.primeCounting (k * n)) := by
  have hg : ∀ i < 51, grpOK i = true := by
    intro i hi
    interval_cases i
    exacts [g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14, g15, g16, g17, g18, g19, g20, g21, g22, g23, g24, g25, g26, g27, g28, g29, g30, g31, g32, g33, g34, g35, g36, g37, g38, g39, g40, g41, g42, g43, g44, g45, g46, g47, g48, g49, g50]
  intro n h2 h5
  have h := hg ((n - 3) / 98) (by omega)
  unfold grpOK at h
  exact grp h (by omega) (by omega) (by omega) h5

end OMA.A238568c4s

theorem OMA.solution : OMA.R_OeisA238568_conjecture_4_R2.H1 := OMA.A238568c4s.main
