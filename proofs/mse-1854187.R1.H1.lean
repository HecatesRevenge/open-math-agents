import OMAReductions.R_mse_1854187_R1
-- Credit: @LordMike (the bit-mask sieve `dbl`/`pm`/`cm` from the project kernel toolkit, KT_Tools)

/-! `cm` marks every multiple `k * p` (`k ≥ 2`) of each `p ∈ [2, 328]` below `108000`, so an unmarked
`i ≥ 2` is prime. For `m ∈ M`, bit `i` of `bad C m` is set when `i + 2 m` or `i + 4 m` is marked; the
kernel checks that no odd `i = 2 x + 1 ≤ 100001` is set in every `bad C m`. -/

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

def bad (C m : ℕ) : ℕ := (C >>> (2 * m)) ||| (C >>> (4 * m))

def cov (C : ℕ) : List ℕ → ℕ → ℕ
  | [], a => a
  | m :: l, a => cov C l (a &&& bad C m)

theorem cov_testBit (C : ℕ) : ∀ l a i, (cov C l a).testBit i = (a.testBit i && l.all fun m => (bad C m).testBit i)
  | [], a, i => by simp [cov]
  | m :: l, a, i => by rw [cov, cov_testBit C l, Nat.testBit_and, List.all_cons, Bool.and_assoc]

def M : List ℕ := [0,105,385,273,165,455,147,390,715,429,231,665,255,1001,435,1309,759,935,51,285,215,627,637,1218,598,1015,30,924,986,276,697,110,867,585,728,1488,29,159,418,465,1010,897,1442,225,655,951,374,1953,988,558,782,189,1045,300,1981,1275,1655,1767,779,1491,191,1248,1615,1935,923,1059,497,327,1205,315,736,816,595,1140,817,438,846,1349,1674,976,567,434,1105,1287,1283,1245,1520,1740,1836,650,1203,47,432,25,1995,238,1847,714,768,1161,1856,39,290,388,222,305,402,22,213,1515,76,532,1035]

/-- Evaluate `m` once in the kernel and hand `f` the resulting literal. -/
def withVal {α : Type} (m : ℕ) (f : ℕ → α) : α :=
  match m + 1 with
  | 0 => f m
  | k + 1 => f k

theorem withVal_eq {α : Type} (m : ℕ) (f : ℕ → α) : withVal m f = f m := rfl

set_option maxRecDepth 100000 in
theorem hc : M.all (· < 1999) ∧
    withVal (cm 108000 (List.range' 2 328) ||| 3) (fun C => cov C M ((dbl 2 16 % 2 ^ 100001) <<< 1)) = 0 := by
  decide +kernel

theorem OMA.solution : OMA.R_mse_1854187_R1.H1 := by
  intro x hx
  have h := hc.2
  rw [withVal_eq] at h
  have h := congrArg (Nat.testBit · (2 * x + 1)) h
  simp only [Nat.zero_testBit, cov_testBit, Nat.testBit_shiftLeft, Nat.testBit_mod_two_pow,
    dbl_testBit 2 two_pos] at h
  simp only [show 2 * x + 1 - 1 = 2 * x by omega, show 2 * x + 1 ≥ 1 by omega,
    show 2 * x < 100001 by omega, show 2 ∣ 2 * x from ⟨x, rfl⟩, show 2 * x < 2 * 2 ^ 16 by omega,
    decide_true, and_self, Bool.true_and, List.all_eq_false] at h
  obtain ⟨m, hm, hb⟩ := h
  have hm' : m < 1999 := by simpa using List.all_eq_true.1 hc.1 m hm
  simp only [bad, Nat.testBit_or, Nat.testBit_shiftRight, Bool.or_eq_true, not_or, Bool.not_eq_true] at hb
  have h3 : ∀ j, (3 : ℕ).testBit j = false → 2 ≤ j := fun j hj => by
    by_contra hc; interval_cases j <;> revert hj <;> decide
  refine ⟨m, ?_, ?_⟩
  · have := hb.1
    exact (show 2 * x + 1 + 2 * m = 2 * m + (2 * x + 1) by ring) ▸
      sp (B := 328) (N := 108000) (h3 _ this.2) (by omega) (by norm_num <;> omega) this.1
  · have := hb.2
    exact (show 2 * x + 1 + 4 * m = 4 * m + (2 * x + 1) by ring) ▸
      sp (B := 328) (N := 108000) (h3 _ this.2) (by omega) (by norm_num <;> omega) this.1
