import OMAReductions.R_oeis_a276830_R1
-- Credit: @LordMike (the multiples masks `dbl`/`pm` and `U` from the project kernel toolkit, KT_Tools)

/-! `B` marks the multiples `c * (a * b)`, `c ≥ 2`, of `a * b` for `2 ≤ a ≤ 46 ≤ …`, `a ≤ b ≤ 223`; up to
`X = 10 ^ 5` these are all numbers with three or more prime factors, so a bit `m` of `GM` (`1 ≤ m ≤ X`, off
`B`) has `0 < m` and at most two. `A k` / `D k` mark the `n` that are `t ^ 2 + m`, `m ∈ GM`, `2 t + 1` prime,
for at least one / two `t < k`; the kernel checks both masks on `[2, X]`. -/

namespace A276830s

open OMA.S_oeis_a276830

def F : ℕ := Nat.factorial 316

def C (q : ℕ) : Bool :=
  decide (2 ≤ q) && (Nat.gcd q F == 1 || decide (q ≤ 316) && Nat.gcd q (q - 1).factorial == 1)

theorem C_prime {q : ℕ} (h : C q = true) (hq : q < 100489) : q.Prime := by
  simp only [C, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at h
  by_contra hn
  have h2 := Nat.minFac_sq_le_self (by omega) hn
  have hd := Nat.minFac_prime (show q ≠ 1 by omega)
  have h3 := hd.two_le
  have hlt : q.minFac < q := by nlinarith
  have key : ∀ k, q.minFac ≤ k → Nat.gcd q k.factorial = 1 → False := fun k hk hg => by
    have := Nat.dvd_gcd (Nat.minFac_dvd q) (Nat.dvd_factorial hd.pos hk)
    rw [hg, Nat.dvd_one] at this
    exact hd.one_lt.ne' this
  rcases h.2 with h | ⟨-, h⟩
  · exact key 316 (by nlinarith) h
  · exact key (q - 1) (by omega) h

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

def U (f : ℕ → ℕ) : List ℕ → ℕ
  | [] => 0
  | a :: l => f a ||| U f l

theorem U_bit (f : ℕ → ℕ) (i : ℕ) : ∀ l, (U f l).testBit i = true ↔ ∃ a ∈ l, (f a).testBit i = true
  | [] => by simp [U]
  | a :: l => by simp only [U, Nat.testBit_or, Bool.or_eq_true, U_bit f i l, List.mem_cons, exists_eq_or_imp]

def X : ℕ := 100000

def B : ℕ := U (fun a => U (fun b => pm X (a * b)) (List.range' a (224 - a))) (List.range' 2 45)

def GC : ℕ := (2 ^ X - 1) <<< 1

def GM : ℕ := GC ^^^ (B &&& GC)

theorem gc_bit {L m : ℕ} (h : ((2 ^ L - 1) <<< 1).testBit m = true) : 1 ≤ m ∧ m ≤ L := by
  rw [Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  omega

theorem GM_bit {m : ℕ} (h : GM.testBit m = true) : 0 < m ∧ (Nat.primeFactorsList m).length ≤ 2 := by
  have hg : GC.testBit m = true ∧ B.testBit m = false := by
    rw [GM, Nat.testBit_xor, Nat.testBit_and] at h
    revert h
    cases GC.testBit m <;> cases B.testBit m <;> decide
  have hm : 1 ≤ m ∧ m ≤ X := gc_bit hg.1
  refine ⟨hm.1, ?_⟩
  by_contra hl
  replace hl := not_le.1 hl
  have hprod := Nat.prod_primeFactorsList (show m ≠ 0 by omega)
  have hpr : ∀ p ∈ m.primeFactorsList, p.Prime := fun p hp => Nat.prime_of_mem_primeFactorsList hp
  have hs := (Nat.primeFactorsList_sorted m).pairwise
  generalize m.primeFactorsList = l at hl hprod hpr hs
  rcases l with _ | ⟨x, _ | ⟨y, _ | ⟨z, r⟩⟩⟩
  · simp at hl
  · simp at hl
  · simp at hl
  simp only [List.pairwise_cons, List.mem_cons] at hs
  have hxy : x ≤ y := hs.1 y (by simp)
  have hyz : y ≤ z := hs.2.1 z (by simp)
  have hx := (hpr x (by simp)).two_le
  have hr : 0 < r.prod := List.prod_pos fun p hp => (hpr p (by simp [hp])).pos
  simp only [List.prod_cons] at hprod
  set c := z * r.prod with hc
  have hyc : y ≤ c := le_trans hyz (Nat.le_mul_of_pos_right z hr)
  have hX : m ≤ 100000 := hm.2
  have hx46 : x ≤ 46 := by
    by_contra h
    have : 47 * 47 * 47 ≤ x * y * c := Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
    nlinarith
  have hy : y ≤ 223 := by
    by_contra h
    have : 2 * 224 * 224 ≤ x * y * c := Nat.mul_le_mul (Nat.mul_le_mul hx (by omega)) (by omega)
    nlinarith
  have hb : (pm X (x * y)).testBit m = true := by
    rw [pm_testBit X (x * y) (Nat.mul_pos (by omega) (by omega)), decide_eq_true_eq]
    have e1 : X / (x * y) < 2 ^ pj X (x * y) := Nat.lt_log2_self
    have e2 := Nat.lt_mul_div_succ X (Nat.mul_pos (by omega : 0 < x) (by omega : 0 < y))
    have e3 : x * y * (X / (x * y) + 1) ≤ x * y * 2 ^ pj X (x * y) := Nat.mul_le_mul_left (x * y) e1
    have e4 := Nat.mul_le_mul_left (x * y) (show 2 ≤ c by omega)
    refine ⟨by nlinarith, ⟨c, by rw [← hprod]; ring⟩, ?_⟩
    have : m ≤ X := hm.2
    nlinarith
  have : B.testBit m = true := (U_bit _ m _).2 ⟨x, List.mem_range'_1.2 ⟨hx, by omega⟩,
    (U_bit _ m _).2 ⟨y, List.mem_range'_1.2 ⟨hxy, by omega⟩, hb⟩⟩
  exact absurd (this.symm.trans hg.2) (by decide)

def W (k : ℕ) : ℕ := bif C (2 * k + 1) then GM <<< k ^ 2 else 0

theorem W_bit {k n : ℕ} (h : (W k).testBit n = true) :
    C (2 * k + 1) = true ∧ k ^ 2 ≤ n ∧ GM.testBit (n - k ^ 2) = true := by
  unfold W at h
  cases hc : C (2 * k + 1) <;> rw [hc] at h
  · simp at h
  · simp only [cond_true, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨rfl, h⟩

def A : ℕ → ℕ
  | 0 => 0
  | k + 1 => A k ||| W k

def D : ℕ → ℕ
  | 0 => 0
  | k + 1 => D k ||| (A k &&& W k)

theorem A_bit {n : ℕ} : ∀ {k}, (A k).testBit n = true → ∃ t < k, (W t).testBit n = true
  | 0, h => by simp [A] at h
  | k + 1, h => by
    rw [A, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · obtain ⟨t, ht, h⟩ := A_bit h
      exact ⟨t, by omega, h⟩
    · exact ⟨k, by omega, h⟩

theorem D_bit {n : ℕ} : ∀ {k}, (D k).testBit n = true →
    ∃ t < k, ∃ s < k, t ≠ s ∧ (W t).testBit n = true ∧ (W s).testBit n = true
  | 0, h => by simp [D] at h
  | k + 1, h => by
    rw [D, Nat.testBit_or, Nat.testBit_and, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨h1, h2⟩
    · obtain ⟨t, ht, s, hs, h⟩ := D_bit h
      exact ⟨t, by omega, s, by omega, h⟩
    · obtain ⟨t, ht, h⟩ := A_bit h1
      exact ⟨t, by omega, k, by omega, by omega, h, h2⟩

def EL : List ℕ := [2, 3, 4, 9, 17, 21, 25, 33, 49, 109, 169, 189, 361, 841, 961, 12769, 19321]

def E : ℕ := U (2 ^ ·) EL

theorem E_bit {n : ℕ} (h : E.testBit n = true) :
    n ∈ ({2, 3, 4, 9, 17, 21, 25, 33, 49, 109, 169, 189, 361, 841, 961, 12769, 19321} : Finset ℕ) := by
  obtain ⟨a, ha, h⟩ := (U_bit _ n EL).1 h
  rw [Nat.testBit_two_pow, decide_eq_true_eq] at h
  subst h
  simpa [EL] using ha

set_option maxRecDepth 100000 in
theorem hA : (A 317 >>> 2) % 2 ^ 99999 = 2 ^ 99999 - 1 := by decide +kernel

set_option maxRecDepth 100000 in
theorem hD : ((D 317 ||| E) >>> 2) % 2 ^ 99999 = 2 ^ 99999 - 1 := by decide +kernel

theorem bit_of {N a L n : ℕ} (h : (N >>> a) % 2 ^ L = 2 ^ L - 1) (h1 : a ≤ n) (h2 : n < a + L) :
    N.testBit n = true := by
  have := congrArg (Nat.testBit · (n - a)) h
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one, Nat.testBit_shiftRight] at this
  rw [Nat.add_sub_cancel' h1] at this
  simpa [show n - a < L by omega] using this

theorem fs (n : ℕ) : {t : ℕ × ℕ | P n t.1 t.2}.Finite := by
  refine (Finset.finite_toSet (Finset.range (2 * n + 3) ×ˢ Finset.range (n + 1))).subset fun t ht => ?_
  have ht : P n t.1 t.2 := ht
  obtain ⟨-, -, h, -, -⟩ := ht
  have := Nat.le_self_pow two_ne_zero ((t.1 - 1) / 2)
  simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio]
  omega

theorem el {n t : ℕ} (ht : t < 317) (h : (W t).testBit n = true) : P n (2 * t + 1) (n - t ^ 2) := by
  obtain ⟨hc, hle, hg⟩ := W_bit h
  obtain ⟨h0, hl⟩ := GM_bit hg
  exact ⟨C_prime hc (by omega), ⟨t, rfl⟩, by rw [show (2 * t + 1 - 1) / 2 = t by omega]; omega, h0, hl⟩

end A276830s

open OMA.S_oeis_a276830 A276830s in
theorem OMA.solution : OMA.R_oeis_a276830_R1.H1 := by
  intro n h0 hn
  refine ⟨fun h1 => ?_, fun ha => ?_⟩
  · obtain ⟨t, ht, h⟩ := A_bit (bit_of hA (by omega) (by omega) : (A 317).testBit n = true)
    exact (Set.ncard_pos (fs n)).2 ⟨(2 * t + 1, n - t ^ 2), el ht h⟩
  rcases Nat.lt_or_ge 1 n with h1 | h1
  · have hb := (bit_of hD (by omega) (by omega) : (D 317 ||| E).testBit n = true)
    rw [Nat.testBit_or, Bool.or_eq_true] at hb
    rcases hb with hb | hb
    · obtain ⟨t, ht, s, hs, hts, h1, h2⟩ := D_bit hb
      have := (Set.one_lt_ncard (fs n)).2 ⟨(2 * t + 1, n - t ^ 2), el ht h1, (2 * s + 1, n - s ^ 2), el hs h2,
        fun e => hts (by simp only [Prod.mk.injEq] at e; omega)⟩
      simp only [a] at ha
      omega
    · exact E_bit hb
  · have : a n = 0 := by
      rw [a, Set.ncard_eq_zero (fs n)]
      ext ⟨p, m⟩
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨hp, ho, he, hm, -⟩
      have := hp.two_le
      have : p ≠ 2 := fun e => by subst e; exact absurd ho (by decide)
      have : (p - 1) / 2 = 0 := by
        by_contra hc
        have : 1 ≤ ((p - 1) / 2) ^ 2 := Nat.one_le_pow _ _ (by omega)
        omega
      omega
    omega
