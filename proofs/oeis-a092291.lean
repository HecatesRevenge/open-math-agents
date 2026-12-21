import OMAStatements.S_oeis_a092291

-- Problem: oeis-a092291
-- Credit: @bdolan02
/-!
# Kellner's counterexample to the Bernoulli numerator formula

Roland Bacher suggested the conjecture, T. D. Noe contributed OEIS A092291,
and max-otc registered the Lean statement. Bernd C. Kellner published the
counterexample at the irregular prime 15823 with even index 482.

The binomial recurrence certifies the first divisible Bernoulli numerator.
At index 7610864, Faulhaber's formula and the von Staudt–Clausen theorem in
Mathlib reduce the extra factor of 37 to a power sum modulo 1369. This
factor prevents the predicted term from satisfying the defining quotient.

* Bernd C. Kellner, A conjecture about numerators of Bernoulli numbers
  related to Integer Sequence A092291, §2, https://arxiv.org/abs/math/0410297
* OEIS A092291, https://oeis.org/A092291
-/

namespace KellnerWitness

open Finset

/-- Read the digits from left to right using modular squaring. -/
def powerWord (x : ZMod 1369) : List Bool → ZMod 1369 → ZMod 1369
  | [], y => y
  | b :: bs, y => powerWord x bs (y * y * (if b then x else 1))

def exponentWord : List Bool → ℕ → ℕ
  | [], e => e
  | b :: bs, e => exponentWord bs (2 * e + (if b then 1 else 0))

theorem powerWord_eq (x : ZMod 1369) (bs : List Bool) (e : ℕ) :
    powerWord x bs (x ^ e) = x ^ exponentWord bs e := by
  induction bs generalizing e with
  | nil => rfl
  | cons b bs ih =>
    simp only [powerWord, exponentWord]
    rw [← ih]
    congr 1
    cases b <;> simp [pow_add, two_mul]

def witnessBits : List Bool := [true, true, true, false, true, false, false, false, false, true, false, false, false, false, true, true, true, true, true, false, false, false, false]

theorem witness_power_sum :
    (1369 : ℤ) ∣ ∑ i ∈ range 37, (i : ℤ) ^ 7610864 := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  push_cast
  have hexp : exponentWord witnessBits 0 = 7610864 := by decide
  have eval (x : ZMod 1369) : x ^ 7610864 = powerWord x witnessBits 1 := by
    simpa only [pow_zero, hexp] using (powerWord_eq x witnessBits 0).symm
  simp only [eval]
  decide +kernel

end KellnerWitness

namespace KellnerWitness

open Finset

instance prime37Fact : Fact (Nat.Prime 37) := ⟨by decide⟩

noncomputable abbrev integral37 : Subring ℚ := (Rat.padicValuation 37).integer

theorem recip_prime_integral {p : ℕ} (hp : p.Prime) :
    (37 : ℚ) * (1 / p) ∈ integral37 := by
  by_cases he : p = 37
  · subst p
    norm_num
  · apply integral37.mul_mem (natCast_mem integral37 37)
    apply Rat.padicValuation_le_one_iff.mpr
    have hn : ¬ 37 ∣ p := fun h => he ((hp.eq_one_or_self_of_dvd 37 h).resolve_left (by decide)).symm
    simpa [hp.ne_zero, one_div] using hn

/-- Von Staudt--Clausen allows at most one factor 37 in any denominator. -/
theorem scaled_bernoulli (i : ℕ) : (37 : ℚ) * bernoulli i ∈ integral37 := by
  rcases i.even_or_odd with h | h
  · obtain ⟨k, rfl⟩ := even_iff_two_dvd.mp h
    obtain ⟨z, hz⟩ := Bernoulli.vonStaudt_clausen k
    let primes := (range (2 * k + 2)).filter fun p => p.Prime ∧ (p - 1) ∣ 2 * k
    change (z : ℚ) = bernoulli (2 * k) + ∑ p ∈ primes, (1 : ℚ) / p at hz
    have hs : (37 : ℚ) * (∑ p ∈ primes, (1 : ℚ) / p) ∈ integral37 := by
      rw [Finset.mul_sum]
      exact integral37.sum_mem fun p hp => recip_prime_integral (Finset.mem_filter.mp hp).2.1
    have hi := integral37.sub_mem (integral37.mul_mem (natCast_mem integral37 37)
      (intCast_mem integral37 z)) hs
    convert hi using 1 <;> rw [hz] <;> ring
  · by_cases hi : i = 1
    · subst i
      apply Rat.padicValuation_le_one_iff.mpr
      rw [bernoulli_one]
      decide +kernel
    · rw [bernoulli_eq_zero_of_odd h (by rcases h with ⟨k, hk⟩; omega), mul_zero]
      exact integral37.zero_mem

/-- Divide the power-sum formula by 37² and isolate its last term. -/
theorem faulhaber_div37 (k : ℕ) (hk : 1 < k + 1) (ho : Odd (k + 1))
    (hd : (1 / (↑(k + 2 + 1) : ℚ)) ∈ integral37)
    (hs : ((∑ i ∈ range 37, (i : ℚ) ^ (k + 2)) / 1369) ∈ integral37) :
    bernoulli (k + 2) / 37 ∈ integral37 := by
  let term (i : ℕ) : ℚ := bernoulli i * ((k + 2 + 1).choose i) *
    37 ^ (k + 2 + 1 - i) / (↑(k + 2 + 1) : ℚ)
  have hz : term (k + 1) = 0 := by simp [term, bernoulli_eq_zero_of_odd ho hk]
  have hlast : term (k + 2) = bernoulli (k + 2) * 37 := by
    dsimp [term]
    rw [Nat.choose_succ_self_right]
    have he : k + 2 + 1 - (k + 2) = 1 := by omega
    rw [he, pow_one]
    have hne : (↑(k + 2 + 1) : ℚ) ≠ 0 := by positivity
    field_simp
  have hlow : ((∑ i ∈ range (k + 1), term i) / 1369) ∈ integral37 := by
    rw [Finset.sum_div]
    apply integral37.sum_mem
    intro i hi
    have hle := Finset.mem_range.mp hi
    have he : k + 2 + 1 - i = (k - i) + 3 := by omega
    have hterm : term i / 1369 = (37 * bernoulli i) * (↑((k + 2 + 1).choose i) : ℚ) *
        (37 : ℚ) ^ (k - i) * (1 / (↑(k + 2 + 1) : ℚ)) := by
      dsimp [term]
      rw [he, pow_add]
      ring
    rw [hterm]
    exact integral37.mul_mem (integral37.mul_mem
      (integral37.mul_mem (scaled_bernoulli i) (natCast_mem integral37 _))
      (integral37.pow_mem (natCast_mem integral37 37) _)) hd
  have hf : (∑ i ∈ range 37, (i : ℚ) ^ (k + 2)) =
      (∑ i ∈ range (k + 1), term i) + bernoulli (k + 2) * 37 := by
    rw [sum_range_pow, ← Nat.cast_add_one]
    change (∑ i ∈ range (k + 2 + 1), term i) = _
    rw [Finset.sum_range_succ, Finset.sum_range_succ, hz, add_zero, hlast]
  have hdiff := integral37.sub_mem hs hlow
  rw [hf] at hdiff
  convert hdiff using 1 <;> ring

theorem num_dvd_of_div_integral (x : ℚ) (h : x / 37 ∈ integral37) : (37 : ℤ) ∣ x.num := by
  let v := Rat.padicValuation 37
  have hv : v (x / 37) ≤ 1 := h
  have hp : v (37 : ℚ) < 1 := (Int.padicValuation_lt_one_iff (p := 37) (x := 37)).mpr (dvd_refl _)
  have hx : v x < 1 := calc
    v x = v (x / 37) * v 37 := by rw [← v.map_mul]; congr 1; ring
    _ ≤ 1 * v 37 := mul_le_mul_left hv _
    _ < 1 := by simpa using hp
  have heq : (x.num : ℚ) = x * x.den :=
    (div_eq_iff (Nat.cast_ne_zero.mpr x.den_ne_zero)).mp x.num_div_den
  apply (Int.padicValuation_lt_one_iff (p := 37)).mp
  change v (x.num : ℚ) < 1
  rw [heq, v.map_mul]
  have hden : v (x.den : ℚ) ≤ 1 := natCast_mem integral37 x.den
  exact (mul_le_mul_right hden (v x)).trans_lt (by simpa using hx)

theorem bernoulli_witness :
    (37 : ℤ) ∣ (bernoulli 7610864 / (7610864 : ℚ)).num := by
  obtain ⟨z, hz⟩ := witness_power_sum
  have hsum : (∑ i ∈ range 37, (i : ℚ) ^ 7610864) = 1369 * (z : ℚ) := by exact_mod_cast hz
  have hs : ((∑ i ∈ range 37, (i : ℚ) ^ 7610864) / 1369) ∈ integral37 := by
    rw [hsum]
    convert intCast_mem integral37 z using 1 <;> ring
  have hd : (1 / (7610865 : ℚ)) ∈ integral37 := by
    apply Rat.padicValuation_le_one_iff.mpr
    decide +kernel
  have hc := faulhaber_div37 7610862 (by decide) (by decide) hd hs
  apply num_dvd_of_div_integral
  have hu : (1 / (7610864 : ℚ)) ∈ integral37 := by
    apply Rat.padicValuation_le_one_iff.mpr
    decide +kernel
  convert integral37.mul_mem hc hu using 1 <;> ring

end KellnerWitness

namespace KellnerWitness

open Finset

/-- A binomially weighted row computed by successive exact divisions. -/
def pascalDot (a : Array ℤ) (n : ℕ) : ℕ → ℕ → ℕ → ℤ
  | 0, _, _ => 0
  | k + 1, j, c => (c : ℤ) * a[j]?.getD 0 +
      pascalDot a n k (j + 1) (c * (n - j) / (j + 1))

theorem pascalDot_eq (a : Array ℤ) (n len j : ℕ) :
    pascalDot a n len j (n.choose j) =
      ∑ i ∈ range len, (n.choose (j+i) : ℤ) * a[j+i]?.getD 0 := by
  induction len generalizing j with
  | zero => simp [pascalDot]
  | succ k ih =>
    have h : n.choose j * (n-j) / (j+1) = n.choose (j+1) := by
      rw [← Nat.choose_succ_right_eq, Nat.mul_div_cancel _ (by omega : 0 < j+1)]
    have he (i : ℕ) : j+1+i = j+(i+1) := by omega
    simp only [pascalDot, h, ih, Finset.sum_range_succ', Nat.add_zero, he]
    exact add_comm _ _

/-- The Bernoulli recurrence uniquely determines every entry of a certified prefix. -/
theorem table_identifies (a : Array ℤ) (D N : ℕ) (h0 : a[0]?.getD 0 = (D : ℤ))
    (hrec : ∀ k < N, pascalDot a (k+2) (k+2) 0 1 = 0) (n : ℕ) (hn : n ≤ N) :
    ((a[n]?.getD 0 : ℤ) : ℚ) = D * bernoulli n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => simp [h0]
    | succ k =>
      have hr := hrec k (by omega)
      have hd := pascalDot_eq a (k+2) (k+2) 0
      simp only [Nat.choose_zero_right, Nat.zero_add] at hd
      rw [hd] at hr
      have hz : ∑ i ∈ range (k+2), ((k+2).choose i : ℚ) * (a[i]?.getD 0 : ℤ) = 0 := by
        exact_mod_cast hr
      have hb := sum_bernoulli (k+2)
      rw [if_neg (by omega)] at hb
      have hlow : (∑ i ∈ range (k+1), ((k+2).choose i : ℚ) * (a[i]?.getD 0 : ℤ)) =
          D * ∑ i ∈ range (k+1), ((k+2).choose i : ℚ) * bernoulli i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [ih i (Finset.mem_range.mp hi) (by have := Finset.mem_range.mp hi; omega)]
        ring
      rw [Finset.sum_range_succ, hlow, Nat.choose_succ_self_right] at hz
      rw [Finset.sum_range_succ, Nat.choose_succ_self_right] at hb
      have hne : ((k+2 : ℕ) : ℚ) ≠ 0 := by positivity
      apply mul_left_cancel₀ hne
      linear_combination hz - (D : ℚ) * hb

/-- Scaling by a common denominator coprime to p preserves numerator divisibility. -/
theorem scaled_dvd_iff {p D : ℕ} (hp : p.Prime) (hD : D ≠ 0) (hcop : ¬ p ∣ D)
    (x : ℚ) (z : ℤ) (hz : (z : ℚ) = D * x) : (p : ℤ) ∣ x.num ↔ (p : ℤ) ∣ z := by
  have hx : x = mkRat z D := by
    rw [Rat.mkRat_eq_div, eq_div_iff (Nat.cast_ne_zero.mpr hD), hz, mul_comm]
  rw [hx, Rat.num_mkRat, if_neg hD]
  let g := D.gcd z.natAbs
  have hg : (g : ℤ) ∣ z := Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_right _ _)
  have he : z / (g : ℤ) * g = z := Int.ediv_mul_cancel hg
  have hgp : ¬ (p : ℤ) ∣ (g : ℤ) := fun h => hcop ((Int.natCast_dvd_natCast.mp h).trans
    (Nat.gcd_dvd_left _ _))
  constructor
  · intro h
    exact he ▸ dvd_mul_of_dvd_left h (g : ℤ)
  · intro h
    rw [← he] at h
    exact ((Nat.prime_iff_prime_int.mp hp).dvd_mul.mp h).resolve_right hgp

end KellnerWitness

namespace KellnerWitness

/-- Exact common denominator for the certified Bernoulli prefix. -/
def commonDen : ℕ := 1046322248591969947499039362662952313119442645521837107384098209556854703828264398196758421712367190993062011826876505861905813621385722628389241720214572813750754455998751365120185294279180075991830

/-- One Pascal dot product over a list, reading each entry once. -/
def bdt (n : ℕ) : List ℤ → ℕ → ℕ → ℤ
  | [], _, _ => 0
  | x :: l, j, c => (c : ℤ) * x + bdt n l (j + 1) (c * (n - j) / (j + 1))

/-- The same sum with the number operations written out, which the kernel evaluates faster. -/
def bdt2 (n : ℕ) : List ℤ → ℕ → ℕ → ℤ
  | [], _, _ => 0
  | x :: l, j, c => Int.add (Int.mul (Int.ofNat c) x)
      (bdt2 n l (Nat.add j 1) (Nat.div (Nat.mul c (Nat.sub n j)) (Nat.add j 1)))

theorem bdt2_eq (n : ℕ) : ∀ (l : List ℤ) (j c : ℕ), bdt2 n l j c = bdt n l j c := by
  intro l
  induction l with
  | nil => intro j c; rfl
  | cons x l ih => intro j c; (simp only [bdt, bdt2, ih]) <;> rfl

/-- One pass of the tangent-number triangle of Brent and Zimmermann. -/
def tps : ℕ → ℕ → List ℕ → List ℕ
  | _, _, [] => []
  | i, p, x :: l => Nat.add (Nat.mul i p) (Nat.mul (Nat.add i 2) x) ::
      tps (Nat.add i 1) (Nat.add (Nat.mul i p) (Nat.mul (Nat.add i 2) x)) l

/-- The tangent numbers, one finished per pass. -/
def ttl : ℕ → List ℕ → List ℕ
  | 0, _ => []
  | _, [] => []
  | f + 1, p :: l => p :: ttl f (tps 0 p l)

/-- The factorials `x, x k, x k (k + 1), …`, the start of the triangle. -/
def tfl : ℕ → ℕ → ℕ → List ℕ
  | 0, _, _ => []
  | f + 1, k, x => x :: tfl f (Nat.add k 1) (Nat.mul x k)

/-- `2n T_n / (4^n (4^n - 1))`, scaled by the common denominator. -/
def bq (n t : ℕ) : ℕ :=
  Nat.div (Nat.mul (Nat.mul commonDen (Nat.mul 2 n)) t) (Nat.mul (Nat.pow 4 n) (Nat.sub (Nat.pow 4 n) 1))

/-- `B_2n = (-1)^(n+1) 2n T_n / (4^n (4^n - 1))`, scaled, with the zero odd entries after it. -/
def tbz : ℕ → List ℕ → List ℤ
  | _, [] => []
  | n, t :: l => (bif Nat.beq (Nat.mod n 2) 1 then Int.ofNat (bq n t) else Int.negOfNat (bq n t)) ::
      0 :: tbz (Nat.add n 1) l

/-- The table as a list, index first. -/
def bl : List ℤ := ((commonDen : ℤ) :: Int.negOfNat (commonDen / 2) :: tbz 1 (ttl 241 (tfl 241 1 1))).take 483

/-- Entries equal the common denominator times B_j. In this shorter version of the proof by
@bdolan02 they are computed from the tangent numbers instead of being written out; the checks
below are unchanged, except that the rows are checked in two passes over the list. -/
def bernTable : Array ℤ := bl.toArray

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem table_base : bernTable[0]?.getD 0 = (commonDen : ℤ) := by decide +kernel

abbrev bernRow (k : ℕ) : Prop := pascalDot bernTable (k+2) (k+2) 0 1 = 0

theorem pascalDot_list (l : List ℤ) (n : ℕ) : ∀ len j c,
    pascalDot l.toArray n len j c = bdt n ((l.drop j).take len) j c := by
  intro len
  induction len with
  | zero => intro j c; simp [pascalDot, bdt]
  | succ len ih =>
    intro j c
    rw [pascalDot, ih, ← List.tail_drop, List.getElem?_toArray, ← List.head?_drop]
    generalize l.drop j = m
    cases m <;> simp [bdt]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rows_a : ∀ k < 341, bdt2 (k + 2) (bl.take (k + 2)) 0 1 = 0 := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem rows_b : ∀ i < 141, bdt2 (341 + i + 2) (bl.take (341 + i + 2)) 0 1 = 0 := by
  decide +kernel

theorem table_rows : ∀ k < 482, bernRow k := fun k hk => by
  show pascalDot bl.toArray (k + 2) (k + 2) 0 1 = 0
  rw [pascalDot_list, List.drop_zero, ← bdt2_eq]
  by_cases h : k < 341
  · exact rows_a k h
  · have := rows_b (k - 341) (by omega)
    rwa [show 341 + (k - 341) = k by omega] at this

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem table_hits (j : ℕ) (hj : j ≤ 482) (he : Even j) (hp : 0 < j) :
    (15823 : ℤ) ∣ (bernoulli j).num ↔ j = 482 := by
  have hid := table_identifies bernTable commonDen 482 table_base table_rows j hj
  have hj' : j < 483 := by omega
  have h : ∀ i : Fin 483, 0 < i.val → i.val % 2 = 0 →
      ((15823 : ℤ) ∣ bernTable[i.val]?.getD 0 ↔ i.val = 482) := by decide +kernel
  exact (scaled_dvd_iff (p := 15823) (by norm_num) (by decide +kernel)
    (by decide +kernel) _ _ hid).trans (h ⟨j, hj'⟩ hp (Nat.even_iff.mp he))

end KellnerWitness

namespace KellnerWitness

/-- A prime dividing both the numerator and the new divisor divides the quotient of numerators. -/
theorem quotient_num_dvd (x : ℚ) {d q : ℕ} (hd : d ≠ 0)
    (hdq : q ∣ d) (hx : (q : ℤ) ∣ x.num) : (q : ℤ) ∣ x.num / (x / d).num := by
  have he : x / d = mkRat x.num (x.den * d) := by
    rw [Rat.mkRat_eq_div, Nat.cast_mul, ← div_div, x.num_div_den]
  have hden := Nat.mul_ne_zero x.den_ne_zero hd
  rw [he, Rat.num_mkRat, if_neg hden]
  let g := (x.den * d).gcd x.num.natAbs
  have hg : (g : ℤ) ∣ x.num := Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_right _ _)
  have hq : q ∣ g := Nat.dvd_gcd (hdq.trans (dvd_mul_left _ _)) (Int.ofNat_dvd_left.mp hx)
  let y := x.num / (g : ℤ)
  have hprod : y * (g : ℤ) = x.num := Int.ediv_mul_cancel hg
  change (q : ℤ) ∣ x.num / y
  by_cases hy : y = 0
  · simp [hy]
  · rw [show x.num / y = (g : ℤ) from by
      calc x.num / y = (y * (g : ℤ)) / y := congrArg (fun a : ℤ => a / y) hprod.symm
           _ = _ := Int.mul_ediv_cancel_left _ hy]
    exact Int.natCast_dvd_natCast.mpr hq

open OMA.S_oeis_a092291

theorem failure_of_hits
    (hits : ∀ j : ℕ, j ≤ 482 → Even j → 0 < j →
       ((15823 : ℤ) ∣ (bernoulli j).num ↔ j = 482)) :
    ¬ (type_of% @OMA.S_oeis_a092291.main) := by
  classical
  have hB := (hits 482 le_rfl (by decide) (by decide)).mpr rfl
  have hp : irregularPrime 15823 := ⟨by norm_num, 241, by decide, by decide, hB⟩
  let n := Nat.count irregularPrime 15823 + 1
  have hn : 1 ≤ n := Nat.le_add_left _ _
  have hprime : irrPrime n = 15823 := by
    simpa [irrPrime, n] using Nat.nth_count hp
  have hmin : A035112 n = 482 := by
    unfold A035112
    rw [hprime]
    apply IsLeast.csInf_eq
    refine ⟨⟨by decide, by decide, by decide, hB⟩, ?_⟩
    intro j hj
    by_contra! h
    have := (hits j (by omega) hj.1 hj.2.1).mp hj.2.2.2
    omega
  intro hall
  have hpred := hall n hn
  rw [hprime, hmin] at hpred
  change a n = 3805432 at hpred
  let s := {m : ℕ | 1 ≤ m ∧
    (bernoulli (2*m) / ((2*m : ℕ) : ℚ)).num /
       (bernoulli (2*m) / ((2*m : ℕ) : ℚ) / ((2*m-1 : ℕ) : ℚ)).num = (irrPrime n : ℤ)}
  change sInf s = 3805432 at hpred
  have hne : s.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty.mp h, Nat.sInf_empty] at hpred
    exact (by decide : (0 : ℕ) ≠ 3805432) hpred
  have hm : 3805432 ∈ s := hpred ▸ Nat.sInf_mem hne
  have hquot := hm.2
  rw [hprime] at hquot
  have hdiv := quotient_num_dvd (bernoulli 7610864 / 7610864) (d := 7610863) (q := 37)
    (by decide) (by decide) bernoulli_witness
  change (bernoulli 7610864 / 7610864).num /
      (bernoulli 7610864 / 7610864 / 7610863).num = (15823 : ℤ) at hquot
  simp only [Nat.cast_ofNat] at hdiv
  rw [hquot] at hdiv
  exact (by decide : ¬ (37 : ℤ) ∣ 15823) hdiv

end KellnerWitness

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a092291.main) :=
  KellnerWitness.failure_of_hits KellnerWitness.table_hits
