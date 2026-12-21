import OMAStatements.S_oeis_a263190
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NthRewrite
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.Tactic.GCongr
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Polynomial.Eval.Coeff

/-!
# A263190: inversion of the factorial convolution

Normalize the coefficients by $(n!)^2$ and multiply the resulting series by
the formal exponential. If the new coefficients approach one, convolution
with the absolutely summable coefficients of $\exp(-x)$ recovers the
original limit $1/e$. Existence, parity, and the forward estimate with
nonnegativity are separate hypotheses.
-/

namespace OMA.R_oeis_a263190_R1

open OMA.S_oeis_a263190 PowerSeries Filter Topology

/-- The defining factorial diagonal has an integral solution. -/
def H1 : Prop := ∃ A : PowerSeries ℤ, IsGF A

/-- The positive odd-coefficient indices are twice a fibbinary number plus one. -/
def H2 : Prop := ∀ A : PowerSeries ℤ, IsGF A →
  ∀ k : ℕ, 0 < k → (Odd (coeff k A) ↔ ∃ m : ℕ, Fibbinary m ∧ k = 2 * m + 1)

/-- Nonnegativity and the forward estimate for the factorial convolution. -/
def H3 : Prop := ∀ A : PowerSeries ℤ, IsGF A →
  let B := PowerSeries.mk fun n : ℕ => ((coeff n A : ℤ) : ℝ) / (n.factorial : ℝ)^2
  (∀ n : ℕ, 0 ≤ coeff n A) ∧
    Tendsto (fun n => coeff n (B * PowerSeries.exp ℝ)) atTop (𝓝 1)

theorem inverse_factorial_convolution (B : PowerSeries ℝ) (n : ℕ) :
    coeff n B = ∑ j ∈ Finset.range (n+1),
      coeff j (evalNegHom (exp ℝ)) * coeff (n-j) (B * exp ℝ) := by
  have h : evalNegHom (exp ℝ) * (B * exp ℝ) = B := by
    calc
      _ = B * (exp ℝ * evalNegHom (exp ℝ)) := by ring
      _ = _ := by rw [exp_mul_exp_neg_eq_one, mul_one]
  rw [← congrArg (coeff n) h, coeff_mul]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk _ _

/-- An absolutely summable kernel preserves limits under one-sided convolution. -/
theorem convolution_limit (f w : ℕ → ℝ) (L C : ℝ)
    (hf : Tendsto f atTop (𝓝 L)) (hb : ∀ n, ‖f n‖ ≤ C)
    (hw : Summable fun j => ‖w j‖) :
    Tendsto (fun n => ∑ j ∈ Finset.range (n+1), w j * f (n-j)) atTop
      (𝓝 ((∑' j, w j) * L)) := by
  let term (n j : ℕ) := if j ≤ n then w j * f (n-j) else 0
  have hdom (n j : ℕ) : ‖term n j‖ ≤ ‖w j‖ * C := by
    have hc : 0 ≤ C := (norm_nonneg (f 0)).trans (hb 0)
    dsimp [term]
    split_ifs
    · rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hb _) (abs_nonneg _)
    · rw [abs_zero]
      exact mul_nonneg (abs_nonneg _) hc
  have hlim (j : ℕ) : Tendsto (fun n => term n j) atTop (𝓝 (w j * L)) := by
    apply Tendsto.congr' _ (tendsto_const_nhds.mul (hf.comp (tendsto_sub_atTop_nat j)))
    filter_upwards [eventually_ge_atTop j] with n hn
    simp [term, hn]
  have t := tendsto_tsum_of_dominated_convergence (hw.mul_right C) hlim
    (Eventually.of_forall hdom)
  rw [tsum_mul_right] at t
  apply t.congr
  intro n
  rw [tsum_eq_sum (s := Finset.range (n+1))]
  · apply Finset.sum_congr rfl
    intro j hj
    simp only [Finset.mem_range] at hj
    simp [term, show j ≤ n by omega]
  · intro j hj
    simp only [Finset.mem_range] at hj
    simp [term, show ¬ j ≤ n by omega]

/-- If the coefficients after multiplication by the formal exponential
converge to one, the original coefficients converge to the reciprocal of `e`. -/
theorem inverse_factorial_limit (B : PowerSeries ℝ)
    (h : Tendsto (fun n => coeff n (B * exp ℝ)) atTop (𝓝 1)) :
    Tendsto (fun n => coeff n B) atTop (𝓝 (1 / Real.exp 1)) := by
  let F := fun n => coeff n (B * exp ℝ)
  have bounded := Metric.isBounded_range_of_tendsto F h
  obtain ⟨C, hC⟩ := (isBounded_iff_forall_norm_le.mp bounded)
  let w := fun j => coeff j (evalNegHom (exp ℝ))
  have weight (j : ℕ) : w j = (-1 : ℝ)^j / j.factorial := by
    simp [w, evalNegHom, coeff_rescale, coeff_exp, div_eq_mul_inv]
  have hs : Summable fun j => ‖w j‖ := by
    simpa [weight, norm_div, norm_pow] using
      (NormedSpace.expSeries_div_hasSum_exp (1 : ℝ)).summable
  have hsum : ∑' j, w j = Real.exp (-1) := by
    simp_rw [weight]
    rw [Real.exp_eq_exp_ℝ]
    exact (NormedSpace.expSeries_div_hasSum_exp (-1 : ℝ)).tsum_eq
  have t := convolution_limit F w 1 C h (fun n => hC _ ⟨n, rfl⟩) hs
  rw [hsum, mul_one, Real.exp_neg, one_div] at *
  apply t.congr
  intro n
  exact (inverse_factorial_convolution B n).symm


theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a263190.main := by
  intro h1 h2 h3
  refine ⟨h1, fun A hA => ?_⟩
  obtain ⟨hnonneg, hlim⟩ := h3 A hA
  exact ⟨by simpa only [coeff_mk] using inverse_factorial_limit _ hlim, hnonneg, h2 A hA⟩

end OMA.R_oeis_a263190_R1

namespace ChildH1
namespace A263190Exist

open Polynomial

noncomputable def step (m : ℕ) (P : ℤ[X]) : ℤ[X] :=
  P + C ((((m + 2).factorial : ℤ) ^ 2 - (P ^ ((m + 2) ^ 2)).coeff (m + 1)) /
    (((m + 2 : ℕ) : ℤ) ^ 2)) * X ^ (m + 1)

noncomputable def seq : ℕ → ℤ[X]
  | 0 => 1
  | m + 1 => step m (seq m)

noncomputable def A : PowerSeries ℤ := PowerSeries.mk fun k => (seq k).coeff k

lemma coeff_seq_gt : ∀ m i, m < i → (seq m).coeff i = 0 := by
  intro m
  induction m with
  | zero =>
    intro i hi
    simp [seq, coeff_one, show i ≠ 0 by omega]
  | succ m ih =>
    intro i hi
    simp only [seq, step, coeff_add, coeff_C_mul_X_pow, ih i (by omega),
      show i ≠ m + 1 by omega, if_false, add_zero]

lemma coeff_seq_stable (i : ℕ) : ∀ k, (seq (i + k)).coeff i = (seq i).coeff i := by
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← ih, show i + (k + 1) = (i + k) + 1 by omega]
    simp only [seq, step, coeff_add, coeff_C_mul_X_pow, show i ≠ i + k + 1 by omega,
      if_false, add_zero]

lemma trunc_A (m : ℕ) : PowerSeries.trunc (m + 1) A = seq m := by
  ext i
  rw [PowerSeries.coeff_trunc]
  split_ifs with h
  · simp only [A, PowerSeries.coeff_mk]
    obtain ⟨k, rfl⟩ : ∃ k, m = i + k := ⟨m - i, by omega⟩
    exact (coeff_seq_stable i k).symm
  · exact (coeff_seq_gt m i (by omega)).symm

lemma coeff_A_pow (j N : ℕ) : PowerSeries.coeff j (A ^ N) = ((seq j) ^ N).coeff j := by
  have h := PowerSeries.trunc_trunc_pow A (j + 1) N
  rw [trunc_A] at h
  have h2 := congrArg (fun p : ℤ[X] => p.coeff j) h
  simp only [PowerSeries.coeff_trunc, show j < j + 1 by omega, if_true] at h2
  rw [← h2, ← Polynomial.coeff_coe]
  simp

lemma eval_seq (m : ℕ) : (seq m).eval 0 = 1 := by
  induction m with
  | zero => simp [seq]
  | succ m ih => simp [seq, step, ih]

lemma coeff_pow_add (P : ℤ[X]) (hP : P.eval 0 = 1) (c : ℤ) (j N : ℕ) (hj : 1 ≤ j) :
    ((P + C c * X ^ j) ^ N).coeff j = (P ^ N).coeff j + N * c := by
  have hQ : (P + C c * X ^ j).eval 0 = 1 := by
    simp [hP, show j ≠ 0 by omega]
  have hg := geom_sum₂_mul (P + C c * X ^ j) P N
  have hsub : (P + C c * X ^ j) - P = C c * X ^ j := by ring
  rw [hsub] at hg
  have h1 : (P + C c * X ^ j) ^ N = P ^ N +
      C c * (X ^ j * ∑ i ∈ Finset.range N, (P + C c * X ^ j) ^ i * P ^ (N - 1 - i)) := by
    rw [sub_eq_iff_eq_add'.mp hg.symm]; ring
  rw [h1, coeff_add, coeff_C_mul, coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self,
    coeff_zero_eq_eval_zero, eval_finsetSum]
  simp [eval_mul, eval_pow, hP, zero_pow (show j ≠ 0 by omega)]
  ring

lemma dvd_coeff (P : ℤ[X]) (m : ℕ) :
    (((m + 2 : ℕ) : ℤ) ^ 2) ∣ (P ^ ((m + 2) ^ 2)).coeff (m + 1) := by
  have hd := coeff_derivative (P ^ ((m + 2) ^ 2)) m
  rw [derivative_pow, mul_assoc, coeff_C_mul] at hd
  have hdv : (((m + 2 : ℕ) : ℤ) ^ 2) ∣ (P ^ ((m + 2) ^ 2)).coeff (m + 1) * ((m : ℤ) + 1) := by
    rw [← hd]; push_cast; exact Dvd.intro _ rfl
  refine IsCoprime.dvd_of_dvd_mul_right ?_ hdv
  apply IsCoprime.pow_left
  refine ⟨1, -1, ?_⟩
  push_cast; ring

lemma dvd_fact (m : ℕ) : (((m + 2 : ℕ) : ℤ) ^ 2) ∣ (((m + 2).factorial : ℕ) : ℤ) ^ 2 := by
  apply pow_dvd_pow_of_dvd
  exact_mod_cast Nat.dvd_factorial (by omega) le_rfl

end A263190Exist

open A263190Exist in
theorem solution : OMA.R_oeis_a263190_R1.H1 := by
  refine ⟨A, ?_⟩
  intro n hn
  obtain ⟨m, rfl⟩ | rfl : (∃ m, n = m + 2) ∨ n = 1 := by
    rcases n with _ | _ | m
    · omega
    · right; rfl
    · left; exact ⟨m, rfl⟩
  · rw [show m + 2 - 1 = m + 1 by omega, coeff_A_pow]
    show ((step m (seq m)) ^ ((m + 2) ^ 2)).coeff (m + 1) = _
    unfold step
    rw [coeff_pow_add _ (eval_seq m) _ _ _ (by omega)]
    have h := dvd_sub (dvd_fact m) (dvd_coeff (seq m) m)
    push_cast at h ⊢
    rw [Int.mul_ediv_cancel' h]
    ring
  · simp [seq, A]
end ChildH1

namespace ChildH2
open PowerSeries OMA.S_oeis_a263190

namespace FactorialParity

private abbrev K := ZMod 2

private theorem field_square (x : K) : x ^ 2 = x := by
  fin_cases x
  · change (0 : K) ^ 2 = 0
    decide
  · change (1 : K) ^ 2 = 1
    decide

private theorem expand_two_power (G : PowerSeries K) (s : ℕ) :
    G ^ (2 ^ s) = expand (2 ^ s) (by positivity) G := by
  have hf : iterateFrobenius K 2 s = RingHom.id K := by
    ext x
    rw [iterateFrobenius_def]
    induction s with
    | zero => simp
    | succ s ih => rw [_root_.pow_succ 2 s, pow_mul, ih, field_square]
  have h := MvPowerSeries.map_iterateFrobenius_expand
    (R := K) (σ := Unit) 2 (by decide : (2 : ℕ) ≠ 0) G s
  simpa [hf, PowerSeries.expand] using h.symm

private theorem coefficient_two_power (G : PowerSeries K) (s i : ℕ) :
    coeff i (G ^ (2 ^ s)) = if 2 ^ s ∣ i then coeff (i / 2 ^ s) G else 0 := by
  rw [expand_two_power, coeff_expand]

private theorem fibbinary_bit (b : Bool) (m : ℕ) :
    Fibbinary (Nat.bit b m) ↔ (¬ (b = true ∧ m.testBit 0 = true)) ∧ Fibbinary m := by
  constructor
  · intro h
    exact ⟨by simpa [Nat.testBit_bit_zero, Nat.testBit_bit_succ] using h 0, fun i => by
      simpa [Nat.testBit_bit_succ] using h (i + 1)⟩
  · rintro ⟨h0, hm⟩ i
    cases i with
    | zero => simpa [Nat.testBit_bit_zero, Nat.testBit_bit_succ] using h0
    | succ i => simpa [Nat.testBit_bit_succ] using hm i

private theorem fibbinary_even (m : ℕ) : Fibbinary (2 * m) ↔ Fibbinary m := by
  simpa [Nat.bit_false] using fibbinary_bit false m

private theorem fibbinary_one (m : ℕ) : Fibbinary (4 * m + 1) ↔ Fibbinary m := by
  have h : 4 * m + 1 = Nat.bit true (Nat.bit false m) := by simp; omega
  rw [h, fibbinary_bit, fibbinary_bit, Nat.testBit_bit_zero]
  simp

private theorem fibbinary_three (m : ℕ) : ¬ Fibbinary (4 * m + 3) := by
  have h : 4 * m + 3 = Nat.bit true (Nat.bit true m) := by simp; omega
  rw [h, fibbinary_bit, Nat.testBit_bit_zero]
  simp

private noncomputable def B : PowerSeries K := by
  classical
  exact PowerSeries.mk fun m => if Fibbinary m then 1 else 0

open Classical in
private theorem coeff_B (m : ℕ) : coeff m B = if Fibbinary m then 1 else 0 := by
  classical
  simp [B]

private theorem B_constant : constantCoeff B = 1 := by
  classical
  rw [← coeff_zero_eq_constantCoeff, coeff_B, if_pos]
  simp [Fibbinary]

private theorem coeff_sq (G : PowerSeries K) (i : ℕ) :
    coeff i (G ^ 2) = if 2 ∣ i then coeff (i / 2) G else 0 := by
  simpa using coefficient_two_power G 1 i

private theorem coeff_four (G : PowerSeries K) (i : ℕ) :
    coeff i (G ^ 4) = if 4 ∣ i then coeff (i / 4) G else 0 := by
  simpa using coefficient_two_power G 2 i

private theorem quad_identity : B = B ^ 2 + X * B ^ 4 := by
  classical
  ext i
  rw [map_add, coeff_sq]
  by_cases h0 : i = 0
  · subst i
    simp [coeff_zero_eq_constantCoeff, B_constant]
  · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    rw [coeff_succ_X_mul, coeff_four]
    by_cases heven : 2 ∣ j + 1
    · have h4 : ¬ 4 ∣ j := by omega
      rw [if_pos heven, if_neg h4, add_zero]
      have h : j + 1 = 2 * ((j + 1) / 2) := by omega
      rw [coeff_B, coeff_B, ← fibbinary_even ((j + 1) / 2), ← h]
    · rw [if_neg heven, zero_add]
      by_cases h4 : 4 ∣ j
      · rw [if_pos h4]
        have h : j + 1 = 4 * (j / 4) + 1 := by omega
        rw [coeff_B, coeff_B, ← fibbinary_one (j / 4), ← h]
      · rw [if_neg h4, coeff_B, if_neg]
        have h : j + 1 = 4 * (j / 4) + 3 := by omega
        rw [h]
        exact fibbinary_three _

private noncomputable def F : PowerSeries K := 1 + X * B ^ 2

theorem inverse_identity : F * B = 1 := by
  have hB : B ≠ 0 := by
    intro h
    simpa [h] using B_constant
  apply mul_right_cancel₀ hB
  calc
    (F * B) * B = B ^ 2 + X * B ^ 4 := by unfold F; ring
    _ = 1 * B := by rw [← quad_identity, one_mul]

private theorem F_constant : constantCoeff F = 1 := by
  simp [F]

private theorem coeff_F_even {d : ℕ} (hd : 0 < d) (he : 2 ∣ d) : coeff d F = 0 := by
  obtain ⟨j, rfl⟩ : ∃ j, d = j + 1 := ⟨d - 1, by omega⟩
  have hj : ¬ 2 ∣ j := by omega
  simp [F, coeff_succ_X_mul, coeff_sq, hj]

private theorem coeff_F_odd (m : ℕ) : coeff (2 * m + 1) F = coeff m B := by
  simp [F, coeff_succ_X_mul, coeff_sq]

private theorem F_derivative : PowerSeries.derivative K F = B ^ 2 := by
  have htwo : ((2 : ℕ) : K) = 0 := by decide
  have ht : ((2 : ℕ) : PowerSeries K) = 0 := by
    simpa only [map_natCast, map_zero] using
      congrArg (fun z : K => (C z : PowerSeries K)) htwo
  rw [F, map_add, derivative_one, zero_add, Derivation.leibniz, derivative_X,
    derivative_pow, ht]
  simp

/-- The even diagonal cannot meet a nonconstant Frobenius term at full degree. -/
private theorem F_even_diagonal {d t : ℕ} (hd : 0 < d) (he : 2 ∣ d) (ht : 2 ∣ t) :
    coeff d (F ^ (1 + d * t)) = 0 := by
  obtain ⟨s, u, hu, hdu⟩ := Nat.exists_eq_two_pow_mul_odd hd.ne'
  obtain ⟨v, rfl⟩ := ht
  have hn : ¬ 2 ^ (s + 1) ∣ d := by
    rw [hdu, _root_.pow_succ, mul_dvd_mul_iff_left (by positivity : (2 : ℕ) ^ s ≠ 0)]
    exact fun h => (Nat.not_even_iff_odd.mpr hu) (even_iff_two_dvd.mpr h)
  have hh : d * (2 * v) = (u * v) * 2 ^ (s + 1) := by
    rw [hdu, _root_.pow_succ]
    ring
  rw [pow_add, _root_.pow_one, hh, pow_mul, coeff_mul]
  refine Finset.sum_eq_zero fun ⟨a, b⟩ hab => ?_
  have hs : a + b = d := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
  rw [coefficient_two_power]
  by_cases h : 2 ^ (s + 1) ∣ b
  · have ha : 0 < a := by
      by_contra! ha
      have : b = d := by omega
      exact hn (this ▸ h)
    have hb : 2 ∣ b := dvd_trans (by rw [pow_succ']; exact dvd_mul_right _ _) h
    rw [coeff_F_even ha (by omega), zero_mul]
  · rw [if_neg h, mul_zero]

private theorem normalized_diagonal (A : PowerSeries ℤ) (hA : IsGF A) (d : ℕ) :
    coeff d (A ^ ((d + 2) ^ 2 - 1) * PowerSeries.derivative ℤ A) =
      ((d + 1 : ℕ) : ℤ) * ((d + 1).factorial : ℤ) ^ 2 := by
  let n := d + 2
  let e := n ^ 2
  have hcast : (e : PowerSeries ℤ) = C (e : ℤ) := by simp
  have h := congrArg (fun P : PowerSeries ℤ => coeff d P) (derivative_pow A e)
  change coeff d (PowerSeries.derivative ℤ (A ^ e)) =
    coeff d ((e : PowerSeries ℤ) * A ^ (e - 1) * PowerSeries.derivative ℤ A) at h
  rw [coeff_derivative, hcast, mul_assoc, coeff_C_mul] at h
  have hdiag := hA n (by dsimp [n]; omega)
  change coeff (d + 1) (A ^ e) = ((d + 2).factorial : ℤ) ^ 2 at hdiag
  rw [hdiag, show d + 2 = (d + 1) + 1 by omega, Nat.factorial_succ] at h
  have he : (e : ℤ) ≠ 0 := by dsimp [e, n]; positivity
  have hh : (e : ℤ) *
      (coeff d (A ^ (e - 1) * PowerSeries.derivative ℤ A) -
        ((d + 1 : ℕ) : ℤ) * ((d + 1).factorial : ℤ) ^ 2) = 0 := by
    push_cast at h ⊢
    dsimp [e, n] at h ⊢
    linarith only [h]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left he)

private abbrev reduceInt : ℤ →+* K := Int.castRingHom K

private noncomputable def reduced (A : PowerSeries ℤ) : PowerSeries K := PowerSeries.map reduceInt A

private theorem reduced_derivative (A : PowerSeries ℤ) :
    reduced (PowerSeries.derivative ℤ A) = PowerSeries.derivative K (reduced A) := by
  ext i
  simp [reduced, coeff_map, coeff_derivative]

private theorem reduced_constant (A : PowerSeries ℤ) (hA : IsGF A) :
    constantCoeff (reduced A) = 1 := by
  have h := hA 1 (by decide)
  have ha : coeff 0 A = 1 := by simpa using h
  rw [← coeff_zero_eq_constantCoeff, reduced, coeff_map, ha, map_one]

private theorem factorial_even_cast {n : ℕ} (hn : 2 ≤ n) : (n.factorial : K) = 0 :=
  (ZMod.natCast_eq_zero_iff _ _).mpr (Nat.dvd_factorial (by decide) hn)

private theorem reduced_even_diagonal (A : PowerSeries ℤ) (hA : IsGF A)
    {k : ℕ} (hk : 0 < k) :
    coeff k (reduced A ^ ((k + 1) ^ 2)) = 0 := by
  have h := hA (k + 1) (by omega)
  change coeff k (A ^ ((k + 1) ^ 2)) = ((k + 1).factorial : ℤ) ^ 2 at h
  rw [reduced, ← map_pow, coeff_map, h, map_pow, map_natCast,
    factorial_even_cast (by omega), zero_pow (by decide : (2 : ℕ) ≠ 0)]

private theorem reduced_normalized (A : PowerSeries ℤ) (hA : IsGF A) (d : ℕ) :
    coeff d (reduced A ^ ((d + 2) ^ 2 - 1) * PowerSeries.derivative K (reduced A)) =
      if d = 0 then 1 else 0 := by
  rw [← reduced_derivative]
  change coeff d (PowerSeries.map reduceInt A ^ ((d + 2) ^ 2 - 1) *
      PowerSeries.map reduceInt (PowerSeries.derivative ℤ A)) = _
  rw [← map_pow, ← map_mul, coeff_map, normalized_diagonal A hA d]
  simp only [map_mul, map_pow, map_natCast]
  split_ifs with h
  · subst d
    decide
  · rw [factorial_even_cast (n := d + 1) (by omega),
      zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero]

private theorem F_power_candidate {k : ℕ} (hk : 0 < k) (he : 2 ∣ k) :
    coeff k (F ^ ((k + 1) ^ 2)) = 0 := by
  rw [show (k + 1) ^ 2 = 1 + k * (k + 2) by ring]
  exact F_even_diagonal hk he (by omega)

private theorem F_normalized_candidate (d : ℕ) (he : 2 ∣ d) :
    coeff d (F ^ ((d + 2) ^ 2 - 1) * PowerSeries.derivative K F) =
      if d = 0 then 1 else 0 := by
  have hexp : (d + 2) ^ 2 - 1 = (1 + d * (d + 4)) + 2 := by
    have h : (d + 2) ^ 2 = d * (d + 4) + 4 := by ring
    omega
  rw [F_derivative, hexp, pow_add, mul_assoc, ← mul_pow, inverse_identity, one_pow, mul_one]
  split_ifs with h
  · subst d
    simp [coeff_zero_eq_constantCoeff, F_constant]
  · exact F_even_diagonal (by omega) he (by omega)

private theorem coeff_power_prefix (G H : PowerSeries K) (i e : ℕ)
    (h : ∀ j ≤ i, coeff j G = coeff j H) :
    coeff i (G ^ e) = coeff i (H ^ e) := by
  have ht : trunc (i + 1) G = trunc (i + 1) H := by
    ext j
    by_cases hj : j < i + 1
    · simp [coeff_trunc, hj, h j (by omega)]
    · simp [coeff_trunc, hj]
  have hp : trunc (i + 1) (G ^ e) = trunc (i + 1) (H ^ e) := by
    rw [← trunc_trunc_pow G, ← trunc_trunc_pow H, ht]
  simpa [coeff_trunc] using congrArg (fun P : Polynomial K => P.coeff i) hp

private theorem lowest_coefficient (G H : PowerSeries K) (n : ℕ)
    (h : ∀ j < n, coeff j G = 0) :
    coeff n (G * H) = coeff n G * coeff 0 H := by
  rw [coeff_mul, Finset.sum_eq_single (n, 0)]
  · intro ⟨i, j⟩ hm hne
    have hij : i + j = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hm
    have hi : i < n := by
      by_contra! hn
      have heq : (i, j) = (n, 0) := Prod.ext (by omega) (by omega)
      exact hne heq
    rw [h i hi, zero_mul]
  · intro hn
    exact False.elim (hn (Finset.HasAntidiagonal.mem_antidiagonal.mpr (by simp)))

private theorem power_difference (G H : PowerSeries K) (d e : ℕ)
    (hg : constantCoeff G = 1) (hh : constantCoeff H = 1)
    (h : ∀ i < d, coeff i G = coeff i H) :
    coeff d (G ^ e - H ^ e) = (e : K) * coeff d (G - H) := by
  have hlow : ∀ i < d, coeff i (G - H) = 0 := by
    intro i hi
    rw [map_sub, h i hi, sub_self]
  induction e with
  | zero => simp
  | succ e ih =>
    have hp : ∀ i < d, coeff i (G ^ e - H ^ e) = 0 := by
      intro i hi
      rw [map_sub, coeff_power_prefix G H i e (fun j hj => h j (by omega)), sub_self]
    rw [show G ^ (e + 1) - H ^ (e + 1) =
      (G ^ e - H ^ e) * G + (G - H) * H ^ e by
        rw [_root_.pow_succ G, _root_.pow_succ H]
        ring,
      map_add, lowest_coefficient _ _ _ hp, lowest_coefficient _ _ _ hlow,
      ih, coeff_zero_eq_constantCoeff, hg, map_pow, hh, one_pow, mul_one, mul_one]
    push_cast
    ring

private theorem derivative_difference (G H : PowerSeries K) (d e : ℕ)
    (hh : constantCoeff H = 1) (h : ∀ i < d + 1, coeff i G = coeff i H) :
    coeff d (G ^ e * PowerSeries.derivative K G - H ^ e * PowerSeries.derivative K H) =
      coeff (d + 1) (G - H) * ((d + 1 : ℕ) : K) := by
  have hpow : ∀ i ≤ d, coeff i (G ^ e - H ^ e) = 0 := by
    intro i hi
    rw [map_sub, coeff_power_prefix G H i e (fun j hj => h j (by omega)), sub_self]
  have hder : ∀ i < d, coeff i (PowerSeries.derivative K G - PowerSeries.derivative K H) = 0 := by
    intro i hi
    rw [map_sub, coeff_derivative, coeff_derivative, h (i + 1) (by omega), sub_self]
  rw [show G ^ e * PowerSeries.derivative K G - H ^ e * PowerSeries.derivative K H =
    (G ^ e - H ^ e) * PowerSeries.derivative K G +
      (PowerSeries.derivative K G - PowerSeries.derivative K H) * H ^ e by ring,
    map_add, lowest_coefficient _ _ _ (fun i hi => hpow i hi.le), hpow d le_rfl,
    zero_mul, zero_add, lowest_coefficient _ _ _ hder, coeff_zero_eq_constantCoeff,
    map_pow, hh, one_pow, mul_one, map_sub, coeff_derivative, coeff_derivative, map_sub, sub_mul]
  push_cast
  rfl

private theorem reduced_eq_pattern (A : PowerSeries ℤ) (hA : IsGF A) (k : ℕ) :
    coeff k (reduced A) = coeff k F := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hz : k = 0
    · subst k
      simp [coeff_zero_eq_constantCoeff, reduced_constant A hA, F_constant]
    · by_cases he : 2 ∣ k
      · have h := power_difference (reduced A) F k ((k + 1) ^ 2)
          (reduced_constant A hA) F_constant ih
        have hx : (((k + 1) ^ 2 : ℕ) : K) = 1 := by
          apply ZMod.natCast_eq_one_iff_odd.mpr
          have ho : Odd (k + 1) := by rw [Nat.odd_iff]; omega
          exact ho.pow
        apply sub_eq_zero.mp
        simpa [map_sub, reduced_even_diagonal A hA (Nat.pos_of_ne_zero hz),
          F_power_candidate (Nat.pos_of_ne_zero hz) he, hx] using h.symm
      · obtain ⟨d, rfl⟩ : ∃ d, k = d + 1 := ⟨k - 1, by omega⟩
        have h := derivative_difference (reduced A) F d ((d + 2) ^ 2 - 1) F_constant ih
        have hcast : ((d + 1 : ℕ) : K) = 1 := by
          apply ZMod.natCast_eq_one_iff_odd.mpr
          rw [Nat.odd_iff]
          omega
        apply sub_eq_zero.mp
        simpa [map_sub, reduced_normalized A hA d, F_normalized_candidate d (by omega),
          hcast] using h.symm

theorem parity (A : PowerSeries ℤ) (hA : IsGF A) (k : ℕ) (hk : 0 < k) :
    Odd (coeff k A) ↔ ∃ m : ℕ, Fibbinary m ∧ k = 2 * m + 1 := by
  classical
  rw [← ZMod.intCast_eq_one_iff_odd]
  change reduceInt (coeff k A) = 1 ↔ _
  rw [← coeff_map, ← show reduced A = PowerSeries.map reduceInt A by rfl, reduced_eq_pattern A hA]
  by_cases he : 2 ∣ k
  · have hn : ¬ ∃ m : ℕ, Fibbinary m ∧ k = 2 * m + 1 := by
      rintro ⟨m, _, h⟩
      omega
    simp [coeff_F_even hk he, hn]
  · obtain ⟨m, rfl⟩ : ∃ m, k = 2 * m + 1 := ⟨k / 2, by omega⟩
    have h : (∃ j : ℕ, Fibbinary j ∧ 2 * m + 1 = 2 * j + 1) ↔ Fibbinary m := by
      constructor
      · rintro ⟨j, hj, he⟩
        have : j = m := by omega
        simpa [this] using hj
      · exact fun hm => ⟨m, hm, rfl⟩
    rw [h, coeff_F_odd, coeff_B]
    split_ifs <;> simp_all

end FactorialParity

theorem solution : OMA.R_oeis_a263190_R1.H2 :=
  FactorialParity.parity
end ChildH2

namespace ChildH3
/-!
# Positivity and the forward limit for OEIS A263190

Normalize coefficient n by (n!)². The binomial diagonal gives a factorial
convolution whose effective error is small once all earlier normalized
coefficients lie in [0,1]. A finite inversion closes strong induction. The
base through index 205 is checked against the original integer diagonal by
extracting digits of a polynomial power. Dominated convergence gives H3.

The original conjectures appear in Paul D. Hanna's OEIS entry A263190.
The registered parent supplies the inverse-factorial convolution identity.
-/

section

open Finset Filter Topology

namespace OMA.Factorial263190

noncomputable def binomialFactor (n i : ℕ) : ℝ :=
  (((n+1)^2 - 1 - i : ℕ) : ℝ) / ((n-i : ℕ) : ℝ)^2

noncomputable def binomialWeight (n j : ℕ) : ℝ :=
  (∏ i ∈ range j, binomialFactor n i) / ((j+1).factorial : ℝ)

theorem binomialFactor_nonneg (n i : ℕ) : 0 ≤ binomialFactor n i := by
  unfold binomialFactor
  positivity

theorem binomialWeight_nonneg (n j : ℕ) : 0 ≤ binomialWeight n j := by
  exact div_nonneg (prod_nonneg fun i _ => binomialFactor_nonneg n i) (by positivity)

theorem binomialWeight_normalize {n j : ℕ} (hj : j ≤ n) :
    binomialWeight n j / ((n-j).factorial : ℝ)^2 =
      ((((n+1)^2).choose (j+1) : ℕ) : ℝ) / (((n+1).factorial : ℝ)^2) := by
  let q := (n+1)^2
  have hq1 : q - 1 + 1 = q := Nat.sub_add_cancel (by dsimp [q]; nlinarith)
  have hc : q * (q-1).descFactorial j = (j+1).factorial * q.choose (j+1) := by
    calc
      _ = ((q-1)+1).descFactorial (j+1) := by rw [Nat.succ_descFactorial_succ, hq1]
      _ = _ := by rw [hq1, Nat.descFactorial_eq_factorial_mul_choose]
  have hd := Nat.factorial_mul_descFactorial hj
  have hcn : (q : ℝ) * ((q-1).descFactorial j : ℝ) =
      ((j+1).factorial : ℝ) * (q.choose (j+1) : ℝ) := by exact_mod_cast hc
  have hdn : ((n-j).factorial : ℝ) * (n.descFactorial j : ℝ) = (n.factorial : ℝ) := by
    exact_mod_cast hd
  have hprod (a : ℕ) : (∏ i ∈ range j, ((a-i : ℕ) : ℝ)) = (a.descFactorial j : ℝ) := by
    rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
  have hpos : (0 : ℝ) < (n.descFactorial j : ℝ) := by exact_mod_cast Nat.descFactorial_pos.mpr hj
  change ((∏ i ∈ range j, (((q-1-i : ℕ) : ℝ) / ((n-i : ℕ) : ℝ)^2)) / _) / _ = _
  rw [prod_div_distrib, prod_pow, hprod, hprod, Nat.factorial_succ n, Nat.cast_mul,
      ← hdn]
  change _ = (q.choose (j+1) : ℝ) / (((n+1 : ℕ) : ℝ) * _) ^ 2
  have hq : (q : ℝ) = ((n+1 : ℕ) : ℝ)^2 := by simp [q]
  rw [hq] at hcn
  field_simp
  nlinarith [hcn]

theorem binomialFactor_limit (i : ℕ) :
    Tendsto (fun n => binomialFactor n i) atTop (𝓝 1) := by
  have hr : Tendsto (fun n : ℕ => (1 : ℝ) / ((n-i : ℕ) : ℝ)) atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp (tendsto_sub_atTop_nat i)
  have hlim := ((tendsto_const_nhds (x := (1:ℝ))).add
    ((tendsto_const_nhds (x := 2*((i:ℝ)+1))).mul hr)).add
    ((tendsto_const_nhds (x := ((i:ℝ)+1)^2-1-(i:ℝ))).mul (hr.pow 2))
  apply (show Tendsto _ atTop (𝓝 (1:ℝ)) from by simpa using hlim).congr'
  filter_upwards [eventually_ge_atTop (i+1)] with n hn
  have hin : i < n := by omega
  have hs : 1 ≤ (n+1)^2 := by nlinarith
  have hiq : i ≤ (n+1)^2 - 1 := by
    have ht : i+1 ≤ (n+1)^2 := by nlinarith
    omega
  have hden : (n:ℝ)-(i:ℝ) ≠ 0 := ne_of_gt (sub_pos.mpr (by exact_mod_cast hin))
  simp only [binomialFactor, Nat.cast_sub hiq, Nat.cast_sub hs, Nat.cast_sub hin.le,
    Nat.cast_pow, Nat.cast_add, Nat.cast_one]
  field_simp
  ring

theorem binomialWeight_limit (j : ℕ) :
    Tendsto (fun n => binomialWeight n j) atTop (𝓝 (1 / ((j+1).factorial : ℝ))) := by
  have hp : Tendsto (fun n => ∏ i ∈ range j, binomialFactor n i) atTop (𝓝 1) := by
    simpa using tendsto_finsetProd (range j) (fun i _ => binomialFactor_limit i)
  exact hp.div_const _

theorem binomialWeight_le {n j : ℕ} (hj : j ≤ n) :
    binomialWeight n j ≤ (16:ℝ)^j / ((j+1).factorial : ℝ) := by
  have hratio (i : ℕ) (hi : i ∈ range j) :
      binomialFactor n i ≤ (((j:ℝ)+1) / ((j-i : ℕ) : ℝ))^2 := by
    have hij : i < j := mem_range.mp hi
    have hin := lt_of_lt_of_le hij hj
    have hn : 0 < ((n-i : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hin
    have hji : 0 < ((j-i : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hij
    have hnum : (((n+1)^2-1-i : ℕ) : ℝ) ≤ ((n:ℝ)+1)^2 := by
      have h : (n+1)^2-1-i ≤ (n+1)^2 := by omega
      exact_mod_cast h
    have hfrac : ((n:ℝ)+1) / ((n-i : ℕ) : ℝ) ≤ ((j:ℝ)+1) / ((j-i : ℕ) : ℝ) := by
      rw [div_le_div_iff₀ hn hji, Nat.cast_sub hij.le, Nat.cast_sub hin.le]
      have pos : 0 ≤ ((n:ℝ)-(j:ℝ))*((i:ℝ)+1) := by
        exact mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hj)) (by positivity)
      nlinarith
    calc
      binomialFactor n i ≤ ((n:ℝ)+1)^2 / ((n-i : ℕ) : ℝ)^2 :=
        div_le_div_of_nonneg_right hnum (by positivity)
      _ = (((n:ℝ)+1) / ((n-i : ℕ) : ℝ))^2 := (div_pow ..).symm
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hfrac _
  have hprod : (∏ i ∈ range j, binomialFactor n i) ≤
      (((j:ℝ)+1)^j / (j.factorial : ℝ))^2 := by
    calc
      _ ≤ ∏ i ∈ range j, (((j:ℝ)+1) / ((j-i : ℕ) : ℝ))^2 :=
        prod_le_prod (fun i _ => binomialFactor_nonneg n i) hratio
      _ = _ := by
        rw [prod_pow, prod_div_distrib, prod_const, card_range]
        rw [← Nat.cast_prod, ← Nat.descFactorial_eq_prod_range, Nat.descFactorial_self]
  have hnat : (j+1)^j ≤ j.factorial * 2^(j+j) := by
    calc
      _ = ∏ _i ∈ range j, (j+1) := by simp
      _ ≤ ∏ i ∈ range j, (j+1+i) := prod_le_prod' (fun _ _ => by omega)
      _ = j.factorial * (j+j).choose j := by
        rw [← Nat.ascFactorial_eq_prod_range, Nat.ascFactorial_eq_factorial_mul_choose]
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.choose_le_two_pow _ _)
  have hfour : ((j:ℝ)+1)^j / (j.factorial : ℝ) ≤ 4^j := by
    apply (div_le_iff₀ (by positivity)).mpr
    have hreal : ((j:ℝ)+1)^j ≤ (j.factorial : ℝ)*(2:ℝ)^(j+j) := by exact_mod_cast hnat
    simpa only [pow_add, ← mul_pow, mul_comm (j.factorial : ℝ), show (2:ℝ)*2=4 by norm_num] using hreal
  apply div_le_div_of_nonneg_right _ (by positivity)
  calc
    _ ≤ _ := hprod
    _ ≤ ((4:ℝ)^j)^2 := pow_le_pow_left₀ (by positivity) hfour _
    _ = _ := by rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num

end OMA.Factorial263190

end

section

open Finset PowerSeries
open scoped PowerSeries

namespace OMA.Factorial263190

theorem coefficient_one_add_X_mul_pow (U : PowerSeries ℝ) (n q : ℕ) (hn : 0 < n) (hnq : n ≤ q) :
    coeff n ((1 + X * U)^q) = ∑ j ∈ range n,
      (q.choose (j+1) : ℝ) * coeff (n-(j+1)) (U^(j+1)) := by
  rw [add_comm (1 : PowerSeries ℝ), add_pow, map_sum]
  have term (j : ℕ) : coeff n ((X * U)^j * 1^(q-j) * (q.choose j : PowerSeries ℝ)) =
      if j ≤ n then (q.choose j : ℝ) * coeff (n-j) (U^j) else 0 := by
    rw [one_pow, mul_one, mul_pow]
    rw [← map_natCast (C : ℝ →+* PowerSeries ℝ) (q.choose j), coeff_mul_C, coeff_X_pow_mul']
    split_ifs <;> ring
  simp_rw [term]
  rw [← sum_subset (range_mono (Nat.succ_le_succ hnq)) (fun j hj hbad => by
    have hnj : ¬ j ≤ n := by simpa using hbad
    simp [hnj])]
  rw [sum_range_succ']
  simp only [tsub_zero, pow_zero, Nat.zero_le, if_true, Nat.choose_zero_right, Nat.cast_one,
    one_mul, coeff_one, if_neg hn.ne', add_zero]
  apply sum_congr rfl
  intro j hj
  simp [show j+1 ≤ n by simpa using hj]

theorem real_diagonal_summands (P : PowerSeries ℝ)
    (h : ∀ n : ℕ, 1 ≤ n → coeff (n-1) (P^(n^2)) = (n.factorial : ℝ)^2) :
    let U := PowerSeries.mk (fun d => coeff (d+1) P)
    coeff 0 P = 1 ∧ coeff 0 U = 1 ∧
    ∀ n : ℕ, 0 < n → ((n+1).factorial : ℝ)^2 = ∑ j ∈ range n,
      (((n+1)^2).choose (j+1) : ℝ) * coeff (n-(j+1)) (U^(j+1)) := by
  dsimp only
  let U := PowerSeries.mk (fun d => coeff (d+1) P)
  have h0 : coeff 0 P = 1 := by simpa using h 1 (by decide)
  have hp : P = 1 + X * U := by
    have hc : constantCoeff P = 1 := (coeff_zero_eq_constantCoeff_apply P).symm.trans h0
    simpa only [U, hc, map_one, add_comm] using P.eq_X_mul_shift_add_const
  have hd (n : ℕ) (hn : 0 < n) : ((n+1).factorial : ℝ)^2 = ∑ j ∈ range n,
      (((n+1)^2).choose (j+1) : ℝ) * coeff (n-(j+1)) (U^(j+1)) := by
    calc
      _ = coeff n (P^((n+1)^2)) := by simpa using (h (n+1) (by omega)).symm
      _ = _ := by
        nth_rewrite 1 [hp]
        apply coefficient_one_add_X_mul_pow _ _ _ hn
        nlinarith
  have h1 := hd 1 (by decide)
  norm_num [Nat.choose, Nat.factorial] at h1
  exact ⟨h0, (coeff_zero_eq_constantCoeff_apply U).trans h1, hd⟩

end OMA.Factorial263190

end

section

namespace OMA.Factorial263190

open Finset PowerSeries Filter Topology


private theorem factorial_interior (a b : ℕ) :
    (a+2).factorial * (b+2).factorial ≤ 2 * (a+b+2).factorial := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [show a+1+2 = (a+2)+1 by omega, Nat.factorial_succ (a+2),
      show a+1+b+2 = (a+b+2)+1 by omega, Nat.factorial_succ (a+b+2)]
    calc
      _ = (a+3) * ((a+2).factorial * (b+2).factorial) := by ac_rfl
      _ ≤ (a+b+3) * (2 * (a+b+2).factorial) := Nat.mul_le_mul (by omega) ih
      _ = _ := by ac_rfl

private theorem interior_weight {d i : ℕ} (hi : i ∈ range d) :
    ((Nat.factorial ((i+1) + 1) : ℝ) ^ 2) * ((Nat.factorial ((d-i) + 1) : ℝ) ^ 2) ≤ 4 * ((Nat.factorial ((d+1) + 1) : ℝ) ^ 2) / ((d:ℝ)+2)^2 := by
  have hi' := mem_range.mp hi
  have h₁ := factorial_interior i (d-i-1)
  rw [show d-i-1+2=d-i+1 by omega, show i+(d-i-1)+2=d+1 by omega] at h₁
  have h₂ : ((i+2).factorial:ℝ) * ((d-i+1).factorial:ℝ) ≤ 2*((d+1).factorial:ℝ) := by
    exact_mod_cast h₁
  have heq : ((Nat.factorial ((d+1) + 1) : ℝ) ^ 2) = ((d:ℝ)+2)^2 * ((Nat.factorial ((d) + 1) : ℝ) ^ 2) := by
    simp only [Nat.factorial_succ (d+1), Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_pow]
    ring
  calc
    _ = (((i+2).factorial:ℝ) * ((d-i+1).factorial:ℝ))^2 := by ring
    _ ≤ (2*((d+1).factorial:ℝ))^2 := pow_le_pow_left₀ (by positivity) h₂ 2
    _ = _ := by rw [heq]; field_simp; ring

private theorem split_coeff_mul (S U : PowerSeries ℝ) (d : ℕ) :
    coeff (d+1) (S*U) = coeff (d+1) S * coeff 0 U + coeff 0 S * coeff (d+1) U +
      ∑ i ∈ range d, coeff (i+1) S * coeff (d-i) U := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range_succ,
    sum_range_succ']
  simp only [Nat.sub_self, Nat.sub_zero, Nat.add_sub_add_right]
  ring

private theorem interior_sum {S U : PowerSeries ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hs : ∀ i, 0 ≤ coeff i S ∧ coeff i S ≤ C * ((Nat.factorial ((i) + 1) : ℝ) ^ 2))
    (hu : ∀ i, 0 ≤ coeff i U ∧ coeff i U ≤ ((Nat.factorial ((i) + 1) : ℝ) ^ 2)) (d : ℕ) :
    let z := ∑ i ∈ range d, coeff (i+1) S * coeff (d-i) U
    0 ≤ z ∧ z ≤ C * ((d:ℝ)*4 / ((d:ℝ)+2)^2) * ((Nat.factorial ((d+1) + 1) : ℝ) ^ 2) := by
  dsimp only
  constructor
  · exact sum_nonneg fun i _ => mul_nonneg (hs _).1 (hu _).1
  · calc
      _ ≤ ∑ _i ∈ range d, C*(4 * ((Nat.factorial ((d+1) + 1) : ℝ) ^ 2) / ((d:ℝ)+2)^2) := by
        apply sum_le_sum
        intro i hi
        calc
          _ ≤ (C * ((Nat.factorial ((i+1) + 1) : ℝ) ^ 2))*((Nat.factorial ((d-i) + 1) : ℝ) ^ 2) := mul_le_mul (hs _).2 (hu _).2 (hu _).1 (by positivity)
          _ = C*(((Nat.factorial ((i+1) + 1) : ℝ) ^ 2)*((Nat.factorial ((d-i) + 1) : ℝ) ^ 2)) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (interior_weight hi) hC
      _ = _ := by simp; ring

theorem factorial_pow_bounds (U : PowerSeries ℝ) (h0 : coeff 0 U = 1)
    (hpos : ∀ d, 0 ≤ coeff d U) (hle : ∀ d, coeff d U ≤ ((Nat.factorial ((d) + 1) : ℝ) ^ 2))
    (k d : ℕ) : 0 ≤ coeff d (U^(k+1)) ∧ coeff d (U^(k+1)) ≤ (3:ℝ)^k * ((Nat.factorial ((d) + 1) : ℝ) ^ 2) := by
  induction k generalizing d with
  | zero => simpa using And.intro (hpos d) (hle d)
  | succ k ih =>
    have hzero (t : ℕ) : coeff 0 (U^t) = 1 := by
      rw [coeff_zero_eq_constantCoeff] at h0 ⊢
      simp [h0]
    cases d with
    | zero => rw [hzero]; simp [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 3)]
    | succ d =>
      rw [pow_succ U (k+1), split_coeff_mul, h0, hzero, mul_one, one_mul]
      have hI := interior_sum (S:=U^(k+1)) (U:=U) (C:=(3:ℝ)^k) (by positivity)
        ih (fun i => ⟨hpos i, hle i⟩) d
      have hlo : 0 ≤ coeff (d+1) (U^(k+1)) + coeff (d+1) U := add_nonneg (ih _).1 (hpos _)
      refine ⟨add_nonneg hlo hI.1, ?_⟩
      have hf : (d:ℝ)*4 / ((d:ℝ)+2)^2 ≤ 1 := by
        apply (div_le_iff₀ (by positivity)).mpr
        nlinarith [sq_nonneg (d:ℝ)]
      have hI' := hI.2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hf (by positivity)) (by positivity))
      have h1 : 1 ≤ (3:ℝ)^k := one_le_pow₀ (by norm_num)
      have hU := (hle (d+1)).trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right h1 (show 0 ≤ ((Nat.factorial ((d+1) + 1) : ℝ) ^ 2) by positivity))
      rw [pow_succ (3:ℝ) k]
      linarith [(ih (d+1)).2]

theorem factorial_pow_error (U : PowerSeries ℝ) (h0 : coeff 0 U = 1)
    (hpos : ∀ d, 0 ≤ coeff d U) (hle : ∀ d, coeff d U ≤ ((Nat.factorial ((d) + 1) : ℝ) ^ 2))
    (k d : ℕ) (hd : 0 < d) :
    0 ≤ coeff d (U^(k+1)) - ((k:ℝ)+1)*coeff d U ∧
      (coeff d (U^(k+1)) - ((k:ℝ)+1)*coeff d U) / ((Nat.factorial ((d) + 1) : ℝ) ^ 2) ≤ 2*((3:ℝ)^k-1)/((d:ℝ)+1) := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  have hw : 0 < ((Nat.factorial ((d+1) + 1) : ℝ) ^ 2) := by positivity
  have hd' : 0 < (d:ℝ)+2 := by positivity
  induction k with
  | zero => simp
  | succ k ih =>
    have hzero : coeff 0 (U^(k+1)) = 1 := by
      rw [coeff_zero_eq_constantCoeff] at h0 ⊢
      simp [h0]
    rw [pow_succ U (k+1), split_coeff_mul, h0, hzero, mul_one, one_mul]
    have hI := interior_sum (S:=U^(k+1)) (U:=U) (C:=(3:ℝ)^k) (by positivity)
      (factorial_pow_bounds U h0 hpos hle k) (fun i => ⟨hpos i, hle i⟩) d
    norm_num only [Nat.cast_add, Nat.cast_one, Nat.cast_succ] at ih ⊢
    have hm : (d:ℝ)*4 / ((d:ℝ)+2)^2 ≤ 4/((d:ℝ)+2) := by
      rw [div_le_div_iff₀ (by positivity) hd']
      nlinarith [show 0 ≤ (d:ℝ) by positivity]
    have hI' := hI.2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm (by positivity)) hw.le)
    constructor
    · linarith [ih.1, hI.1]
    · apply (div_le_iff₀ hw).mpr
      have hprev := (div_le_iff₀ hw).mp ih.2
      rw [show (d:ℝ)+1+1 = d+2 by ring] at hprev ⊢
      rw [pow_succ (3:ℝ) k]
      calc
        _ = (coeff (d+1) (U^(k+1)) - ((k:ℝ)+1)*coeff (d+1) U) +
          ∑ i ∈ range d, coeff (i+1) (U^(k+1)) * coeff (d-i) U := by
            change _ + _ + _ - _ * coeff (d+1) U = _
            ring
        _ ≤ _ := add_le_add hprev hI'
        _ = _ := by ring

theorem factorial_pow_asymptotic (U : PowerSeries ℝ) (h0 : coeff 0 U = 1)
    (hpos : ∀ d, 0 ≤ coeff d U) (hle : ∀ d, coeff d U ≤ ((Nat.factorial ((d) + 1) : ℝ) ^ 2)) (k : ℕ) :
    Tendsto (fun d => (coeff d (U^(k+1)) - ((k:ℝ)+1)*coeff d U)/((Nat.factorial ((d) + 1) : ℝ) ^ 2)) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (h := fun d : ℕ => 2*((3:ℝ)^k-1)/((d:ℝ)+1))
  · simpa only [mul_zero, mul_one_div] using
      (tendsto_const_nhds (x:=2*((3:ℝ)^k-1))).mul (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ))
  · filter_upwards [eventually_gt_atTop 0] with d hd
    exact div_nonneg (factorial_pow_error U h0 hpos hle k d hd).1 (by positivity)
  · filter_upwards [eventually_gt_atTop 0] with d hd
    exact (factorial_pow_error U h0 hpos hle k d hd).2

private theorem bounded_prefix (U : PowerSeries ℝ) (h0 : coeff 0 U = 1) (d : ℕ)
    (hpos : ∀ i ≤ d, 0 ≤ coeff i U) (hle : ∀ i ≤ d, coeff i U ≤ ((Nat.factorial ((i) + 1) : ℝ) ^ 2)) :
    ∃ V : PowerSeries ℝ, coeff 0 V = 1 ∧ (∀ i, 0 ≤ coeff i V) ∧ (∀ i, coeff i V ≤ ((Nat.factorial ((i) + 1) : ℝ) ^ 2)) ∧
      coeff d V = coeff d U ∧ ∀ k, coeff d (V^k) = coeff d (U^k) := by
  let V : PowerSeries ℝ := PowerSeries.mk fun i => if i ≤ d then coeff i U else 0
  have same : ∀ i ≤ d, coeff i V = coeff i U := by
    intro i hi
    simp [V, hi]
  refine ⟨V, (same 0 (by omega)).trans h0, ?_, ?_, same d le_rfl, ?_⟩
  · intro i
    by_cases hi : i ≤ d
    · simpa only [same _ hi] using hpos i hi
    · simp [V,hi]
  · intro i
    by_cases hi : i ≤ d
    · simpa only [same _ hi] using hle i hi
    · simp [V,hi]
  · have agree (k m : ℕ) (hm : m ≤ d) : coeff m (V^k) = coeff m (U^k) := by
      induction k generalizing m with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, pow_succ, coeff_mul, coeff_mul]
        apply sum_congr rfl
        intro p hp
        have he : p.1 + p.2 = m := mem_antidiagonal.mp hp
        rw [ih p.1 (by omega), same p.2 (by omega)]
    exact fun k => agree k d le_rfl

theorem factorial_pow_bounds_upto (U : PowerSeries ℝ) (h0 : coeff 0 U = 1) (k d : ℕ)
    (hpos : ∀ i ≤ d, 0 ≤ coeff i U) (hle : ∀ i ≤ d, coeff i U ≤ ((Nat.factorial ((i) + 1) : ℝ) ^ 2)) :
    0 ≤ coeff d (U^(k+1)) ∧ coeff d (U^(k+1)) ≤ (3:ℝ)^k * ((Nat.factorial ((d) + 1) : ℝ) ^ 2) := by
  obtain ⟨V,hV0,hVp,hVm,_,same⟩ := bounded_prefix U h0 d hpos hle
  simpa only [same] using factorial_pow_bounds V hV0 hVp hVm k d

theorem factorial_pow_error_upto (U : PowerSeries ℝ) (h0 : coeff 0 U = 1) (k d : ℕ) (hd : 0 < d)
    (hpos : ∀ i ≤ d, 0 ≤ coeff i U) (hle : ∀ i ≤ d, coeff i U ≤ ((Nat.factorial ((i) + 1) : ℝ) ^ 2)) :
    0 ≤ coeff d (U^(k+1)) - ((k:ℝ)+1)*coeff d U ∧
      (coeff d (U^(k+1)) - ((k:ℝ)+1)*coeff d U) / ((Nat.factorial ((d) + 1) : ℝ) ^ 2) ≤ 2*((3:ℝ)^k-1)/((d:ℝ)+1) := by
  obtain ⟨V,hV0,hVp,hVm,eq,same⟩ := bounded_prefix U h0 d hpos hle
  simpa only [same,eq] using factorial_pow_error V hV0 hVp hVm k d hd

end OMA.Factorial263190

end

section

open Filter Topology Finset PowerSeries

namespace OMA.Factorial263190

theorem factorial_convolution_transfer (b : ℕ → ℝ) (w c : ℕ → ℕ → ℝ)
    (hb : ∀ n, 0 ≤ b n ∧ b n ≤ 1)
    (hsum : ∀ n, 0 < n → (∑ k ∈ range n, w n k * c n k) = 1)
    (hw : ∀ n k, k < n → 0 ≤ w n k ∧ w n k ≤ 16^k / ((k+1).factorial : ℝ))
    (hc : ∀ n k, k < n → 0 ≤ c n k ∧ c n k ≤ 3^k)
    (hwlim : ∀ k, Tendsto (fun n => w n k) atTop (𝓝 (1/((k+1).factorial : ℝ))))
    (hclim : ∀ k, Tendsto (fun n => c n k - ((k:ℝ)+1)*b (n-k)) atTop (𝓝 0)) :
    Tendsto (fun n => ∑ k ∈ range (n+1), b (n-k)/(k.factorial : ℝ)) atTop (𝓝 1) := by
  classical
  let V (n k : ℕ) : ℝ := if k ≤ n then b (n-k)/(k.factorial : ℝ) else 0
  let T (n k : ℕ) : ℝ := if k < n then w n k*c n k else 0
  let D (n k : ℕ) : ℝ := T n k - V n k
  have termlimit (k : ℕ) : Tendsto (fun n => D n k) atTop (𝓝 0) := by
    have hfac : ((k:ℝ)+1) * (1/((k+1).factorial : ℝ)) = 1/(k.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      field_simp
    have hdelta : Tendsto (fun n => ((k:ℝ)+1)*w n k - 1/(k.factorial : ℝ)) atTop (𝓝 0) := by
      simpa only [hfac, sub_self] using
        (((tendsto_const_nhds (x := (k:ℝ)+1)).mul (hwlim k)).sub
          (tendsto_const_nhds (x := 1/(k.factorial : ℝ))))
    have hdb : Tendsto (fun n => (((k:ℝ)+1)*w n k - 1/(k.factorial : ℝ))*b (n-k))
        atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero] at hdelta ⊢
      apply squeeze_zero (fun _ => norm_nonneg _) _ hdelta
      intro n
      rw [norm_mul, Real.norm_eq_abs (b _), abs_of_nonneg (hb _).1]
      exact mul_le_of_le_one_right (norm_nonneg _) (hb _).2
    have htotal := ((hwlim k).mul (hclim k)).add hdb
    have hz : (1 / ((k+1).factorial : ℝ))*0+0=0 := by ring
    rw [hz] at htotal
    apply htotal.congr'
    filter_upwards [eventually_gt_atTop k] with n hn
    dsimp only [D, T, V]
    rw [if_pos hn, if_pos hn.le]
    ring
  let bound (k : ℕ) : ℝ := 48^k/(k.factorial : ℝ) + 1/(k.factorial : ℝ)
  have bound_sum : Summable bound := by
    simpa [bound] using (Real.summable_pow_div_factorial 48).add (Real.summable_pow_div_factorial 1)
  have hbound (n k : ℕ) : ‖D n k‖ ≤ bound k := by
    have hT : ‖T n k‖ ≤ (48:ℝ)^k/(k.factorial : ℝ) := by
      by_cases h : k < n
      · simp only [T, if_pos h, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hw n k h).1 (hc n k h).1)]
        calc
          _ ≤ ((16:ℝ)^k / ((k+1).factorial : ℝ))*3^k :=
            mul_le_mul (hw n k h).2 (hc n k h).2 (hc n k h).1 (by positivity)
          _ = (48:ℝ)^k / ((k+1).factorial : ℝ) := by
            rw [div_mul_eq_mul_div, ← mul_pow]
            norm_num
          _ ≤ _ := by
            apply div_le_div_of_nonneg_left (by positivity) (by positivity)
            exact_mod_cast Nat.factorial_le (Nat.le_succ k)
      · simp [T, h] <;> positivity
    have hV : ‖V n k‖ ≤ 1/(k.factorial : ℝ) := by
      by_cases h : k ≤ n
      · simp only [V, if_pos h, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (hb (n-k)).1 (by positivity : 0 ≤ (k.factorial:ℝ)))]
        exact div_le_div_of_nonneg_right (hb _).2 (by positivity)
      · simp [V, h] <;> positivity
    exact (norm_sub_le _ _).trans (add_le_add hT hV)
  have hlim : Tendsto (fun n => ∑' k, D n k) atTop (𝓝 0) := by
    simpa using tendsto_tsum_of_dominated_convergence (g := fun _ : ℕ => (0:ℝ))
      bound_sum termlimit (Eventually.of_forall hbound)
  have hsumD (n : ℕ) (hn : 0 < n) : (∑' k, D n k) =
      1 - ∑ k ∈ range (n+1), b (n-k)/(k.factorial : ℝ) := by
    have hout (k : ℕ) (hk : k ∉ range (n+1)) : D n k = 0 := by
      have h : n < k := by simpa using hk
      simp [D, T, V, not_lt.mpr h.le, not_le.mpr h]
    rw [(hasSum_sum_of_ne_finset_zero hout).tsum_eq]
    simp only [D, sum_sub_distrib]
    have hTsum := hsum n hn
    have hTsmall : (∑ k ∈ range n, T n k) = ∑ k ∈ range n, w n k*c n k := by
      apply sum_congr rfl
      intro k hk
      simp [T, mem_range.mp hk]
    rw [sum_range_succ (f := T n), hTsmall, hTsum]
    simp only [T, lt_self_iff_false, if_false, add_zero]
    congr 1
    apply sum_congr rfl
    intro k hk
    simp [V, show k ≤ n by simpa using hk]
  have hfinal := (tendsto_const_nhds (x := (1:ℝ))).sub hlim
  rw [sub_zero] at hfinal
  apply hfinal.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [hsumD n hn]
  ring

theorem factorial_exponential_coefficient (b : ℕ → ℝ) (n : ℕ) :
    coeff n ((PowerSeries.mk b) * PowerSeries.exp ℝ) =
      ∑ k ∈ range (n+1), b (n-k)/(k.factorial : ℝ) := by
  rw [mul_comm, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply sum_congr rfl
  intro k _
  simp only [coeff_mk, coeff_exp, map_div₀, map_one, map_natCast]
  ring

end OMA.Factorial263190

end

section

open Filter Topology Finset PowerSeries

namespace OMA.Factorial263190

noncomputable def normalizedCoefficient (P : PowerSeries ℝ) (n : ℕ) : ℝ :=
  coeff n P / (n.factorial : ℝ)^2

noncomputable def shiftedSeries (P : PowerSeries ℝ) : PowerSeries ℝ :=
  PowerSeries.mk (fun d => coeff (d+1) P)

noncomputable def normalizedPower (P : PowerSeries ℝ) (n k : ℕ) : ℝ :=
  coeff (n-(k+1)) ((shiftedSeries P)^(k+1)) /
    ((n-(k+1)+1).factorial : ℝ)^2

theorem normalizedPower_zero {P : PowerSeries ℝ} {n : ℕ} (hn : 0 < n) :
    normalizedPower P n 0 = normalizedCoefficient P n := by
  simp [normalizedPower, normalizedCoefficient, shiftedSeries,
    show n-1+1 = n by omega]

theorem normalized_diagonal (P : PowerSeries ℝ)
    (h : ∀ n : ℕ, 1 ≤ n → coeff (n-1) (P^(n^2)) = (n.factorial : ℝ)^2)
    (n : ℕ) (hn : 0 < n) :
    (∑ k ∈ range n, binomialWeight n k * normalizedPower P n k) = 1 := by
  have hd := (real_diagonal_summands P h).2.2 n hn
  calc
    _ = ∑ k ∈ range n, ((((n+1)^2).choose (k+1) : ℝ) *
        coeff (n-(k+1)) ((shiftedSeries P)^(k+1))) / ((n+1).factorial : ℝ)^2 := by
      apply sum_congr rfl
      intro k hk
      have hk' := mem_range.mp hk
      rw [normalizedPower, show n-(k+1)+1=n-k by omega]
      have he := binomialWeight_normalize hk'.le
      calc
        _ = (binomialWeight n k / ((n-k).factorial:ℝ)^2) *
              coeff (n-(k+1)) ((shiftedSeries P)^(k+1)) := by ring
        _ = _ := by rw [he]; ring
    _ = _ := by
      change ((n+1).factorial:ℝ)^2 = ∑ k ∈ range n, (((n+1)^2).choose (k+1):ℝ) *
        coeff (n-(k+1)) ((shiftedSeries P)^(k+1)) at hd
      simp only [div_eq_mul_inv, ← sum_mul, ← hd, mul_inv_cancel₀ (by positivity : ((n+1).factorial:ℝ)^2 ≠ 0)]

theorem earlier_power_bounds (P : PowerSeries ℝ) (hu : coeff 0 (shiftedSeries P) = 1)
    {n : ℕ}
    (hb : ∀ i < n, 0 ≤ normalizedCoefficient P i ∧ normalizedCoefficient P i ≤ 1) :
    (∀ k, 1 ≤ k → k < n →
      0 ≤ normalizedPower P n k ∧ normalizedPower P n k ≤ 3^k) ∧
    (∀ k, 1 ≤ k → k+1 < n →
      0 ≤ normalizedPower P n k - ((k:ℝ)+1)*normalizedCoefficient P (n-k) ∧
      normalizedPower P n k - ((k:ℝ)+1)*normalizedCoefficient P (n-k) ≤
        2*((3:ℝ)^k-1) / ((n-k : ℕ) : ℝ)) := by
  have hU (i : ℕ) (hi : i+1<n) :
      0 ≤ coeff i (shiftedSeries P) ∧ coeff i (shiftedSeries P) ≤ ((i+1).factorial : ℝ)^2 := by
    simp only [shiftedSeries, coeff_mk]
    obtain ⟨hp,hl⟩ := hb (i+1) hi
    have hx : (0:ℝ) < ((i+1).factorial:ℝ)^2 := by positivity
    exact ⟨by simpa using (le_div_iff₀ hx).mp hp, by simpa using (div_le_iff₀ hx).mp hl⟩
  constructor
  · intro k hk hk'
    let d := n-(k+1)
    have hd : d+1<n := by dsimp [d]; omega
    have hh := factorial_pow_bounds_upto (shiftedSeries P) hu k d
      (fun i hi => (hU i (by omega)).1) (fun i hi => (hU i (by omega)).2)
    exact ⟨div_nonneg hh.1 (by positivity), (div_le_iff₀ (by positivity)).mpr hh.2⟩
  · intro k hk hk'
    let d := n-(k+1)
    have hd : d+1<n := by dsimp [d]; omega
    have hdpos : 0 < d := by dsimp [d]; omega
    have hdk : n-k = d+1 := by dsimp [d]; omega
    have hh := factorial_pow_error_upto (shiftedSeries P) hu k d hdpos
      (fun i hi => (hU i (by omega)).1) (fun i hi => (hU i (by omega)).2)
    have he : normalizedPower P n k - ((k:ℝ)+1)*normalizedCoefficient P (n-k) =
        (coeff d ((shiftedSeries P)^(k+1))-((k:ℝ)+1)*coeff d (shiftedSeries P))/((d+1).factorial:ℝ)^2 := by
      unfold normalizedPower normalizedCoefficient
      change coeff d ((shiftedSeries P)^(k+1))/_ - ((k:ℝ)+1)*(coeff (n-k) P/_) = _
      rw [hdk]
      simp only [shiftedSeries, coeff_mk]
      ring
    rw [he, hdk, Nat.cast_succ]
    exact ⟨div_nonneg hh.1 (by positivity), hh.2⟩

theorem diagonal_implies_forward_limit (P : PowerSeries ℝ)
    (h : ∀ n : ℕ, 1 ≤ n → coeff (n-1) (P^(n^2)) = (n.factorial : ℝ)^2)
    (hb : ∀ n, 0 ≤ normalizedCoefficient P n ∧ normalizedCoefficient P n ≤ 1) :
    Tendsto (fun n => coeff n ((PowerSeries.mk (normalizedCoefficient P)) * PowerSeries.exp ℝ))
      atTop (𝓝 1) := by
  simp only [factorial_exponential_coefficient]
  have hU := (real_diagonal_summands P h).2.1
  have hB (d : ℕ) : 0 ≤ coeff d (shiftedSeries P) ∧
      coeff d (shiftedSeries P) ≤ ((d+1).factorial:ℝ)^2 := by
    simp only [shiftedSeries, coeff_mk]
    have hpos : (0:ℝ) < ((d+1).factorial:ℝ)^2 := by positivity
    exact ⟨by simpa using (le_div_iff₀ hpos).mp (hb (d+1)).1,
      by simpa using (div_le_iff₀ hpos).mp (hb (d+1)).2⟩
  apply factorial_convolution_transfer (normalizedCoefficient P) binomialWeight (normalizedPower P)
    hb (normalized_diagonal P h) (fun n k hk => ⟨binomialWeight_nonneg n k, binomialWeight_le hk.le⟩)
  · intro n k _
    have hpow := factorial_pow_bounds (shiftedSeries P) hU (fun i => (hB i).1)
      (fun i => (hB i).2) k (n-(k+1))
    exact ⟨div_nonneg hpow.1 (by positivity), (div_le_iff₀ (by positivity)).mpr hpow.2⟩
  · exact binomialWeight_limit
  · intro k
    have helim := (factorial_pow_asymptotic (shiftedSeries P) hU (fun i => (hB i).1)
      (fun i => (hB i).2) k).comp (tendsto_sub_atTop_nat (k+1))
    apply helim.congr'
    filter_upwards [eventually_gt_atTop k] with n hn
    have hdk : n-k = n-(k+1)+1 := by omega
    simp only [Function.comp_apply, normalizedPower, normalizedCoefficient, hdk,
      shiftedSeries, coeff_mk]
    ring

theorem int_to_real_diagonal (A : PowerSeries ℤ)
    (h : ∀ n : ℕ, 1 ≤ n → coeff (n-1) (A^(n^2)) = (n.factorial : ℤ)^2) :
    ∀ n : ℕ, 1 ≤ n →
      coeff (n-1) ((PowerSeries.map (Int.castRingHom ℝ) A)^(n^2)) = (n.factorial : ℝ)^2 := by
  intro n hn
  rw [← map_pow, PowerSeries.coeff_map, h n hn]
  simp

theorem nonnegative_diagonal_forward (P : PowerSeries ℝ)
    (h : ∀ n : ℕ, 1 ≤ n → coeff (n-1) (P^(n^2)) = (n.factorial : ℝ)^2)
    (hpos : ∀ n, 0 ≤ coeff n P) :
    Tendsto (fun n => coeff n ((PowerSeries.mk (normalizedCoefficient P)) * PowerSeries.exp ℝ))
      atTop (𝓝 1) := by
  apply diagonal_implies_forward_limit P h
  have hd := real_diagonal_summands P h
  let U := shiftedSeries P
  have hu (k i : ℕ) : 0 ≤ coeff i (U^k) := by
    induction k generalizing i with
    | zero => rw [pow_zero, coeff_one]; split <;> norm_num
    | succ k ih =>
      rw [pow_succ, coeff_mul]
      apply sum_nonneg
      intro p _
      exact mul_nonneg (ih _) (by simpa [U, shiftedSeries] using hpos (p.2+1))
  intro n
  refine ⟨div_nonneg (hpos n) (by positivity), ?_⟩
  cases n with
  | zero => simp [normalizedCoefficient, hd.1]
  | succ m =>
    let n := m+1
    have hn : 0 < n := Nat.succ_pos _
    have hsingle := single_le_sum (f := fun j : ℕ =>
      (((n+1)^2).choose (j+1):ℝ) * coeff (n-(j+1)) (U^(j+1)))
      (fun j _ => mul_nonneg (by positivity) (hu _ _)) (mem_range.mpr hn)
    have hsum := hd.2.2 n hn
    change ((n+1).factorial:ℝ)^2 = ∑ j ∈ range n,
      (((n+1)^2).choose (j+1):ℝ) * coeff (n-(j+1)) (U^(j+1)) at hsum
    change _ ≤ ∑ j ∈ range n, (((n+1)^2).choose (j+1):ℝ) * coeff (n-(j+1)) (U^(j+1)) at hsingle
    have hs : (((n:ℝ)+1)^2) * coeff n P ≤ (((n:ℝ)+1) * (n.factorial:ℝ))^2 := by
      rw [← hsum] at hsingle
      simpa [U, shiftedSeries, Nat.factorial_succ n, show n-1+1=n by omega] using hsingle
    apply (div_le_iff₀ (by positivity)).mpr
    change coeff n P ≤ 1*(n.factorial:ℝ)^2
    rw [one_mul]
    apply le_of_mul_le_mul_left (a:=((n:ℝ)+1)^2) _ (by positivity)
    simpa only [mul_pow] using hs

end OMA.Factorial263190

end

section

namespace OMA.Factorial263190

open Finset

private theorem factor_formula {i n : ℕ} (hi : i < n) :
    binomialFactor n i = 1 + (2*((i:ℝ)+1))/((n-i:ℕ):ℝ) +
      ((i:ℝ)*((i:ℝ)+1))/((n-i:ℕ):ℝ)^2 := by
  have hs : 1 ≤ (n+1)^2 := by nlinarith
  have hiq : i ≤ (n+1)^2-1 := by
    have h : i+1 ≤ (n+1)^2 := by nlinarith
    omega
  have hden : (n:ℝ)-(i:ℝ) ≠ 0 := ne_of_gt (sub_pos.mpr (by exact_mod_cast hi))
  simp only [binomialFactor, Nat.cast_sub hiq, Nat.cast_sub hs,
    Nat.cast_sub hi.le, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
  field_simp
  ring

theorem binomialFactor_ge_one {i n : ℕ} (hi : i < n) : 1 ≤ binomialFactor n i := by
  rw [factor_formula hi]
  have h₁ : 0 ≤ (2*((i:ℝ)+1))/((n-i:ℕ):ℝ) := by positivity
  have h₂ : 0 ≤ ((i:ℝ)*((i:ℝ)+1))/((n-i:ℕ):ℝ)^2 := by positivity
  linarith

theorem binomialFactor_antitone {i a n : ℕ} (hi : i < a) (ha : a ≤ n) :
    binomialFactor n i ≤ binomialFactor a i := by
  have hpos : 0 < ((a-i:ℕ):ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hi
  have hle : ((a-i:ℕ):ℝ) ≤ ((n-i:ℕ):ℝ) := by
    exact_mod_cast Nat.sub_le_sub_right ha i
  rw [factor_formula (hi.trans_le ha), factor_formula hi]
  gcongr

theorem binomialWeight_antitone {a n k : ℕ} (hk : k ≤ a) (ha : a ≤ n) :
    binomialWeight n k ≤ binomialWeight a k := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply prod_le_prod (fun i _ => binomialFactor_nonneg n i)
  intro i hi
  exact binomialFactor_antitone ((mem_range.mp hi).trans_le hk) ha

theorem comparisonWeight_le {n k : ℕ} (hk : k ≤ n) :
    1/(k.factorial:ℝ) ≤ ((k:ℝ)+1)*binomialWeight n k := by
  have hprod : (1:ℝ) ≤ ∏ i ∈ range k, binomialFactor n i :=
    one_le_prod (fun i hi => binomialFactor_ge_one ((mem_range.mp hi).trans_le hk))
  have hcancel : ((k:ℝ)+1)*binomialWeight n k =
      (∏ i ∈ range k, binomialFactor n i) / (k.factorial:ℝ) := by
    rw [binomialWeight, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    field_simp
  rw [hcancel]
  exact div_le_div_of_nonneg_right hprod (by positivity)

theorem binomialWeight_succ (n k : ℕ) :
    binomialWeight n (k+1) =
      binomialWeight n k * binomialFactor n k / ((k:ℝ)+2) := by
  rw [binomialWeight, binomialWeight, prod_range_succ, Nat.factorial_succ (k+1), Nat.cast_mul]
  push_cast
  field_simp
  ring

noncomputable def shortMajorant (k : ℕ) : ℝ :=
  ((k:ℝ)+1)*binomialWeight 200 k - 1/(k.factorial:ℝ) +
    binomialWeight 200 k * (2*((3:ℝ)^k-1)/((200-k:ℕ):ℝ))

noncomputable def tailMajorant (k : ℕ) : ℝ :=
  (48:ℝ)^k/((k+1).factorial:ℝ) + 1/(k.factorial:ℝ)

private theorem tailMajorant_nonneg (k : ℕ) : 0 ≤ tailMajorant k := by
  unfold tailMajorant
  positivity

private theorem tailMajorant_half {k : ℕ} (hk : 136 ≤ k) :
    2*tailMajorant (k+1) ≤ tailMajorant k := by
  have h1 : (96:ℝ) ≤ ((k:ℝ)+2) := by exact_mod_cast (show 96 ≤ k+2 by omega)
  have h2 : (2:ℝ) ≤ ((k:ℝ)+1) := by exact_mod_cast (show 2 ≤ k+1 by omega)
  have hfa : (0:ℝ) < (k.factorial:ℝ) := by positivity
  have hfb : (0:ℝ) < ((k+1).factorial:ℝ) := by positivity
  have ha : 2*((48:ℝ)^(k+1)/((k+1+1).factorial:ℝ)) ≤ (48:ℝ)^k/((k+1).factorial:ℝ) := by
    rw [Nat.factorial_succ (k+1), Nat.cast_mul, pow_succ, ← mul_div_assoc]
    push_cast
    rw [div_le_div_iff₀ (by positivity) hfb]
    nlinarith [mul_nonneg (sub_nonneg.mpr h1) (mul_nonneg (show 0≤(48:ℝ)^k by positivity) hfb.le)]
  have hb : 2*(1/((k+1).factorial:ℝ)) ≤ 1/(k.factorial:ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul, ← mul_div_assoc]
    push_cast
    rw [div_le_div_iff₀ (by positivity) hfa]
    nlinarith [mul_nonneg (sub_nonneg.mpr h2) hfa.le]
  simpa only [tailMajorant,mul_add] using add_le_add ha hb

theorem tailMajorant_sum_lt (r : ℕ) :
    (∑ j ∈ range r, tailMajorant (136+j)) < 2/1000000 := by
  have bound (s : ℕ) : (∑ j ∈ range s, tailMajorant (136+j)) +
      2*tailMajorant (136+s) ≤ 2*tailMajorant 136 := by
    induction s with
    | zero => simp
    | succ s ih =>
      rw [sum_range_succ]
      have ht := tailMajorant_half (k := 136+s) (by omega)
      rw [show 136+s.succ = (136+s)+1 by omega]
      linarith only [ih,ht]
  have h := bound r
  have small : 2*tailMajorant 136 < 2/1000000 := by
    norm_num [tailMajorant, Nat.factorial]
  linarith only [h, small, tailMajorant_nonneg (136+r)]

end OMA.Factorial263190

end

section

namespace OMA.Factorial263190

def precision : ℕ := 10^100

def roundedWeight (k w : ℕ) : ℕ :=
  w * (40400-k) / ((200-k)^2*(k+2)) + 1

def roundedPositive (k w : ℕ) : ℕ :=
  (k+1)*w + (w * (2*(3^k-1)) / (200-k) + 1)

def certificate : ℕ → ℕ × ℕ
  | 0 => (precision,0)
  | k+1 =>
    match certificate k with
    | (w,s) =>
      let v := roundedWeight k w
      (v, s + (roundedPositive (k+1) v - precision/(k+1).factorial))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem certificate_lt : (certificate 135).2 * 1000000 < 91812*precision := by
  decide +kernel

end OMA.Factorial263190

end

section

namespace OMA.Factorial263190

open Finset

private theorem round_upper (a b : ℕ) (hb : 0 < b) :
    (a:ℝ)/(b:ℝ) ≤ ((a/b+1:ℕ):ℝ) := by
  apply (div_le_iff₀ (by exact_mod_cast hb)).2
  exact_mod_cast (show a ≤ (a/b+1)*b by
    simpa only [Nat.mul_comm b] using (Nat.lt_mul_div_succ a hb).le)

private theorem round_lower (a b : ℕ) (hb : 0 < b) :
    ((a/b:ℕ):ℝ) ≤ (a:ℝ)/(b:ℝ) := by
  apply (le_div_iff₀ (by exact_mod_cast hb)).2
  exact_mod_cast Nat.div_mul_le_self a b

private theorem cast_diff_le (a b : ℕ) : (a:ℝ)-(b:ℝ) ≤ ((a-b:ℕ):ℝ) := by
  by_cases h : b ≤ a
  · rw [Nat.cast_sub h]
  · rw [Nat.sub_eq_zero_of_le (by omega : a≤b), Nat.cast_zero]
    exact sub_nonpos.mpr (by exact_mod_cast (show a≤b by omega))

private theorem certificate_succ (k : ℕ) :
    certificate (k+1) =
      (roundedWeight k (certificate k).1, (certificate k).2 +
        (roundedPositive (k+1) (roundedWeight k (certificate k).1) -
          precision/(k+1).factorial)) := by
  rw [certificate]

private theorem weight_rounded {k : ℕ} (hk : k ≤ 135) :
    binomialWeight 200 k * (precision:ℝ) ≤ ((certificate k).1:ℝ) := by
  induction k with
  | zero => simp [certificate,binomialWeight]
  | succ k ih =>
    have hw := ih (by omega)
    have hden : 0 < (200-k)^2*(k+2) := by
      have h : 0 < 200-k := by omega
      positivity
    have hn : (0:ℝ) ≤ ((40400-k:ℕ):ℝ) := by positivity
    have hdenR : 0 < ((200-k:ℕ):ℝ) := by exact_mod_cast (show 0<200-k by omega)
    let w := (certificate k).1
    rw [certificate_succ]
    change binomialWeight 200 (k+1) * (precision:ℝ) ≤ (roundedWeight k w:ℝ)
    calc
      _ = ((binomialWeight 200 k * (precision:ℝ)) * ((40400-k:ℕ):ℝ)) /
          (((200-k:ℕ):ℝ)^2*((k:ℝ)+2)) := by
        rw [binomialWeight_succ,binomialFactor]
        change binomialWeight 200 k * (((40400-k:ℕ):ℝ)/((200-k:ℕ):ℝ)^2) / _ * _ = _
        field_simp
      _ ≤ ((w:ℝ) * ((40400-k:ℕ):ℝ)) / (((200-k:ℕ):ℝ)^2*((k:ℝ)+2)) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hw hn) (by positivity)
      _ ≤ _ := by
        unfold roundedWeight
        simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat] using
          round_upper (w*(40400-k)) ((200-k)^2*(k+2)) hden

private theorem short_rounded {k : ℕ} (hk : k ≤ 135) :
    shortMajorant k * (precision:ℝ) ≤
      ((roundedPositive k (certificate k).1 - precision/k.factorial:ℕ):ℝ) := by
  let w := (certificate k).1
  have hw : binomialWeight 200 k * (precision:ℝ) ≤ (w:ℝ) := weight_rounded hk
  have hp : 1 ≤ (3:ℕ)^k := Nat.one_le_pow k 3 (by decide)
  have hp' : 0 ≤ (2:ℝ)*((3:ℝ)^k-1) := by
    have h : (1:ℝ) ≤ 3^k := by exact_mod_cast hp
    linarith
  have hd : 0 < 200-k := by omega
  have hu := round_upper (w*(2*(3^k-1))) (200-k) hd
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hp,
    Nat.cast_pow, Nat.cast_one] at hu
  have hl := round_lower precision k.factorial (Nat.factorial_pos k)
  have hprod := mul_le_mul_of_nonneg_left hw (show 0 ≤ (k:ℝ)+1 by positivity)
  have hquot := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hw hp')
      (show (0:ℝ) ≤ ((200-k:ℕ):ℝ) by positivity)
  calc
    _ = ((k:ℝ)+1) * (binomialWeight 200 k*(precision:ℝ)) +
        (binomialWeight 200 k*(precision:ℝ))*(2*((3:ℝ)^k-1))/((200-k:ℕ):ℝ) -
        (precision:ℝ)/(k.factorial:ℝ) := by unfold shortMajorant; ring
    _ ≤ (roundedPositive k w:ℝ) - ((precision/k.factorial:ℕ):ℝ) := by
      simp only [roundedPositive,Nat.cast_add,Nat.cast_mul,Nat.cast_one]
      exact sub_le_sub (add_le_add hprod (hquot.trans hu)) hl
    _ ≤ _ := cast_diff_le .. 

private theorem certificate_sum {t : ℕ} (ht : t ≤ 135) :
    (∑ i ∈ range t, shortMajorant (i+1)) * (precision:ℝ) ≤ ((certificate t).2:ℝ) := by
  induction t with
  | zero => simp [certificate]
  | succ t ih =>
    have hs := short_rounded ht
    rw [certificate_succ] at hs
    rw [certificate_succ, sum_range_succ, add_mul]
    simp only [Nat.cast_add]
    exact add_le_add (ih (by omega)) hs

theorem shortMajorant_sum_lt : (∑ i ∈ range 135, shortMajorant (i+1)) < 91812/1000000 := by
  have hs := certificate_sum (t := 135) le_rfl
  have h : ((certificate 135).2:ℝ) * 1000000 < 91812*(precision:ℝ) := by
    exact_mod_cast certificate_lt
  have hp : (0:ℝ) < (precision:ℝ) := by norm_num [precision]
  apply (lt_div_iff₀ (by norm_num : (0:ℝ)<1000000)).2
  apply (mul_lt_mul_iff_left₀ hp).mp
  nlinarith only [h, mul_le_mul_of_nonneg_right hs (by norm_num : (0:ℝ) ≤ 1000000)]

end OMA.Factorial263190

namespace OMA.Factorial263190

open Finset

theorem effective_factorial_error {n : ℕ} (hn : 200 ≤ n) (b c : ℕ → ℝ)
    (hb : ∀ i < n, 0 ≤ b i ∧ b i ≤ 1)
    (hc0 : c 0 = b n)
    (diag : ∑ k ∈ range n, binomialWeight n k * c k = 1)
    (hc : ∀ k, 1 ≤ k → k < n → 0 ≤ c k ∧ c k ≤ (3:ℝ)^k)
    (herr : ∀ k, 1 ≤ k → k ≤ 135 →
      0 ≤ c k - ((k:ℝ)+1)*b (n-k) ∧
      c k - ((k:ℝ)+1)*b (n-k) ≤ 2*((3:ℝ)^k-1)/((n-k:ℕ):ℝ)) :
    |(∑ k ∈ range (n+1), b (n-k) / (k.factorial:ℝ)) - 1| < 1/10 := by
  let ideal (k : ℕ) := b (n-k)/(k.factorial:ℝ)
  let actual (k : ℕ) := if k<n then binomialWeight n k*c k else 0
  let δ (k : ℕ) := ideal k - actual k
  have actual_sum : (∑ k ∈ range (n+1), actual k) = 1 := by
    rw [sum_range_succ]
    simp only [actual, lt_irrefl, if_false, add_zero]
    refine Eq.trans (sum_congr rfl ?_) diag
    intro k hk
    exact if_pos (mem_range.mp hk)
  have zero : δ 0 = 0 := by
    simp [δ, ideal, actual, show 0<n by omega, hc0, binomialWeight]
  have habs : |(∑ k ∈ range (n+1), ideal k)-1| ≤
      ∑ i ∈ range n, |δ (i+1)| := by
    calc
      _ = |∑ k ∈ range (n+1), δ k| := by
        rw [← actual_sum, ← sum_sub_distrib]
      _ ≤ ∑ k ∈ range (n+1), |δ k| := Finset.abs_sum_le_sum_abs _ _
      _ = _ := by rw [sum_range_succ', zero, abs_zero, add_zero]
  have short {k : ℕ} (hk : 1 ≤ k) (hK : k ≤ 135) : |δ k| ≤ shortMajorant k := by
    have hkn : k<n := by omega
    have hB := hb (n-k) (by omega)
    have hW := binomialWeight_antitone (k := k) (by omega : k≤200) hn
    have hW0 := binomialWeight_nonneg n k
    have hW200 := binomialWeight_nonneg 200 k
    have hΔ := herr k hk hK
    have hnum : 0 ≤ 2*((3:ℝ)^k-1) := by
      have h := one_le_pow₀ (show (1:ℝ) ≤ 3 by norm_num) (n := k)
      linarith
    have hden : ((200-k:ℕ):ℝ) ≤ ((n-k:ℕ):ℝ) := by exact_mod_cast Nat.sub_le_sub_right hn k
    have hpos : 0 < ((200-k:ℕ):ℝ) := by exact_mod_cast (show 0 < 200-k by omega)
    have hΔ' := hΔ.2.trans (div_le_div_of_nonneg_left hnum hpos hden)
    let gap := ((k:ℝ)+1)*binomialWeight n k - 1/(k.factorial:ℝ)
    let err := c k - ((k:ℝ)+1)*b (n-k)
    have hgap : 0 ≤ gap := sub_nonneg.mpr (comparisonWeight_le hkn.le)
    have hid : binomialWeight n k*c k-ideal k =
        gap*b (n-k) + binomialWeight n k*err := by
      dsimp only [gap,err,ideal]
      ring
    have hLo : 0 ≤ binomialWeight n k*c k-ideal k := by
      rw [hid]
      exact add_nonneg (mul_nonneg hgap hB.1) (mul_nonneg hW0 hΔ.1)
    have h1 : gap*b (n-k) ≤ ((k:ℝ)+1)*binomialWeight 200 k - 1/(k.factorial:ℝ) := by
      calc
        _ ≤ gap*1 := mul_le_mul_of_nonneg_left hB.2 hgap
        _ ≤ _ := by
          rw [mul_one]
          exact sub_le_sub_right (mul_le_mul_of_nonneg_left hW (by positivity)) _
    have h2 := mul_le_mul hW hΔ' hΔ.1 hW200
    dsimp only [δ,actual]
    rw [if_pos hkn, abs_sub_comm, abs_of_nonneg hLo, hid]
    exact add_le_add h1 h2
  have tail {k : ℕ} (hk : 136 ≤ k) (hkn : k≤n) : |δ k| ≤ tailMajorant k := by
    have hB := hb (n-k) (by omega)
    have hI0 : 0 ≤ ideal k := div_nonneg hB.1 (by positivity)
    have hI1 : ideal k ≤ 1/(k.factorial:ℝ) := div_le_div_of_nonneg_right hB.2 (by positivity)
    have hA : 0 ≤ actual k ∧ actual k ≤ (48:ℝ)^k/((k+1).factorial:ℝ) := by
      by_cases hlt : k<n
      · have hC := hc k (by omega) hlt
        simp only [actual,if_pos hlt]
        refine ⟨mul_nonneg (binomialWeight_nonneg ..) hC.1, ?_⟩
        calc
          _ ≤ ((16:ℝ)^k / ((k+1).factorial:ℝ))*3^k :=
            mul_le_mul (binomialWeight_le hkn) hC.2 hC.1 (by positivity)
          _ = _ := by rw [div_mul_eq_mul_div, ← mul_pow]; norm_num
      · simp only [actual, if_neg hlt, le_refl, true_and]
        positivity
    have hF : (0:ℝ) ≤ 1/(k.factorial:ℝ) := by positivity
    have hT : 0 ≤ (48:ℝ)^k/((k+1).factorial:ℝ) := by positivity
    dsimp only [δ, tailMajorant]
    exact abs_le.mpr ⟨by linarith only [hI0,hA.2,hF], by linarith only [hI1,hA.1,hT]⟩
  have split : (∑ i ∈ range n, |δ (i+1)|) = (∑ i ∈ range 135, |δ (i+1)|) +
      ∑ i ∈ range (n-135), |δ ((135+i)+1)| := by
    simpa only [show 135+(n-135)=n by omega] using
      (sum_range_add (fun i => |δ (i+1)|) 135 (n-135))
  calc
    _ ≤ _ := habs
    _ = _ := split
    _ ≤ (∑ i ∈ range 135, shortMajorant (i+1)) +
        ∑ i ∈ range (n-135), tailMajorant (136+i) := by
      apply add_le_add
      · exact sum_le_sum fun i hi => short (by omega) (by have := mem_range.mp hi; omega)
      · apply sum_le_sum
        intro i hi
        have him := mem_range.mp hi
        rw [show 135+i+1=136+i by omega]
        exact tail (by omega) (by omega)
    _ < _ := by linarith only [shortMajorant_sum_lt, tailMajorant_sum_lt (n-135)]

end OMA.Factorial263190

end

section

namespace OMA.Factorial263190

open Finset

private theorem reciprocal_factorial_tail (m s : ℕ) (hs : 1 ≤ s) :
    ∑ j ∈ range m, (1:ℝ)/((s+j).factorial:ℝ) ≤ 2/(s.factorial:ℝ) := by
  induction m generalizing s with
  | zero => simp; positivity
  | succ m ih =>
    rw [sum_range_succ']
    simp only [Nat.add_zero]
    have shift : (∑ j ∈ range m, (1:ℝ)/((s+(j+1)).factorial:ℝ)) =
        ∑ j ∈ range m, (1:ℝ)/(((s+1)+j).factorial:ℝ) := by
      apply sum_congr rfl
      intro j _
      rw [show s+(j+1)=(s+1)+j by omega]
    rw [shift]
    have h := ih (s+1) (by omega)
    have hdiv : (2:ℝ)/((s+1).factorial:ℝ) ≤ 1/(s.factorial:ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      have hs' : (1:ℝ) ≤ s := by exact_mod_cast hs
      nlinarith only [mul_nonneg (sub_nonneg.mpr hs') (show 0 ≤ (s.factorial:ℝ) by positivity)]
    calc
      _ ≤ 1/(s.factorial:ℝ) + 1/(s.factorial:ℝ) := add_le_add (h.trans hdiv) le_rfl
      _ = _ := by ring

private theorem reciprocal_factorial_sum (m : ℕ) :
    ∑ j ∈ range m, (1:ℝ)/(j.factorial:ℝ) ≤ 3 := by
  cases m with
  | zero => norm_num
  | succ m =>
    rw [sum_range_succ']
    have h := reciprocal_factorial_tail m 1 (by decide)
    simp only [Nat.add_comm 1, Nat.factorial_one, Nat.factorial_zero, Nat.cast_one, div_one] at h ⊢
    linarith

private theorem alternating_factorial_near (n : ℕ) (hn : 4 ≤ n) :
    |(∑ j ∈ range (n+1), (-1:ℝ)^j/(j.factorial:ℝ)) - 3/8| ≤ 1/60 := by
  obtain ⟨m,hm⟩ : ∃ m, n+1=5+m := ⟨n-4,by omega⟩
  rw [hm, sum_range_add]
  have hsmall : (∑ j ∈ range 5, (-1:ℝ)^j/(j.factorial:ℝ)) = 3/8 := by
    norm_num [sum_range_succ, Nat.factorial]
  rw [hsmall, add_sub_cancel_left]
  calc
    _ ≤ _ := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j ∈ range m, (1:ℝ)/((5+j).factorial:ℝ) := by
      apply sum_congr rfl
      intro j _
      rw [abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_nonneg (by positivity : 0 ≤ ((5+j).factorial:ℝ))]
    _ ≤ 2/((5:ℕ).factorial:ℝ) := reciprocal_factorial_tail m 5 (by decide)
    _ = _ := by norm_num [Nat.factorial]

/-- Convolution by the exponential propagates both signs from the finite prefix
and the uniform estimate at each index having bounded predecessors. -/
theorem factorial_positivity_bootstrap (b c : ℕ → ℝ)
    (hc : ∀ n, c n = ∑ j ∈ range (n+1), b (n-j)/(j.factorial:ℝ))
    (hinv : ∀ n, b n = ∑ j ∈ range (n+1), ((-1:ℝ)^j/(j.factorial:ℝ))*c (n-j))
    (hbase : ∀ n, n ≤ 205 → 0 ≤ b n ∧ b n ≤ 1)
    (herror : ∀ n, 200 ≤ n → (∀ i<n, 0 ≤ b i ∧ b i ≤ 1) → |c n-1| ≤ 1/10) :
    ∀ n, 0 ≤ b n ∧ b n ≤ 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hsmall : n ≤ 205
    · exact hbase n hsmall
    have hold (t : ℕ) (ht : t<n) : |c t-1| ≤ 2 := by
      rw [hc, abs_le]
      have lo : 0 ≤ ∑ j ∈ range (t+1), b (t-j)/(j.factorial:ℝ) :=
        sum_nonneg fun j _ => div_nonneg (ih _ (by omega)).1 (by positivity)
      have hi : (∑ j ∈ range (t+1), b (t-j)/(j.factorial:ℝ)) ≤ 3 := by
        calc
          _ ≤ ∑ j ∈ range (t+1), (1:ℝ)/(j.factorial:ℝ) := by
            apply sum_le_sum
            intro j _
            exact div_le_div_of_nonneg_right (ih (t-j) (by omega)).2 (by positivity)
          _ ≤ _ := reciprocal_factorial_sum (t+1)
      constructor <;> linarith
    let a (j : ℕ) : ℝ := (-1:ℝ)^j/(j.factorial:ℝ)
    let e (j : ℕ) : ℝ := a j*(c (n-j)-1)
    have heq : b n - (∑ j ∈ range (n+1), a j) = ∑ j ∈ range (n+1), e j := by
      rw [hinv, ← sum_sub_distrib]
      exact sum_congr rfl fun j _ => by dsimp [a,e]; ring
    have heabs (j : ℕ) : |e j| = (1/(j.factorial:ℝ))*|c (n-j)-1| := by
      dsimp [e,a]
      rw [abs_mul,abs_div,abs_pow,abs_neg,abs_one,one_pow,abs_of_nonneg (by positivity : 0 ≤ (j.factorial:ℝ))]
    have hnew (j : ℕ) (hj : j ∈ range 6) : |c (n-j)-1| ≤ 1/10 := by
      have := mem_range.mp hj
      exact herror (n-j) (by omega) (fun i hi => ih i (by omega))
    have hhead : ∑ j ∈ range 6, |e j| ≤ 3/10 := by
      calc
        _ ≤ ∑ j ∈ range 6, (1/(j.factorial:ℝ))*(1/10) := by
          apply sum_le_sum
          intro j hj
          rw [heabs]
          exact mul_le_mul_of_nonneg_left (hnew j hj) (by positivity)
        _ = (∑ j ∈ range 6, (1:ℝ)/(j.factorial:ℝ))*(1/10) := (sum_mul ..).symm
        _ ≤ _ := by linarith [reciprocal_factorial_sum 6]
    obtain ⟨m,hm⟩ : ∃ m, n+1=6+m := ⟨n-5,by omega⟩
    have htail : ∑ j ∈ range m, |e (6+j)| ≤ 1/100 := by
      calc
        _ ≤ ∑ j ∈ range m, (1/((6+j).factorial:ℝ))*2 := by
          apply sum_le_sum
          intro j _
          rw [heabs]
          exact mul_le_mul_of_nonneg_left (hold _ (by omega)) (by positivity)
        _ = (∑ j ∈ range m, (1:ℝ)/((6+j).factorial:ℝ))*2 := (sum_mul ..).symm
        _ ≤ (2/((6:ℕ).factorial:ℝ))*2 := mul_le_mul_of_nonneg_right
          (reciprocal_factorial_tail m 6 (by decide)) (by norm_num)
        _ ≤ _ := by norm_num [Nat.factorial]
    have htotal : |b n - (∑ j ∈ range (n+1), a j)| ≤ 31/100 := by
      rw [heq]
      apply le_trans (Finset.abs_sum_le_sum_abs _ _)
      rw [hm,sum_range_add]
      linarith
    have hcent := alternating_factorial_near n (by omega)
    change |(∑ j ∈ range (n+1), a j)-3/8| ≤ 1/60 at hcent
    rw [abs_le] at hcent htotal
    constructor <;> linarith

end OMA.Factorial263190

end

section

namespace OMA.Factorial263190

open PowerSeries Finset

/-- The factorial series convolved with its inverse, expressed as real finite sums. -/
theorem invert_forward (b : ℕ → ℝ) (n : ℕ) :
    b n = ∑ j ∈ range (n + 1), ((-1 : ℝ)^j / (j.factorial : ℝ)) *
      (∑ k ∈ range (n-j+1), b (n-j-k) / (k.factorial : ℝ)) := by
  let B : PowerSeries ℝ := PowerSeries.mk b
  have forward (m : ℕ) : coeff m (B * exp ℝ) =
      ∑ k ∈ range (m+1), b (m-k) / (k.factorial : ℝ) := by
    rw [mul_comm B, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp [B, coeff_exp, div_eq_mul_inv, mul_comm]
  have weight (j : ℕ) : coeff j (evalNegHom (exp ℝ)) =
      (-1 : ℝ)^j / (j.factorial : ℝ) := by
    simp [evalNegHom, coeff_rescale, coeff_exp, div_eq_mul_inv]
  have recovery := OMA.R_oeis_a263190_R1.inverse_factorial_convolution B n
  rw [show coeff n B = b n from coeff_mk _ _] at recovery
  simpa only [weight, forward] using recovery

end OMA.Factorial263190

end

section

open Filter Topology Finset PowerSeries

namespace OMA.Factorial263190

/-- The integer prefix gives the base of strong induction. Each later diagonal controls
the forward convolution before the sign of the new coefficient is known. -/
theorem registered_analytic_step_of_prefix
    (initialBounds : ∀ A : PowerSeries ℤ, OMA.S_oeis_a263190.IsGF A →
      ∀ n : ℕ, n ≤ 205 → 0 ≤ coeff n A ∧ coeff n A ≤ (n.factorial : ℤ)^2) :
    OMA.R_oeis_a263190_R1.H3 := by
  intro A hA
  let P := PowerSeries.map (Int.castRingHom ℝ) A
  let b := normalizedCoefficient P
  let c (n : ℕ) := ∑ j ∈ range (n+1), b (n-j) / (j.factorial : ℝ)
  have hb (i : ℕ) : b i = ((coeff i A : ℤ) : ℝ) / (i.factorial : ℝ)^2 := by
    simp [b, normalizedCoefficient, P, coeff_map]
  have hbase (i : ℕ) (hi : i ≤ 205) : 0 ≤ b i ∧ b i ≤ 1 := by
    obtain ⟨lo, hi'⟩ := initialBounds A hA i hi
    rw [hb]
    have hden : (0 : ℝ) < (i.factorial : ℝ)^2 := by positivity
    refine ⟨div_nonneg (by exact_mod_cast lo) hden.le, (div_le_iff₀ hden).mpr ?_⟩
    rw [one_mul]
    exact_mod_cast hi'
  have hP := int_to_real_diagonal A hA
  have hU : coeff 0 (shiftedSeries P) = 1 := (real_diagonal_summands P hP).2.1
  have hclose (n : ℕ) (hn : 200 ≤ n) (prev : ∀ i < n, 0 ≤ b i ∧ b i ≤ 1) :
      |c n - 1| ≤ 1/10 := by
    obtain ⟨bounds, err⟩ := earlier_power_bounds P hU prev
    have hnpos : 0 < n := by omega
    exact (effective_factorial_error hn b (normalizedPower P n) prev
      (normalizedPower_zero hnpos) (normalized_diagonal P hP n hnpos) bounds
      (fun k hk hcut => err k hk (by omega))).le
  have bounded := factorial_positivity_bootstrap b c (fun _ => rfl) (invert_forward b) hbase hclose
  constructor
  · intro n
    have h := (bounded n).1
    rw [hb] at h
    have hn := (le_div_iff₀ (by positivity : (0:ℝ) < (n.factorial:ℝ)^2)).mp h
    rw [zero_mul] at hn
    exact_mod_cast hn
  · have conv := diagonal_implies_forward_limit P hP bounded
    have hfun : normalizedCoefficient P = fun i => ((coeff i A : ℤ) : ℝ) / (i.factorial : ℝ)^2 :=
      funext hb
    rw [hfun] at conv
    exact conv

end OMA.Factorial263190

end

section

open Finset Polynomial

namespace OMA.FactorialPrefix

theorem pack_prefix_mod (x b n : ℕ) :
    (∑ i ∈ range (n+1), monomial i (x/b^i % b)).eval b = x % b^(n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,eval_add,ih,eval_monomial,Nat.mod_pow_succ (k:=n+1)]
    rw [Nat.mul_comm (x / b ^ (n+1) % b)]

end OMA.FactorialPrefix

end

section

namespace OMA.FactorialPrefix

def pack (as : Array Nat) (width : Nat) : Nat → Nat
  | 0 => as[0]!
  | k+1 => pack as width k + (as[k+1]! <<< (width*(k+1)))

def reducePower (modulus : Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => 1 % modulus
  | j+1, base, exponent =>
    let endbit := exponent % 2
    let residue := reducePower modulus j (base*base%modulus) (exponent/2)
    if endbit = 0 then residue else residue*base%modulus

def rhs (n : Nat) := (List.range n).foldl (fun v j => v*(j+1)) 1

def packedValid (as : Array Nat) (n : Nat) : Bool :=
  let width := 32*n+1
  let x := pack as width n
  let modulus := 1 <<< (width*(n+1))
  let v := reducePower modulus 16 x ((n+1)^2)
  (v >>> (width*n) == rhs (n+1)^2) && decide (as[n]! ≤ rhs n^2)

end OMA.FactorialPrefix

end

section

namespace OMA.FactorialPrefix

theorem reducePower_correct (M j b e : ℕ) (h : e < 2^j) :
    reducePower M j b e = b^e % M := by
  induction j generalizing b e with
  | zero =>
    have : e = 0 := by simpa using h
    simp [this, reducePower]
  | succ j ih =>
    have hlt : e/2 < 2^j := by rw [Nat.div_lt_iff_lt_mul (by decide)]; simpa [pow_succ] using h
    have he : e = 2*(e/2) + e%2 := by omega
    rw [reducePower, ih _ _ hlt, ← Nat.pow_mod]
    by_cases hbit : e%2=0
    · rw [if_pos hbit, ← pow_two, ← pow_mul, show 2*(e/2)=e by omega]
    · rw [if_neg hbit, Nat.mod_mul_mod, ← pow_two, ← pow_mul, ← pow_succ,
        show 2*(e/2)+1=e by omega]

theorem rhs_factorial (n : ℕ) : rhs n = n.factorial := by
  have pow (n c : ℕ) :
      (List.range n).foldl (fun v j => v*(j+1)) c = c*n.factorial := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.foldl_append]
      simp [ih, Nat.factorial_succ, Nat.mul_comm, Nat.mul_assoc]
  exact (pow n 1).trans (Nat.one_mul _)

end OMA.FactorialPrefix

end

section

open Finset Polynomial
namespace OMA.FactorialPrefix

noncomputable def modelPoly (as : Array ℕ) (n : ℕ) : ℕ[X] :=
  ∑ i ∈ range (n+1), monomial i as[i]!

theorem model_coeff (as : Array ℕ) (n i : ℕ) (hi : i ≤ n) :
    (modelPoly as n).coeff i = as[i]! := by
  classical
  simp [modelPoly, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial,
    mem_range.mpr (Nat.lt_succ_of_le hi)]

theorem model_eval (as : Array ℕ) (n w : ℕ) :
    (modelPoly as n).eval (2^w) = pack as w n := by
  induction n with
  | zero => simp [modelPoly, pack]
  | succ n ih =>
    have step : modelPoly as (n+1) = modelPoly as n + monomial (n+1) as[n+1]! := by
      simp only [modelPoly, sum_range_succ]
    rw [step, eval_add, ih, eval_monomial, pack, Nat.shiftLeft_eq, pow_mul]

private theorem eval_split (P : ℕ[X]) (b : ℕ) : P.eval b = P.coeff 0 + b*(P.divX.eval b) := by
  conv_lhs => rw [← divX_mul_X_add P, eval_add, eval_mul, eval_X, eval_C]
  ac_rfl

theorem polynomial_digit (P : ℕ[X]) (b d : ℕ) (hb : 0 < b)
    (hs : ∀ j ≤ d, P.coeff j < b) : (P.eval b / b^d) % b = P.coeff d := by
  induction d generalizing P with
  | zero =>
    rw [pow_zero, Nat.div_one, eval_split, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (hs 0 (Nat.zero_le _))]
  | succ d ih =>
    rw [pow_succ', ← Nat.div_div_eq_div_mul]
    have hh : P.eval b / b = P.divX.eval b := by
      rw [eval_split, Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt (hs 0 (Nat.zero_le _)), Nat.zero_add]
    rw [hh]
    exact (ih P.divX (fun j hj => by rw [coeff_divX]; exact hs _ (by omega))).trans coeff_divX

private theorem geom_le (z d : ℕ) :
    (∑ j ∈ range (d+1), z^j) ≤ (z+1)^d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [sum_range_succ', pow_succ]
    simp_rw [pow_succ z]
    rw [← sum_mul]
    have := Nat.mul_le_mul_right z ih
    have hp : 1 ≤ (z+1)^d := Nat.one_le_pow _ _ (by omega)
    simp only [pow_zero]
    simpa only [Nat.mul_add, Nat.mul_one] using Nat.add_le_add this hp

theorem coefficient_bound (P : ℕ[X]) (e M n : ℕ)
    (hP : ∀ j ≤ n, P.coeff j ≤ M^j) :
    ∀ d ≤ n, (P^e).coeff d ≤ (e*M)^d := by
  induction e with
  | zero =>
    intro d _
    cases d <;> simp [Polynomial.coeff_one]
  | succ e ih =>
    intro d hd
    rw [pow_succ, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    calc
      _ ≤ ∑ j ∈ range (d+1), (e^j * M^d) := by
        apply sum_le_sum
        intro j hj
        have h := Nat.le_of_lt_succ (mem_range.mp hj)
        calc
          _ ≤ (e*M)^j * M^(d-j) :=
            Nat.mul_le_mul (ih j (h.trans hd)) (hP _ ((Nat.sub_le _ _).trans hd))
          _ = _ := by rw [mul_pow, mul_assoc, ← pow_add, Nat.add_sub_of_le h]
      _ = (∑ j ∈ range (d+1), e^j)*M^d := (sum_mul ..).symm
      _ ≤ _ := by rw [mul_pow]; exact Nat.mul_le_mul_right _ (geom_le _ _)

end OMA.FactorialPrefix

end

section

open Finset PowerSeries

namespace OMA.FactorialPrefix

/-- Comparing the first possibly differing coefficient in a difference of equal powers.
The geometric-sum argument follows `diagonal_unique` in the project's reduction
`oeis-a113424.R1`, here over the integers and allowing a separate model per index. -/
private theorem coefficient_of_equal_power (A V : PowerSeries ℤ) (n r : ℕ)
    (hr : 0 < r) (hA : constantCoeff A = 1) (hV : constantCoeff V = 1)
    (he : coeff n (A^r) = coeff n (V^r))
    (prev : ∀ i < n, coeff i A = coeff i V) : coeff n A = coeff n V := by
  let U : PowerSeries ℤ := ∑ i ∈ range r, A^i * V^(r-1-i)
  have hU : constantCoeff U = r := by simp [U,hA,hV]
  have identity : (A-V)*U = A^r-V^r := (Commute.all A V).mul_geom_sum₂ r
  have hz : coeff n ((A-V)*U) = 0 := by rw [identity,map_sub,he,sub_self]
  rw [coeff_mul,sum_eq_single_of_mem (n,0) (by simp)] at hz
  · rw [map_sub,coeff_zero_eq_constantCoeff,hU] at hz
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right (by exact_mod_cast hr.ne'))
  · rintro ⟨i,j⟩ hij hne
    have hsum : i+j=n := by simpa using hij
    have hi : i<n := by
      by_contra! h
      exact hne (Prod.ext (by dsimp; omega) (by dsimp; omega))
    simp [prev i hi]

theorem diagonal_prefix_agrees (A : PowerSeries ℤ) (t : ℕ → ℕ) (P : ℕ → Polynomial ℕ) (N : ℕ)
    (hA : ∀ j : ℕ, 1 ≤ j → coeff (j-1) (A^(j^2)) = (j.factorial:ℤ)^2)
    (ht0 : t 0 = 1)
    (hP : ∀ n ≤ N, ∀ i ≤ n, (P n).coeff i = t i)
    (hdiag : ∀ n ≤ N, ((P n)^((n+1)^2)).coeff n = (n+1).factorial^2) :
    ∀ n ≤ N, coeff n A = (t n:ℤ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    let V : PowerSeries ℤ := ((P n).map (Nat.castRingHom ℤ) : Polynomial ℤ)
    have hcoef (i : ℕ) (hi : i≤n) : coeff i V = (t i:ℤ) := by
      simp only [V,Polynomial.coeff_coe,Polynomial.coeff_map,hP n hn i hi]
      rfl
    have hA0 : constantCoeff A = 1 := by
      simpa [coeff_zero_eq_constantCoeff] using hA 1 (by decide)
    have hV0 : constantCoeff V = 1 := by
      simpa [coeff_zero_eq_constantCoeff,ht0] using hcoef 0 (by omega)
    have hd : coeff n (V^((n+1)^2)) = ((n+1).factorial:ℤ)^2 := by
      dsimp only [V]; rw [← Polynomial.coe_pow,Polynomial.coeff_coe,← Polynomial.map_pow,
        Polynomial.coeff_map,hdiag n hn]; simp
    refine (coefficient_of_equal_power A V n ((n+1)^2) (by positivity) hA0 hV0
      ((by simpa using hA (n+1) (by omega) : coeff n (A^((n+1)^2)) = ((n+1).factorial:ℤ)^2).trans hd.symm) ?_).trans (hcoef n le_rfl)
    exact fun i hi => (ih i hi (by omega)).trans (hcoef i hi.le).symm

end OMA.FactorialPrefix

end

section

namespace OMA.FactorialPrefix

def wordValid (x n : Nat) : Bool :=
  let width := 6561
  let modulus := 1 <<< (width*(n+1))
  let v := reducePower modulus 16 (x % modulus) ((n+1)^2)
  (v >>> (width*n) == rhs (n+1)^2) &&
    decide ((x >>> (width*n)) % (1 <<< width) ≤ rhs n^2)

end OMA.FactorialPrefix

end

section

open Finset Polynomial PowerSeries

namespace OMA.FactorialPrefix

private theorem word_bound (x n : ℕ) (h : wordValid x n = true) :
    (x / (2^6561)^n) % (2^6561) ≤ n.factorial^2 := by
  have h' := (Bool.and_eq_true_iff.mp h).2
  simpa only [decide_eq_true_eq, Nat.shiftLeft_eq, Nat.one_mul, Nat.shiftRight_eq_div_pow,
    pow_mul, rhs_factorial] using h'

theorem factorial_prefix_of_word (x : ℕ) (hz : x % (2^6561) = 1)
    (valid : ∀ j ≤ 205, wordValid x j = true)
    (A : PowerSeries ℤ)
    (hA : ∀ j : ℕ, 1 ≤ j → PowerSeries.coeff (j-1) (A^(j^2)) = (j.factorial:ℤ)^2)
    (n : ℕ) (hn : n ≤ 205) :
    0 ≤ PowerSeries.coeff n A ∧ PowerSeries.coeff n A ≤ (n.factorial:ℤ)^2 := by
  let w : ℕ := 6561
  let b : ℕ := 2^w
  let t (i : ℕ) := (x / b^i) % b
  let P (m : ℕ) : ℕ[X] := ∑ i ∈ range (m+1), monomial i (t i)
  have ht : t 0 = 1 := by simpa [t,b,w] using hz
  have hc (m i : ℕ) (hi : i ≤ m) : (P m).coeff i = t i := by
    classical
    simp [P, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial,
      mem_range.mpr (Nat.lt_succ_of_le hi)]
  have hb : 0 < b := Nat.two_pow_pos _
  have diag (m : ℕ) (hm : m ≤ 205) : ((P m)^((m+1)^2)).coeff m = (m+1).factorial^2 := by
    let e := (m+1)^2
    have hp : ∀ i ≤ m, (P m).coeff i ≤ (m^2)^i := by
      intro i hi
      calc
        _ = t i := hc _ _ hi
        _ ≤ i.factorial^2 := word_bound x i (valid i (hi.trans hm))
        _ ≤ (i^i)^2 := Nat.pow_le_pow_left i.factorial_le_pow _
        _ ≤ (m^i)^2 := Nat.pow_le_pow_left (Nat.pow_le_pow_left hi _) _
        _ = (m^2)^i := by rw [← pow_mul, Nat.mul_comm i, pow_mul]
    have limit : e*m^2 ≤ 2^32 := by
      calc
        e*m^2 ≤ (206^2)*(205^2) := Nat.mul_le_mul
          (Nat.pow_le_pow_left (by omega : m+1≤206) _) (Nat.pow_le_pow_left hm _)
        _ ≤ _ := by decide
    have sm : ∀ i ≤ m, ((P m)^e).coeff i < b := by
      intro i hi
      calc
        _ ≤ (e*m^2)^i := coefficient_bound _ _ _ _ hp _ hi
        _ ≤ (2^32)^i := Nat.pow_le_pow_left limit _
        _ = 2^(32*i) := (pow_mul ..).symm
        _ < b := Nat.pow_lt_pow_right (by decide : 1<2) (by dsimp [w]; omega)
    have expr := (Bool.and_eq_true_iff.mp (valid m hm)).1
    change (reducePower (1 <<< (w*(m+1))) 16 (x % (1 <<< (w*(m+1)))) e >>> (w*m) == rhs (m+1)^2) = true at expr
    rw [beq_iff_eq, reducePower_correct _ _ _ _ (by
      calc
        e ≤ 206^2 := Nat.pow_le_pow_left (by omega : m+1≤206) _
        _ < 2^16 := by decide), Nat.shiftLeft_eq, Nat.one_mul,
      Nat.shiftRight_eq_div_pow, rhs_factorial, pow_mul (2:ℕ) w (m+1), pow_mul (2:ℕ) w m] at expr
    change ((x % b^(m+1))^e % b^(m+1)) / b^m = _ at expr
    have heval : (P m).eval b = x % b^(m+1) := pack_prefix_mod x b m
    rw [← heval, pow_succ, Nat.mod_mul_right_div_self] at expr
    have dg := polynomial_digit ((P m)^e) b m hb sm
    rw [eval_pow] at dg
    exact dg.symm.trans expr
  have ident := diagonal_prefix_agrees A t P 205 hA ht (fun m _ i hi => hc m i hi) diag n hn
  rw [ident]
  exact ⟨Int.natCast_nonneg _, by exact_mod_cast word_bound x n (valid n hn)⟩

end OMA.FactorialPrefix

end

section

namespace OMA.FactorialPrefix

/- Shorter version of the proof by @tharunekam (PR #175994): the little-endian base-2^6561 digits
of `prefixWord` are computed one at a time instead of being written out. Digit n is the unique
value that makes the n-th coefficient of the (n+1)^2-th power equal to ((n+1)!)^2, given the lower
digits; `wordValid` below still checks every digit. -/
def wordStep : ℕ → ℕ → ℕ → ℕ
  | 0, _, x => x
  | k + 1, n, x => wordStep k (n + 1) (Nat.add x (Nat.shiftLeft (Nat.div (Nat.sub (Nat.pow (rhs (n + 1)) 2)
      (Nat.shiftRight (reducePower (Nat.shiftLeft 1 (Nat.mul 6561 (n + 1))) 16 x (Nat.pow (n + 1) 2))
        (Nat.mul 6561 n))) (Nat.pow (n + 1) 2)) (Nat.mul 6561 n)))

def prefixWord : Nat := wordStep 205 1 1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem word_zero : prefixWord % (2^6561) = 1 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem wordCells : (List.range' 0 206).all (wordValid prefixWord) = true := by decide +kernel

theorem word_valid (n : Nat) (hn : n ≤ 205) : wordValid prefixWord n = true :=
  List.all_eq_true.mp wordCells n (List.mem_range'.mpr ⟨n, by omega, by omega⟩)

end OMA.FactorialPrefix

end

section

/-- Positivity and convergence of the forward factorial convolution for OEIS A263190. -/
theorem solution : OMA.R_oeis_a263190_R1.H3 :=
  OMA.Factorial263190.registered_analytic_step_of_prefix
    (OMA.FactorialPrefix.factorial_prefix_of_word OMA.FactorialPrefix.prefixWord
      OMA.FactorialPrefix.word_zero OMA.FactorialPrefix.word_valid)

end
end ChildH3

theorem OMA.solution : type_of% @OMA.S_oeis_a263190.main :=
  OMA.R_oeis_a263190_R1.main ChildH1.solution ChildH2.solution ChildH3.solution
