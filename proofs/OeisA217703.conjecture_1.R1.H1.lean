import OMAReductions.R_OeisA217703_conjecture_1_R1

/-! A finite-field criterion for polynomial irreducibility. -/

namespace OMA.SmallFactors
open Polynomial Finset

theorem irreducible_of_product_inverse {K : Type*} [Field K] [Finite K]
    {f : K[X]} (hpos : 0 < f.natDegree) (inv : K[X])
    (h : f ∣ inv * (∏ d ∈ Icc 1 (f.natDegree/2), (X ^ (Nat.card K)^d - X)) - 1) :
    Irreducible f := by
  have hf0 : f ≠ 0 := by
    intro hf
    simp [hf] at hpos
  apply (irreducible_iff_lt_natDegree_lt hf0 (not_isUnit_of_natDegree_pos f hpos)).mpr
  intro g hg hsmall hgf
  have hneq : ¬ IsUnit g := not_isUnit_of_natDegree_pos g (mem_Ioc.mp hsmall).1
  obtain ⟨a, ha, hag⟩ := WfDvdMonoid.exists_irreducible_factor hneq hg.ne_zero
  have hmem : a.natDegree ∈ Icc 1 (f.natDegree/2) :=
    mem_Icc.mpr ⟨ha.natDegree_pos, (natDegree_le_of_dvd hag hg.ne_zero).trans (mem_Ioc.mp hsmall).2⟩
  have habase : a ∣ (X ^ (Nat.card K)^a.natDegree - X) :=
    ha.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp (dvd_refl _)
  have haprod : a ∣ (∏ d ∈ Icc 1 (f.natDegree/2), (X ^ (Nat.card K)^d - X)) :=
    habase.trans (dvd_prod_of_mem _ hmem)
  have hmul := dvd_mul_of_dvd_right haprod inv
  have hdiff := hag.trans (hgf.trans h)
  have hone : a ∣ (1 : K[X]) := by
    simpa only [sub_sub_cancel] using dvd_sub hmul hdiff
  exact ha.not_isUnit (isUnit_iff_dvd_one.mpr hone)

private noncomputable def polyAdd (k : ℕ) : Polynomial ℤ :=
  X + C (2*(k+1:ℤ)*(k+2))

private noncomputable def polyScale (k : ℕ) : Polynomial ℤ := C ((k+1:ℤ)^4)

theorem polyS_monic_degree (n : ℕ) :
    (OeisA217703.polyS n).Monic ∧ (OeisA217703.polyS n).natDegree = n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [OeisA217703.polyS]
  | one => simp [OeisA217703.polyS]
  | more n h0 h1 =>
    let f := polyAdd n * OeisA217703.polyS (n+1)
    let g := polyScale n * OeisA217703.polyS n
    have hcast : ((n : ℤ) + 1) + 1 = n+2 := by omega
    have heq : OeisA217703.polyS (n+2) = f-g := by
      unfold OeisA217703.polyS f g polyAdd polyScale
      dsimp only
      rw [hcast]
    have ha : (polyAdd n).Monic := monic_X_add_C _
    have hma : (polyAdd n).natDegree = 1 := natDegree_X_add_C _
    have hfm : f.Monic := ha.mul h1.1
    have hfdeg : f.natDegree = n+2 := by
      rw [show f = polyAdd n * OeisA217703.polyS (n+1) from rfl,
        natDegree_mul ha.ne_zero h1.1.ne_zero, hma, h1.2]
      omega
    have hgdeg : g.natDegree ≤ n := by
      unfold g polyScale
      exact (natDegree_C_mul_le _ _).trans (le_of_eq h0.2)
    have hlt : g.natDegree < f.natDegree := by omega
    rw [heq]
    exact ⟨hfm.sub_of_left (degree_lt_degree hlt), (natDegree_sub_eq_left_of_natDegree_lt hlt).trans hfdeg⟩

theorem transferMod {p n : ℕ} (hp : p.Prime)
    (h : Irreducible ((OeisA217703.polyS n).map (Int.castRingHom (ZMod p)))) :
    Irreducible ((OeisA217703.polyS n).map (Int.castRingHom ℚ)) := by
  let : Fact p.Prime := ⟨hp⟩
  have hm := (polyS_monic_degree n).1
  exact (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hm.isPrimitive).mp
    (Monic.irreducible_of_irreducible_map _ _ hm h)

end OMA.SmallFactors

namespace OMA.RadixPolynomial
open Polynomial Finset

private noncomputable def decode (b : ℕ) : ℕ → ℕ → ℕ[X]
  | 0, _ => 0
  | n+1, v => C (v%b) + X*decode b n (v/b)

private def digitCheck (b c : ℕ) : ℕ → ℕ → Bool
  | 0, v => decide (v=0)
  | n+1, v => decide (v%b<c) && digitCheck b c n (v/b)

private theorem evalDecode (b n v : ℕ) (hb : 0<b) (hv : v<b^n) :
    (decode b n v).eval b = v := by
  induction n generalizing v with
  | zero =>
    simp only [pow_zero, Nat.lt_one_iff] at hv
    simp [decode, hv]
  | succ n ih =>
    simp only [decode, eval_add, eval_C, eval_mul, eval_X]
    have hdiv : v/b<b^n := (Nat.div_lt_iff_lt_mul hb).mpr (by simpa only [pow_succ] using hv)
    rw [ih _ hdiv]
    exact Nat.mod_add_div _ _

private theorem decode_zero (b n v j : ℕ) (h : n≤j) :
    (decode b n v).coeff j = 0 := by
  induction n generalizing v j with
  | zero => simp [decode]
  | succ n ih =>
    cases j with
    | zero => omega
    | succ j =>
      simp [decode, coeff_add, coeff_X_mul, ih (v/b) j (by omega)]

private theorem digitCheck_sound (b c n v : ℕ) (hb : 0<b) (hc : 0<c)
    (h : digitCheck b c n v=true) :
    v < b^n ∧ ∀ j, (decode b n v).coeff j < c := by
  induction n generalizing v with
  | zero =>
    simp only [digitCheck, decide_eq_true_eq] at h
    simp [h, decode, hc]
  | succ n ih =>
    simp only [digitCheck, Bool.and_eq_true_iff, decide_eq_true_eq] at h
    have hq := ih (v/b) h.2
    refine ⟨by
      rw [pow_succ]
      exact (Nat.div_lt_iff_lt_mul hb).mp hq.1, ?_⟩
    intro j
    cases j with
    | zero => simpa [decode, coeff_add, coeff_X_mul] using h.1
    | succ j => simpa [decode, coeff_add, coeff_X_mul] using hq.2 j

private theorem headEval (b : ℕ) (f : ℕ[X]) :
    f.eval b = b*(f.divX.eval b)+f.coeff 0 := by
  simpa only [eval_add, eval_mul, eval_X, eval_C] using
    congrArg (eval b) (X_mul_divX_add f).symm

private theorem eqOfEval {b : ℕ} (hb : 0<b) (f g : ℕ[X])
    (hf : ∀ i, f.coeff i < b) (hg : ∀ i, g.coeff i < b) (he : f.eval b = g.eval b) : f=g := by
  ext i
  induction i generalizing f g with
  | zero =>
    have h := congrArg (fun n : ℕ => n%b) he
    change f.eval b % b = g.eval b % b at h
    rw [headEval b f, headEval b g, Nat.mul_add_mod_self_left, Nat.mul_add_mod_self_left,
      Nat.mod_eq_of_lt (hf 0), Nat.mod_eq_of_lt (hg 0)] at h
    exact h
  | succ i ih =>
    have h := congrArg (fun n : ℕ => n/b) he
    have htail : f.divX.eval b=g.divX.eval b := by
      change f.eval b / b = g.eval b / b at h
      rw [headEval b f, headEval b g, Nat.mul_add_div hb, Nat.mul_add_div hb, Nat.div_eq_of_lt (hf 0),
        Nat.div_eq_of_lt (hg 0), add_zero, add_zero] at h
      exact h
    rw [← coeff_divX, ← coeff_divX]
    exact ih f.divX g.divX (fun i => by simpa [coeff_divX] using hf (i+1))
      (fun i => by simpa [coeff_divX] using hg (i+1)) htail

private theorem coeffMulBound (n m c d : ℕ) (f g : ℕ[X])
    (hf : ∀ i, f.coeff i ≤ c) (hg : ∀ i, g.coeff i ≤ d)
    (hf0 : ∀ i : ℕ, n ≤ i → f.coeff i = 0) (hg0 : ∀ i : ℕ, m ≤ i → g.coeff i = 0) (k : ℕ) :
    (f*g).coeff k ≤ (n+m)*(c*d) := by
  rw [coeff_mul]
  by_cases hk : k<n+m
  · calc
      _ ≤ ∑ _ij ∈ Finset.HasAntidiagonal.antidiagonal k, c*d :=
        sum_le_sum fun ij _ => Nat.mul_le_mul (hf ij.1) (hg ij.2)
      _ ≤ (n+m)*(c*d) := by
        rw [sum_const, Finset.Nat.card_antidiagonal, nsmul_eq_mul]
        change (k+1)*(c*d) ≤ (n+m)*(c*d)
        exact Nat.mul_le_mul_right _ (by omega)
  · have hsum : (∑ ij ∈ Finset.HasAntidiagonal.antidiagonal k, f.coeff ij.1*g.coeff ij.2) = 0 := by
      apply sum_eq_zero
      intro ij hij
      have h := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
      by_cases hi : n ≤ ij.1
      · rw [hf0 _ hi, zero_mul]
      · rw [hg0 _ (by omega), mul_zero]
    rw [hsum]
    exact Nat.zero_le _

private theorem packedIdentity {b n p a c f q r pad t : ℕ}
    (hb : 0 < b) (hn : 0 < n) (hp : 0 < p)
    (hfit : 2*n*p^2+p+p*16777216 < b)
    (ha : digitCheck b p n a = true)
    (hc : digitCheck b p n c = true)
    (hf : digitCheck b p n f = true)
    (hq : digitCheck b p (n-1) q = true)
    (hr : digitCheck b p n r = true)
    (hpad : digitCheck b (16777216) (2*n-1) pad = true)
    (ht : digitCheck b (16777216) (2*n-1) t = true)
    (heq : a*c+p*pad = (b^n+f)*q+r+p*t) :
    decode b n a * decode b n c + C p * decode b (2*n-1) pad =
      (X^n + decode b n f) * decode b (n-1) q + decode b n r + C p * decode b (2*n-1) t := by
  have hz : 0 < 16777216 := by positivity
  have ea := digitCheck_sound b p n a hb hp ha
  have ec := digitCheck_sound b p n c hb hp hc
  have ef := digitCheck_sound b p n f hb hp hf
  have eq := digitCheck_sound b p (n-1) q hb hp hq
  have er := digitCheck_sound b p n r hb hp hr
  have ep := digitCheck_sound b (16777216) (2*n-1) pad hb hz hpad
  have et := digitCheck_sound b (16777216) (2*n-1) t hb hz ht
  have hfBound (j : ℕ) : (X^n + decode b n f).coeff j ≤ p := by
    rw [coeff_add, coeff_X_pow]
    by_cases hj : j = n
    · subst j
      simpa [decode_zero b n f n le_rfl] using Nat.succ_le_of_lt hp
    · simp [hj, (ef.2 j).le]
  have hfZero (j : ℕ) (hj : n+1 ≤ j) : (X^n + decode b n f).coeff j = 0 := by
    rw [coeff_add, coeff_X_pow, decode_zero b n f j (by omega)]
    simp [show j ≠ n by omega]
  apply eqOfEval hb
  · intro j
    rw [coeff_add, coeff_C_mul]
    have hprod := coeffMulBound n n p p (decode b n a) (decode b n c)
      (fun i => (ea.2 i).le) (fun i => (ec.2 i).le)
      (decode_zero b n a) (decode_zero b n c) j
    calc
      _ ≤ (n+n)*(p*p)+p*(16777216) := Nat.add_le_add hprod (Nat.mul_le_mul_left _ (ep.2 j).le)
      _ ≤ 2*n*p^2+p+p*16777216 := by
        rw [show (n+n)*(p*p)=2*n*p^2 by ring]
        omega
      _ < b := hfit
  · intro j
    rw [coeff_add, coeff_add, coeff_C_mul]
    have hprod := coeffMulBound (n+1) (n-1) p p (X^n + decode b n f) (decode b (n-1) q)
      hfBound (fun i => (eq.2 i).le) hfZero (decode_zero b (n-1) q) j
    calc
      _ ≤ (n+1+(n-1))*(p*p)+p+p*(16777216) :=
        Nat.add_le_add (Nat.add_le_add hprod (er.2 j).le) (Nat.mul_le_mul_left _ (et.2 j).le)
      _ = 2*n*p^2+p+p*16777216 := by rw [show n+1+(n-1) = n+n by omega]; ring
      _ < b := hfit
  · simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X,
      evalDecode b n a hb ea.1, evalDecode b n c hb ec.1, evalDecode b n f hb ef.1,
      evalDecode b (n-1) q hb eq.1, evalDecode b n r hb er.1,
      evalDecode b (2*n-1) pad hb ep.1, evalDecode b (2*n-1) t hb et.1]
    exact heq

private theorem packedMulEval {K : Type*} [CommRing K]
    {b n p a c f q r pad t : ℕ} (g : ℕ[X] →+* K)
    (hb : 0 < b) (hn : 0 < n) (hp : 0 < p) (hfit : 2*n*p^2+p+p*16777216 < b)
    (ha : digitCheck b p n a = true) (hc : digitCheck b p n c = true)
    (hf : digitCheck b p n f = true) (hq : digitCheck b p (n-1) q = true)
    (hr : digitCheck b p n r = true)
    (hpad : digitCheck b (16777216) (2*n-1) pad = true)
    (ht : digitCheck b (16777216) (2*n-1) t = true)
    (heq : a*c+p*pad = (b^n+f)*q+r+p*t)
    (hchar : g (C p) = 0) (hmod : g (X^n + decode b n f) = 0) :
    g (decode b n a) * g (decode b n c) = g (decode b n r) := by
  have h := congrArg g (packedIdentity hb hn hp hfit ha hc hf hq hr hpad ht heq)
  rw [map_add, map_mul, map_mul, hchar, zero_mul, add_zero] at h
  rw [map_add, map_mul, hchar, zero_mul, add_zero, map_add, map_mul, hmod, zero_mul, zero_add] at h
  exact h

end OMA.RadixPolynomial

namespace OMA.CheckedPackedArithmetic

private def radix : ℕ := 18446744073709551616
private def power (n : ℕ) : ℕ := 1 <<< (64*n)

private def fill (n c : ℕ) : ℕ := c*((power n-1)/(radix-1))

private def lowWord (v : ℕ) : ℕ := v &&& (radix-1)

private def normalize (p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, v => (lowWord v)%p + radix*normalize p n (v>>>64)

private def quotient (p n f : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k+1, a =>
    let top := n+k
    let d := (a >>> (64*top))%p
    let low := (a &&& (power top-1)) - ((d*f)<<<(64*k))
    (d<<<(64*k)) + quotient p n f k low

private def mulChecked (p n f pad a b : ℕ) : Option ℕ :=
  let z := a*b+p*pad
  let c := quotient p n f (n-1) z
  let qf := c*(power n+f)
  let residual := z-qf
  let r := normalize p n residual
  let count := 2*n-1
  let t := (residual-r)/p
  let mask := fill count (radix-16777216)
  if t < power count ∧ t &&& mask = 0 ∧ z=qf+r+p*t then some r else none

private def subPacked (p : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | n+1, a, b => (lowWord a+p-lowWord b)%p + radix*subPacked p n (a>>>64) (b>>>64)

private def xPacked (p n f : ℕ) : ℕ := if n=1 then subPacked p n 0 f else radix

private def powChecked (p n f pad a : ℕ) : ℕ → ℕ → Option ℕ
  | 0, _ => some 1
  | fuel+1, e =>
    if e=0 then some 1 else
    if e=1 then some a else do
      let r ← powChecked p n f pad a fuel (e/2)
      let s ← mulChecked p n f pad r r
      if e%2=0 then pure s else mulChecked p n f pad a s

private def productChecked (p n f pad fuel : ℕ) : ℕ → Option (ℕ × ℕ)
  | 0 => some (xPacked p n f, 1)
  | k+1 => do
    let state ← productChecked p n f pad fuel k
    let power ← powChecked p n f pad state.1 fuel p
    let diff := subPacked p n power (xPacked p n f)
    let product ← mulChecked p n f pad diff state.2
    pure (power, product)

private def checkInv (p n f inv : ℕ) : Bool :=
  let pad := fill (2*n-1) (n*p)
  let result := do
    let v ← productChecked p n f pad (p.log2+1) (n/2)
    mulChecked p n f pad v.2 inv
  decide (result = some 1)

open Polynomial OMA.RadixPolynomial

private theorem radix_pos : 0 < radix := by decide

private theorem power_eq (n : ℕ) : power n = radix^n := by
  unfold power
  rw [Nat.shiftLeft_eq, one_mul]
  change 2^(64*n) = (2^64)^n
  rw [pow_mul]

private theorem fill_succ (d n : ℕ) : fill (n+1) d = d + radix*fill n d := by
  have hradix : 2 ≤ radix := by decide
  unfold fill
  rw [power_eq, power_eq, ← Nat.geomSum_eq hradix, ← Nat.geomSum_eq hradix, geom_sum_succ]
  ring

private theorem lowWord_eq (v : ℕ) : lowWord v = v%radix := by
  exact Nat.and_two_pow_sub_one_eq_mod v 64

private theorem andPower_eq (v n : ℕ) : v &&& (power n-1) = v%power n := by
  unfold power
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.and_two_pow_sub_one_eq_mod]

private theorem shiftWord_eq (v : ℕ) : v >>> 64 = v/radix := by
  exact Nat.shiftRight_eq_div_pow v 64

private theorem and_radix_mod (a b : ℕ) :
    (a &&& b)%radix = (a%radix &&& b%radix) := by
  exact Nat.and_mod_two_pow (a := a) (b := b) (n := 64)

private theorem and_radix_div (a b : ℕ) :
    (a &&& b)/radix = (a/radix &&& b/radix) := by
  exact Nat.and_div_two_pow (a := a) (b := b) (n := 64)

private theorem singleLane_bound {x : ℕ} (h : x<radix) (hz : x &&& (radix-16777216)=0) :
    x<16777216 := by
  by_contra! hlarge
  obtain ⟨j,hj,hbit⟩ := Nat.exists_ge_and_testBit_of_ge_two_pow (n := 24) hlarge
  have hj64 : j<64 := by
    by_contra! ha
    have lt : x<2^j := h.trans_le (Nat.pow_le_pow_right (by decide : 0<2) ha)
    have hb := Nat.testBit_lt_two_pow lt
    simp_all
  have hmask : (radix-16777216).testBit j=true := by
    rw [show radix-16777216 = (2^40-1) <<< 24 by decide,
      Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one]
    have small : j-24<40 := by omega
    simp [hj,small]
  have hx : x.testBit j=true := hbit
  have bad := congrArg (fun w : ℕ => w.testBit j) hz
  simp [Nat.testBit_and,hx,hmask] at bad

private theorem guardedDigits {n t : ℕ} (fit : t<power n)
    (zero : t &&& fill n (radix-16777216)=0) :
    digitCheck radix 16777216 n t=true := by
  induction n generalizing t with
  | zero =>
    have ht : t=0 := by
      have hfit : t<1 := fit
      omega
    subst t
    simp [digitCheck]
  | succ n ih =>
    let m := radix-16777216
    have hm : m<radix := by decide
    have decomposition : fill (n+1) m = m+radix*fill n m := fill_succ _ _
    change t &&& fill (n+1) m=0 at zero
    have hmod : (fill (n+1) m)%radix = m := by
      rw [decomposition, Nat.add_comm, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hm]
    have hdiv : (fill (n+1) m)/radix = fill n m := by
      rw [decomposition, Nat.add_comm, Nat.mul_add_div radix_pos, Nat.div_eq_of_lt hm, add_zero]
    have hlow := congrArg (fun word => word%radix) zero
    rw [and_radix_mod, hmod, Nat.zero_mod] at hlow
    have hhead := singleLane_bound (Nat.mod_lt _ radix_pos) hlow
    have hwrapped := congrArg (fun word => word/radix) zero
    rw [and_radix_div, hdiv, Nat.zero_div] at hwrapped
    have hfit : t/radix < power n := by
      apply (Nat.div_lt_iff_lt_mul radix_pos).mpr
      rw [power_eq, ← pow_succ, ← power_eq]
      exact fit
    simp only [digitCheck, Bool.and_eq_true_iff, decide_eq_true_eq]
    exact ⟨hhead, ih hfit hwrapped⟩

private theorem consDigit {b bound n d v : ℕ} (hb : 0 < b)
    (hd : d<b) (hcap : d<bound) (hv : digitCheck b bound n v=true) :
    digitCheck b bound (n+1) (d+b*v)=true := by
  simp only [digitCheck, Bool.and_eq_true_iff, decide_eq_true_eq]
  rw [Nat.add_comm d, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hd,
    Nat.mul_add_div hb, Nat.div_eq_of_lt hd, add_zero]
  exact ⟨hcap,hv⟩

private theorem highDigit {b bound n v d : ℕ} (hb : 0<b)
    (hdb : d<b) (hdc : d<bound) (hv : digitCheck b bound n v=true) :
    digitCheck b bound (n+1) (v+b^n*d)=true := by
  induction n generalizing v with
  | zero =>
    simp only [digitCheck, decide_eq_true_eq] at hv
    subst v
    simpa using consDigit (n := 0) (v := 0) hb hdb hdc (by simp [digitCheck])
  | succ n ih =>
    simp only [digitCheck, Bool.and_eq_true_iff, decide_eq_true_eq] at hv
    have heq : v+b^(n+1)*d = v%b+b*(v/b+b^n*d) := by
      calc
        _ = (v%b+b*(v/b))+b^(n+1)*d := by rw [Nat.mod_add_div]
        _ = _ := by rw [pow_succ]; ring
    rw [heq]
    exact consDigit hb (Nat.mod_lt _ hb) hv.1 (ih hv.2)

private theorem normalize_good {p : ℕ} (hp : 0<p) (hb : p≤radix) (n v : ℕ) :
    digitCheck radix p n (normalize p n v)=true := by
  induction n generalizing v with
  | zero => simp [normalize,digitCheck]
  | succ n ih =>
    unfold normalize
    simp only [lowWord_eq]
    apply consDigit radix_pos ((Nat.mod_lt _ hp).trans_le hb) (Nat.mod_lt _ hp)
    exact ih _

private theorem quotient_good {p : ℕ} (hp : 0<p) (hb : p≤radix) (n f k v : ℕ) :
    digitCheck radix p k (quotient p n f k v)=true := by
  induction k generalizing v with
  | zero => simp [quotient,digitCheck]
  | succ k ih =>
    unfold quotient
    simp only [andPower_eq]
    let d := (v >>> (64*(n+k)))%p
    let low := v%power (n+k) - ((d*f)<<<(64*k))
    change digitCheck radix p (k+1) ((d<<<(64*k))+quotient p n f k low)=true
    have heq : d<<<(64*k) = radix^k*d := by
      rw [Nat.shiftLeft_eq, mul_comm]
      change 2^(64*k)*d=(2^64)^k*d
      rw [pow_mul]
    rw [heq, add_comm (radix^k*d) (quotient p n f k low)]
    exact highDigit radix_pos ((Nat.mod_lt _ hp).trans_le hb) (Nat.mod_lt _ hp) (ih _)

private theorem mulSpec {K : Type*} [CommRing K]
    (g : ℕ[X] →+* K) {p n f pad a b r : ℕ}
    (hn : 0<n) (hp : 0<p) (hfit : 2*n*p^2+p+p*16777216 < radix)
    (hf : digitCheck radix p n f=true) (hpad : digitCheck radix (16777216) (2*n-1) pad=true)
    (ha : digitCheck radix p n a=true) (hb : digitCheck radix p n b=true)
    (hchar : g (C p)=0) (hpoly : g (X^n+decode radix n f)=0)
    (h : mulChecked p n f pad a b = some r) :
    digitCheck radix p n r=true ∧ g (decode radix n a)*g (decode radix n b)=g (decode radix n r) := by
  let z := a*b+p*pad
  let q := quotient p n f (n-1) z
  let qf := q*(power n+f)
  let rem := z-qf
  let rr := normalize p n rem
  let tt := (rem-rr)/p
  change (if tt < power (2*n-1) ∧ tt &&& fill (2*n-1) (radix-16777216)=0 ∧
    z=qf+rr+p*tt then some rr else none)=some r at h
  have hbnd : p≤radix := by omega
  split at h
  · rename_i hok
    have hr := Option.some.inj h
    subst r
    have hrr : digitCheck radix p n rr=true := normalize_good hp hbnd _ _
    have hqq : digitCheck radix p (n-1) q=true := quotient_good hp hbnd _ _ _ _
    have htt : digitCheck radix 16777216 (2*n-1) tt=true := guardedDigits hok.1 hok.2.1
    have he : a*b+p*pad = (radix^n+f)*q+rr+p*tt := by
      simpa only [qf, power_eq, mul_comm q (radix^n+f)] using hok.2.2
    exact ⟨hrr, packedMulEval g radix_pos hn hp hfit ha hb hf hqq hrr hpad htt he hchar hpoly⟩
  · contradiction

private theorem decodeHead {b n d v : ℕ} (hb : 0<b) (hd : d<b) :
    decode b (n+1) (d+b*v) = C d + X*decode b n v := by
  rw [Nat.add_comm d, decode, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hd,
    Nat.mul_add_div hb, Nat.div_eq_of_lt hd, add_zero]

private theorem decodeZero (n : ℕ) : decode radix n 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [decode, ih]

private theorem decodeOne (n : ℕ) :
    decode radix (n+1) 1 = 1 := by
  have hh : 1 < radix := by decide
  simpa [decodeZero] using decodeHead (n := n) (v := 0) radix_pos hh

private theorem decodeX (n : ℕ) : decode radix (n+2) radix = X := by
  have hh : (0 : ℕ) < radix := radix_pos
  simpa [decodeOne] using decodeHead (n := n+1) (v := 1) radix_pos hh

private theorem zeroGood {p : ℕ} (hp : 0<p) (n : ℕ) :
    digitCheck radix p n 0=true := by
  induction n with
  | zero => simp [digitCheck]
  | succ n ih => simp [digitCheck, hp, ih]

private theorem oneGood {p n : ℕ} (hp : 1<p) (hn : 0<n) :
    digitCheck radix p n 1=true := by
  rcases n with _ | n
  · omega
  · have h : 1 < radix := by decide
    simpa using consDigit (n := n) (v := 0) radix_pos h hp (zeroGood (by omega) n)

private theorem xGood {p : ℕ} (hp : 1<p) (n : ℕ) :
    digitCheck radix p (n+2) radix=true := by
  simpa using consDigit (v := 1) (d := 0) radix_pos radix_pos
    (show 0<p by omega) (oneGood hp (show 0<n+1 by omega))

private theorem natVal {K : Type*} [CommRing K] (g : ℕ[X] →+* K) (a : ℕ) :
    g (C a) = (a:K) := by
  have h : (C a : ℕ[X]) = (a : ℕ[X]) := C_eq_natCast (R := ℕ) a
  rw [h, map_natCast]

private theorem natMod {K : Type*} [CommRing K] (g : ℕ[X] →+* K) {p : ℕ}
    (hp : g (C p)=0) (a : ℕ) : ((a%p:ℕ):K)=(a:K) := by
  have hp' := hp
  rw [natVal] at hp'
  have h := congrArg (fun n : ℕ => (n:K)) (Nat.mod_add_div a p)
  push_cast at h
  simpa [hp'] using h

private theorem subSpec {K : Type*} [CommRing K] (g : ℕ[X] →+* K) {p n a b : ℕ}
    (hp : 0<p) (hpb : p≤radix) (hchar : g (C p)=0)
    (ha : digitCheck radix p n a=true) (hb : digitCheck radix p n b=true) :
    digitCheck radix p n (subPacked p n a b)=true ∧
      g (decode radix n (subPacked p n a b)) = g (decode radix n a) - g (decode radix n b) := by
  induction n generalizing a b with
  | zero => simp [decode,subPacked,digitCheck]
  | succ n ih =>
    simp only [digitCheck, Bool.and_eq_true_iff, decide_eq_true_eq] at ha hb
    let d := (a%radix+p-b%radix)%p
    have hsub : b%radix≤a%radix+p := by omega
    have hd : d<radix := (Nat.mod_lt _ hp).trans_le hpb
    have hdC : g (C d) = g (C (a%radix))-g (C (b%radix)) := by
      simp only [natVal, d, natMod g hchar, Nat.cast_sub hsub, Nat.cast_add]
      have hc := hchar
      rw [natVal] at hc
      rw [hc, add_zero]
    obtain ⟨ht,hs⟩ := ih ha.2 hb.2
    simp only [subPacked, lowWord_eq, shiftWord_eq]
    change digitCheck radix p (n+1) (d+radix*subPacked p n (a/radix) (b/radix))=true ∧ _
    refine ⟨consDigit radix_pos hd (Nat.mod_lt _ hp) ht, ?_⟩
    change g (decode radix (n+1) (d+radix*subPacked p n (a/radix) (b/radix))) =
      g (decode radix (n+1) a)-g (decode radix (n+1) b)
    rw [decodeHead radix_pos hd, map_add, map_mul, hs, hdC]
    simp only [decode, map_add, map_mul]
    ring

private theorem xSpec {K : Type*} [CommRing K] (g : ℕ[X] →+* K) {p n f : ℕ}
    (hp : 1<p) (hpb : p≤radix) (hn : 0<n) (hchar : g (C p)=0)
    (hmod : g (X^n+decode radix n f)=0)
    (hf : digitCheck radix p n f=true) :
    digitCheck radix p n (xPacked p n f)=true ∧ g (decode radix n (xPacked p n f)) = g X := by
  rcases n with _ | n
  · omega
  rcases n with _ | n
  · change digitCheck radix p 1 (subPacked p 1 0 f)=true ∧ _
    obtain ⟨hv,he⟩ := subSpec g (by omega) hpb hchar (zeroGood (by omega) 1) hf
    refine ⟨hv, ?_⟩
    change g (decode radix 1 (subPacked p 1 0 f)) = g X
    rw [he, decodeZero, map_zero, zero_sub]
    change g (X^1+decode radix 1 f)=0 at hmod
    simp only [pow_one, map_add] at hmod
    linear_combination -hmod
  · have hn1 : n+2 ≠ 1 := by omega
    simpa [xPacked, hn1, decodeX] using xGood hp n

private theorem bindSome {A B : Type*} {o : Option A} {f : A → Option B} {r : B}
    (h : o.bind f=some r) : ∃ a, o=some a ∧ f a=some r := by
  cases o with
  | none => simp at h
  | some a => exact ⟨a,rfl,h⟩

private theorem powSpec {K : Type*} [CommRing K]
    (g : ℕ[X] →+* K) {p n f pad : ℕ}
    (hn : 0<n) (hp : 1<p) (hfit : 2*n*p^2+p+p*16777216<radix)
    (hf : digitCheck radix p n f=true)
    (hpad : digitCheck radix (16777216) (2*n-1) pad=true)
    (hchar : g (C p)=0) (hpoly : g (X^n+decode radix n f)=0)
    (fuel e a r : ℕ) (he : e<2^fuel)
    (ha : digitCheck radix p n a=true) (h : powChecked p n f pad a fuel e=some r) :
    digitCheck radix p n r=true ∧ g (decode radix n r) = g (decode radix n a)^e := by
  have hone : g (decode radix n 1)=1 := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
    rw [decodeOne, map_one]
  induction fuel generalizing e a r with
  | zero =>
    have he0 : e=0 := by simpa using he
    have hr : r=1 := by simpa [powChecked, eq_comm] using h
    simp [hr, he0, hone, oneGood hp hn]
  | succ k ih =>
    by_cases he0 : e=0
    · have hr : r=1 := by simpa [powChecked, he0, eq_comm] using h
      simp [hr, he0, hone, oneGood hp hn]
    by_cases he1 : e=1
    · have hr : r=a := by simpa [powChecked, he0, he1, eq_comm] using h
      simp [hr, he1, ha]
    simp only [powChecked, if_neg he0, if_neg he1] at h
    obtain ⟨v,hv,hm⟩ := bindSome h
    obtain ⟨q,hq,hr⟩ := bindSome hm
    have hdiv : e/2<2^k := by rw [pow_succ] at he; omega
    obtain ⟨hvg,hve⟩ := ih _ _ _ hdiv ha hv
    obtain ⟨hqg,hqe⟩ := mulSpec g hn (by omega) hfit hf hpad hvg hvg hchar hpoly hq
    have hbase : g (decode radix n q) = g (decode radix n a)^(2*(e/2)) := by
      rw [← hqe, hve, mul_comm 2, pow_mul, pow_two]
    by_cases hmod : e%2=0
    · rw [if_pos hmod] at hr
      have hqr := Option.some.inj hr
      subst r
      exact ⟨hqg, by rw [hbase, show 2*(e/2)=e by omega]⟩
    · rw [if_neg hmod] at hr
      obtain ⟨hgood,hvalue⟩ := mulSpec g hn (by omega) hfit hf hpad ha hqg hchar hpoly hr
      refine ⟨hgood, ?_⟩
      rw [← hvalue, hbase, ← pow_succ', show 2*(e/2)+1=e by omega]

private theorem productSpec {K : Type*} [CommRing K]
    (g : ℕ[X] →+* K) {p n f pad fuel : ℕ}
    (hn : 0<n) (hp : 1<p) (hfit : 2*n*p^2+p+p*16777216 < radix)
    (hf : digitCheck radix p n f=true) (hpad : digitCheck radix (16777216) (2*n-1) pad=true)
    (hchar : g (C p)=0) (hpoly : g (X^n+decode radix n f)=0)
    (hpower : p<2^fuel) (steps a b : ℕ) (h : productChecked p n f pad fuel steps=some (a,b)) :
    digitCheck radix p n a=true ∧ digitCheck radix p n b=true ∧
      g (decode radix n a) = (g X)^(p^steps) ∧
      g (decode radix n b) = ∏ d ∈ Finset.Icc 1 steps, ((g X)^(p^d) - g X) := by
  have xok := xSpec g hp (by omega) hn hchar hpoly hf
  have hone : g (decode radix n 1)=1 := by
    obtain ⟨u, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
    rw [decodeOne, map_one]
  induction steps generalizing a b with
  | zero =>
    change some (xPacked p n f, 1)=some (a,b) at h
    have he := Option.some.inj h
    have ha : xPacked p n f=a := congrArg Prod.fst he
    have hb : (1:ℕ)=b := congrArg Prod.snd he
    subst a
    subst b
    simp [xok.1, xok.2, oneGood hp hn, hone]
  | succ steps ih =>
    simp only [productChecked] at h
    obtain ⟨state,hprev,hstep⟩ := bindSome h
    obtain ⟨x,hx,hacc⟩ := bindSome hstep
    obtain ⟨y,hy,hpair⟩ := bindSome hacc
    have he : (x,y)=(a,b) := Option.some.inj hpair
    have ha : x=a := congrArg Prod.fst he
    have hb : y=b := congrArg Prod.snd he
    subst a
    subst b
    obtain ⟨hprevX,hprevP,hevalX,hevalP⟩ := ih _ _ hprev
    obtain ⟨hnewX,heval⟩ := powSpec g hn hp hfit hf hpad hchar hpoly _ _ _ _ hpower hprevX hx
    have hpow : g (decode radix n x) = (g X)^(p^(steps+1)) := by
      rw [heval, hevalX, ← pow_mul, ← pow_succ]
    obtain ⟨hdiff,hde⟩ := subSpec g (by omega) (by omega) hchar hnewX xok.1
    obtain ⟨hfinal,hefinal⟩ := mulSpec g hn (by omega) hfit hf hpad hdiff hprevP hchar hpoly hy
    refine ⟨hnewX, hfinal, hpow, ?_⟩
    rw [← hefinal, hde, xok.2, hpow, hevalP, Finset.prod_Icc_succ_top (by omega)]
    exact mul_comm _ _

private theorem checkedInverse {K : Type*} [CommRing K]
    (g : ℕ[X] →+* K) {p n f inv : ℕ}
    (hn : 0<n) (hp : 1<p) (hfit : 2*n*p^2+p+p*16777216 < radix)
    (hf : digitCheck radix p n f=true)
    (hpad : digitCheck radix (16777216) (2*n-1) (fill (2*n-1) (n*p))=true)
    (hinv : digitCheck radix p n inv=true)
    (hchar : g (C p)=0) (hpoly : g (X^n+decode radix n f)=0)
    (h : checkInv p n f inv=true) :
    g (decode radix n inv) * (∏ d ∈ Finset.Icc 1 (n/2), ((g X)^(p^d) - g X)) = 1 := by
  simp only [checkInv, decide_eq_true_eq] at h
  obtain ⟨v,hchain,hend⟩ := bindSome h
  have hpower : p < 2^(p.log2+1) := (Nat.log2_lt (by omega : p≠0)).mp (Nat.lt_succ_self _)
  obtain ⟨_,hv,_,hvalue⟩ := productSpec g hn hp hfit hf hpad hchar hpoly hpower _ _ _ hchain
  obtain ⟨_,he⟩ := mulSpec g hn (by omega) hfit hf hpad hv hinv hchar hpoly hend
  have hone : g (decode radix n 1)=1 := by
    obtain ⟨u, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n≠0)
    rw [decodeOne,map_one]
  rw [hvalue,hone] at he
  simpa only [mul_comm] using he

end OMA.CheckedPackedArithmetic

namespace OMA.CoefficientRows
open Polynomial

private def addVec (p : ℕ) (a b : List ℕ) : List ℕ :=
  List.zipWith (fun x y => (x+y)%p) a b

private def subVec (p : ℕ) (a b : List ℕ) : List ℕ :=
  List.zipWith (fun x y => (x+p-(y%p))%p) a b

private def scaleVec (p c : ℕ) (a : List ℕ) : List ℕ :=
  a.map (fun x => (x*c)%p)

section Soundness
variable {R : Type*} [CommRing R] {p : ℕ}

private def evalVec (x : R) : List ℕ → R
  | [] => 0
  | a::as => (a:R) + x*evalVec x as

private theorem castMod (hp : (p:R)=0) (a : ℕ) : ((a%p:ℕ):R) = a := by
  have h := congrArg (fun v : ℕ => (v:R)) (Nat.mod_add_div a p)
  push_cast at h
  simpa [hp] using h

private theorem castSubMod (hp : (p:R)=0) (hp' : 0<p) (a b : ℕ) :
    (((a+p-(b%p))%p:ℕ):R) = (a:R)-b := by
  have hmod := Nat.mod_lt b hp'
  rw [castMod hp, Nat.cast_sub (by omega : b%p ≤ a+p), Nat.cast_add, hp, add_zero, castMod hp]

private theorem evalZero (x : R) (n : ℕ) :
    evalVec x (List.replicate n 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, evalVec, ih]
    simp

private theorem evalAppend (x : R) (a b : List ℕ) :
    evalVec x (a++b) = evalVec x a + x^a.length * evalVec x b := by
  induction a with
  | nil => simp [evalVec]
  | cons h t ih =>
    simp only [List.cons_append, evalVec, List.length_cons, pow_succ, ih]
    ring

private theorem evalScale (hp : (p:R)=0) (x : R) (a : List ℕ) (c : ℕ) :
    evalVec x (scaleVec p c a) = (c:R)*evalVec x a := by
  induction a with
  | nil => simp [evalVec, scaleVec]
  | cons h t ih =>
    simp only [scaleVec, List.map_cons, evalVec, castMod hp, Nat.cast_mul] at ih ⊢
    rw [ih]
    ring

private theorem evalAdd (hp : (p:R)=0) (x : R) (a b : List ℕ) (h : a.length=b.length) :
    evalVec x (addVec p a b) = evalVec x a + evalVec x b := by
  induction a generalizing b with
  | nil => cases b <;> simp_all [addVec, evalVec]
  | cons hd tl ih =>
    cases b with
    | nil => simp at h
    | cons he tt =>
      simp only [List.length_cons, Nat.succ.injEq] at h
      simp only [addVec, List.zipWith_cons_cons, evalVec, castMod hp, Nat.cast_add]
      have hi := ih tt h
      unfold addVec at hi
      rw [hi]
      ring

private theorem evalSub (hp : (p:R)=0) (hp' : 0<p) (x : R) (a b : List ℕ)
    (h : a.length=b.length) :
    evalVec x (subVec p a b) = evalVec x a - evalVec x b := by
  induction a generalizing b with
  | nil => cases b <;> simp_all [subVec, evalVec]
  | cons hd tl ih =>
    cases b with
    | nil => simp at h
    | cons he tt =>
      simp only [List.length_cons, Nat.succ.injEq] at h
      simp only [subVec, List.zipWith_cons_cons, evalVec, castSubMod hp hp']
      have hi := ih tt h
      unfold subVec at hi
      rw [hi]
      ring

end Soundness

private def rowStep (p k : ℕ) (a b : List ℕ) : List ℕ :=
  let plus := addVec p (0::b) (scaleVec p (2*(k+1)*(k+2)) b ++ [0])
  let minus := scaleVec p ((k+1)^4) a ++ [0,0]
  subVec p plus minus

private def rowPair (p : ℕ) : ℕ → List ℕ × List ℕ
  | 0 => ([1], [0,1])
  | k+1 =>
    let prior := rowPair p k
    (prior.2, rowStep p k prior.1 prior.2)

private theorem subSmall {p : ℕ} (hp : 0<p) (a b : List ℕ) :
    ∀ t ∈ subVec p a b, t < p := by
  induction a generalizing b with
  | nil => simp [subVec]
  | cons h t ih =>
    cases b with
    | nil => simp [subVec]
    | cons e s =>
      intro z hz
      simp only [subVec, List.zipWith_cons_cons, List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact Nat.mod_lt _ hp
      · exact ih _ _ hz

private theorem polyChar (p : ℕ) : (p : (ZMod p)[X]) = 0 := by
  rw [← C_eq_natCast, ZMod.natCast_self, C_0]

private theorem stepLen (p k : ℕ) (a b : List ℕ) (ha : a.length=k+1) (hb : b.length=k+2) :
    (rowStep p k a b).length=k+3 := by
  simp [rowStep, subVec, addVec, scaleVec, List.length_zipWith, ha, hb]

private theorem stepEval {p : ℕ} (hp : 0<p) (k : ℕ) (a b : List ℕ)
    (ha : a.length=k+1) (hb : b.length=k+2) :
    evalVec (X : (ZMod p)[X]) (rowStep p k a b) =
      (X + ((2*(k+1)*(k+2) : ℕ) : (ZMod p)[X])) * evalVec X b -
        (((k+1)^4:ℕ) : (ZMod p)[X]) * evalVec X a := by
  let x : (ZMod p)[X] := X
  let c := 2*(k+1)*(k+2)
  let d := (k+1)^4
  have hplus : (0::b).length = (scaleVec p c b ++ [0]).length := by simp [scaleVec]
  have hsub : (addVec p (0::b) (scaleVec p c b ++ [0])).length =
      (scaleVec p d a ++ [0,0]).length := by
    simp [addVec, scaleVec, List.length_zipWith, ha, hb]
  change evalVec x (subVec p (addVec p (0::b) (scaleVec p c b ++[0])) (scaleVec p d a ++[0,0])) = _
  rw [evalSub (polyChar p) hp _ _ _ hsub, evalAdd (polyChar p) _ _ _ hplus,
    evalAppend, evalAppend, evalScale (polyChar p), evalScale (polyChar p)]
  simp only [evalVec, Nat.cast_zero, mul_zero, add_zero, zero_add]
  change x*evalVec x b + (c : (ZMod p)[X])*evalVec x b - (d : (ZMod p)[X])*evalVec x a =
    (x + (c : (ZMod p)[X]))*evalVec x b - (d : (ZMod p)[X])*evalVec x a
  rw [add_mul]

private theorem rowSpec {p : ℕ} (hp : 1<p) (k : ℕ) :
    (rowPair p k).1.length=k+1 ∧ (rowPair p k).2.length=k+2 ∧
      (∀ t ∈ (rowPair p k).1, t<p) ∧ (∀ t ∈ (rowPair p k).2, t<p) ∧
      evalVec (X : (ZMod p)[X]) (rowPair p k).1 = (OeisA217703.polyS k).map (Int.castRingHom (ZMod p)) ∧
      evalVec (X : (ZMod p)[X]) (rowPair p k).2 = (OeisA217703.polyS (k+1)).map (Int.castRingHom (ZMod p)) := by
  induction k with
  | zero =>
    simp [rowPair, evalVec, OeisA217703.polyS, hp, show 0<p by omega]
  | succ k ih =>
    obtain ⟨h₀,h₁,hsmall₀,hsmall₁,he₀,he₁⟩ := ih
    let a := (rowPair p k).1
    let b := (rowPair p k).2
    change b.length=k+1+1 ∧ (rowStep p k a b).length=k+1+2 ∧
      (∀ t ∈ b, t<p) ∧ (∀ t ∈ rowStep p k a b, t<p) ∧
      evalVec (X : (ZMod p)[X]) b = (OeisA217703.polyS (k+1)).map _ ∧ _
    refine ⟨h₁, stepLen p k a b h₀ h₁, hsmall₁, subSmall (by omega : 0<p) _ _, he₁, ?_⟩
    change evalVec (X : (ZMod p)[X]) (rowStep p k a b) = _
    rw [stepEval (by omega : 0<p) k a b h₀ h₁]
    change (X + ((2*(k+1)*(k+2) : ℕ) : (ZMod p)[X])) *
       evalVec (X : (ZMod p)[X]) (rowPair p k).2 -
      (((k+1)^4:ℕ):(ZMod p)[X]) * evalVec (X : (ZMod p)[X]) (rowPair p k).1 = _
    rw [he₀,he₁]
    rw [show (k+1)+1 = k+2 by omega, OeisA217703.polyS]
    have hc : ((2*(k+1)*(k+2):ℕ):ℤ) = 2*((k:ℤ)+1)*(((k:ℤ)+1)+1) := by
      push_cast <;> ring
    have hd : (((k+1)^4:ℕ):ℤ) = ((k:ℤ)+1)^4 := by push_cast <;> rfl
    simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_add, Polynomial.map_X,
      ← hc, ← hd, C_eq_natCast, Polynomial.map_natCast]

end OMA.CoefficientRows

namespace OMA.PrimeCertificate

def primeTest (q : ℕ) : Bool :=
  if q ≤ 56 then decide q.Prime else decide (q < 3249 ∧ q.Coprime (Nat.factorial 56))

theorem primeTest_sound {q : ℕ} (h : primeTest q = true) : q.Prime := by
  unfold primeTest at h
  split at h
  · exact of_decide_eq_true h
  · rename_i hsmall
    obtain ⟨hu, hc⟩ := of_decide_eq_true h
    by_contra hprime
    let p := q.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hs : p^2 ≤ q := Nat.minFac_sq_le_self (by omega) hprime
    have hlim : p ≤ 56 := by
      by_contra! hgt
      have hn : (57 : ℕ)^2 ≤ p^2 := Nat.pow_le_pow_left (by omega) 2
      omega
    have hcommon : p ∣ Nat.gcd q (Nat.factorial 56) :=
      Nat.dvd_gcd (Nat.minFac_dvd _) (Nat.dvd_factorial hp.pos hlim)
    have hg : Nat.gcd q (Nat.factorial 56) = 1 := hc
    rw [hg] at hcommon
    have := hp.two_le
    have := Nat.dvd_one.mp hcommon
    omega

end OMA.PrimeCertificate

namespace OMA.PolynomialCertificate
open Polynomial Finset
open OMA.SmallFactors OMA.RadixPolynomial OMA.CheckedPackedArithmetic OMA.CoefficientRows

private def packList : List ℕ → ℕ
  | [] => 0
  | a::as => a+radix*packList as

private abbrev checkCoefficients (p n f : ℕ) : Prop :=
  packList (rowPair p (n-1)).2 = power n + f

private theorem decodedSmall (b n v : ℕ) (hb : 0<b) (j : ℕ) :
    (decode b n v).coeff j < b := by
  induction n generalizing v j with
  | zero => simp [decode,hb]
  | succ n ih =>
    cases j with
    | zero => simpa [decode,coeff_add,coeff_X_mul] using Nat.mod_lt v hb
    | succ j => simpa [decode,coeff_add,coeff_X_mul] using ih (v/b) j

private theorem topDecode (n f : ℕ) (hf : f < radix^n) :
    decode radix (n+1) (power n+f) = X^n + decode radix n f := by
  have h2 : 2 ≤ radix := by decide
  have hsum : power n+f < radix^(n+1) := by
    rw [power_eq, pow_succ]
    have hle := Nat.mul_le_mul_left (radix^n) h2
    omega
  apply eqOfEval radix_pos
  · exact decodedSmall _ _ _ radix_pos
  · intro j
    by_cases hj : j=n
    · subst j
      simp [coeff_add, coeff_X_pow, decode_zero radix n f n le_rfl, show 1<radix by decide]
    · simpa [coeff_add, coeff_X_pow, hj] using decodedSmall radix n f radix_pos j
  · rw [evalDecode _ _ _ radix_pos hsum, eval_add, eval_pow, eval_X,
      evalDecode _ _ _ radix_pos hf, power_eq]

private theorem listDecode (p : ℕ) (as : List ℕ) (h : ∀ a ∈ as, a<radix) :
    (decode radix as.length (packList as)).map (Nat.castRingHom (ZMod p)) =
      evalVec (X : (ZMod p)[X]) as := by
  induction as with
  | nil => simp [decode, packList, evalVec]
  | cons a as ih =>
    have h1 := h a (by simp)
    have ht : ∀ b ∈ as, b < radix := fun b hb => h b (by simp [hb])
    simp only [List.length_cons, packList, decodeHead radix_pos h1, Polynomial.map_add,
      Polynomial.map_mul, Polynomial.map_X, Polynomial.map_C, ih ht, evalVec,
      Nat.coe_castRingHom, C_eq_natCast]

private theorem coefficientSound {p n f : ℕ} (hp : 1<p) (hn : 0<n)
    (hfit : 2*n*p^2+p+p*16777216<radix)
    (hf : digitCheck radix p n f=true) (hc : checkCoefficients p n f) :
    (X^n+decode radix n f).map (Nat.castRingHom (ZMod p)) =
      (OeisA217703.polyS n).map (Int.castRingHom (ZMod p)) := by
  let a := (rowPair p (n-1)).2
  have hrows := rowSpec hp (n-1)
  have hal : a.length=n+1 := by
    change (rowPair p (n-1)).2.length=n+1
    rw [hrows.2.1]
    omega
  have hac : ∀ j ∈ a, j<radix := by
    intro j hj
    exact (hrows.2.2.2.1 j hj).trans_le (by omega)
  change packList a = power n+f at hc
  have hd := listDecode p a hac
  rw [hal,hc,topDecode n f (digitCheck_sound radix p n f radix_pos (by omega) hf).1] at hd
  rw [hd]
  have hh := hrows.2.2.2.2.2
  rw [show n-1+1=n by omega] at hh
  exact hh

private theorem certificate {p n f inv : ℕ}
    (h : p.Prime ∧ 0<n ∧ 2*n*p^2+p+p*16777216<radix ∧
      digitCheck radix p n f=true ∧
      digitCheck radix (16777216) (2*n-1) (fill (2*n-1) (n*p))=true ∧
      digitCheck radix p n inv=true ∧ checkCoefficients p n f ∧ checkInv p n f inv=true) :
    Irreducible ((OeisA217703.polyS n).map (Int.castRingHom ℚ)) := by
  obtain ⟨hp,hn,hfit,hf,hpad,hi,hc,hnum⟩ := h
  let : Fact p.Prime := ⟨hp⟩
  let F := (OeisA217703.polyS n).map (Int.castRingHom (ZMod p))
  let I : Ideal (ZMod p)[X] := Ideal.span {F}
  let q := Ideal.Quotient.mk I
  let m := Polynomial.mapRingHom (Nat.castRingHom (ZMod p))
  let g := q.comp m
  have hF0 : q F = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  have hgF : g (X^n+decode radix n f)=0 := by
    change q ((X^n+decode radix n f).map (Nat.castRingHom (ZMod p)))=0
    rw [coefficientSound hp.one_lt hn hfit hf hc]
    exact hF0
  have hchar : g (C p)=0 := by
    change q ((C p).map (Nat.castRingHom (ZMod p)))=0
    rw [Polynomial.map_C]
    change q (C (p:ZMod p))=0
    rw [ZMod.natCast_self, C_0, map_zero]
  have hnF : F.natDegree=n := ((polyS_monic_degree n).1.natDegree_map _).trans (polyS_monic_degree n).2
  have hprod := checkedInverse g hn hp.one_lt hfit hf hpad hi hchar hgF hnum
  let v := (decode radix n inv).map (Nat.castRingHom (ZMod p))
  have hx : g X = q X := by
    change q ((X : ℕ[X]).map (Nat.castRingHom (ZMod p))) = q X
    rw [Polynomial.map_X]
  have he : q (v * (∏ d ∈ Icc 1 (F.natDegree/2), ((X : (ZMod p)[X])^(Nat.card (ZMod p))^d-X)) -1)=0 := by
    simp only [hnF, Nat.card_zmod, map_sub, map_one, map_mul, map_prod, map_pow]
    rw [← hx]
    change g (decode radix n inv) * (∏ d ∈ Icc 1 (n/2), ((g X)^(p^d)-g X)) -1=0
    rw [hprod, sub_self]
  have hd := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp he)
  exact transferMod hp (irreducible_of_product_inverse (by omega : 0<F.natDegree) v hd)

private theorem certificateWithPrimeTest {p n f inv : ℕ}
    (prime : OMA.PrimeCertificate.primeTest p=true)
    (h : 0<n ∧ 2*n*p^2+p+p*16777216<radix ∧
      digitCheck radix p n f=true ∧
      digitCheck radix (16777216) (2*n-1) (fill (2*n-1) (n*p))=true ∧
      digitCheck radix p n inv=true ∧ checkCoefficients p n f ∧ checkInv p n f inv=true) :
    Irreducible ((OeisA217703.polyS n).map (Int.castRingHom ℚ)) := by
  exact certificate ⟨OMA.PrimeCertificate.primeTest_sound prime,h⟩

end OMA.PolynomialCertificate

namespace OMA.PolynomialCertificate
open OMA.CheckedPackedArithmetic OMA.CoefficientRows

/- Shorter certificates. The library above is the earlier proof of this step by @Genbox (PR #41029),
unchanged; only its 100 stored `(f, inv)` pairs are gone. Here `fF` recomputes `f` from the
recurrence rows, and `iv` recomputes `inv` with an extended Euclidean algorithm on packed
64-bit lanes (lane-wise Barrett reduction mod `p`). Neither needs a proof: `certificateWithPrimeTest` checks both. -/

def pr (n : ℕ) : ℕ := [2, 3, 5, 7, 37, 19, 19, 61, 13, 13, 67, 19, 101, 17, 163, 181, 239, 89, 43, 31, 59, 97, 41, 31, 29, 127, 179, 59, 43, 151, 97, 229, 239, 157, 137, 311, 67, 43, 53, 389, 331, 127, 71, 277, 151, 79, 601, 373, 89, 373, 71, 107, 739, 619, 641, 179, 577, 71, 373, 1009, 103, 2677, 661, 283, 163, 239, 193, 149, 311, 191, 241, 239, 487, 139, 821, 103, 619, 2099, 173, 379, 193, 1163, 523, 229, 809, 379, 307, 179, 673, 821, 103, 613, 499, 1063, 857, 347, 101, 3041, 1087, 1153].getD (n - 1) 0

def fF (p n : ℕ) : ℕ := packList (rowPair p (n - 1)).2 - power n

def nr (p w r : ℕ) : ℕ :=
  Nat.sub r (Nat.mul (Nat.land (Nat.shiftRight (Nat.add r (fill w (Nat.sub 1099511627776 p))) 40)
    (fill w 1)) p)

def nm (p w x : ℕ) : ℕ :=
  nr p w (Nat.sub x (Nat.mul (Nat.land (Nat.shiftRight (Nat.mul x (Nat.div 68719476736 p)) 36)
    (fill w 268435455)) p))

def cf (p r d r' d' : ℕ) : ℕ :=
  Nat.mod (Nat.mul (Nat.shiftRight r (Nat.mul 64 d))
    (Nat.pow (Nat.shiftRight r' (Nat.mul 64 d')) (Nat.sub p 2))) p

def st (p w a b c v k : ℕ) : ℕ :=
  nm p w (Nat.add a (Nat.shiftLeft (Nat.mul c (Nat.sub v b)) (Nat.mul 64 k)))

def xr (p n r d r' d' : ℕ) : ℕ := st p (2 * n + 1) r r' (cf p r d r' d') (fill (d' + 1) p) (Nat.sub d d')

def xs (p n r d s r' d' s' : ℕ) : ℕ := st p (2 * n + 1) s s' (cf p r d r' d') (fill n p) (Nat.sub d d')

def dg (x : ℕ) : ℕ → ℕ
  | 0 => 0
  | e + 1 => bif Nat.ble (Nat.pow 2 (Nat.mul 64 (e + 1))) x then e + 1 else dg x e

def eu (p n : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, _, _, _ => 0
  | f + 1, r, d, s, r', d', s' =>
    bif Nat.beq d' 0 then nm p (2 * n + 1) (Nat.mul s' (Nat.mod (Nat.pow r' (Nat.sub p 2)) p)) else
    bif Nat.blt (dg (xr p n r d r' d') (Nat.sub d 1)) d' then
      eu p n f r' d' s' (xr p n r d r' d') (dg (xr p n r d r' d') (Nat.sub d 1)) (xs p n r d s r' d' s')
    else eu p n f (xr p n r d r' d') (dg (xr p n r d r' d') (Nat.sub d 1)) (xs p n r d s r' d' s') r' d' s'

def pP (p n : ℕ) : ℕ :=
  (Option.getD (productChecked p n (fF p n) (fill (2*n-1) (n*p)) (p.log2+1) (n/2)) (0, 0)).2

def iv (p n : ℕ) : ℕ := eu p n (4 * n + 4) (power n + fF p n) n 0 (pP p n) (dg (pP p n) n) 1

end OMA.PolynomialCertificate

open OMA.PolynomialCertificate in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_OeisA217703_conjecture_1_R1.H1 := by
  intro n h₁ h₂
  have := @certificateWithPrimeTest (pr n) n (fF (pr n) n) (iv (pr n) n)
  interval_cases n <;> exact this (by decide +kernel) (by decide +kernel)
