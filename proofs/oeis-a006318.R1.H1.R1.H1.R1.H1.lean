import OMAReductions.R_oeis_a006318_R1_H1_R1_H1_R1

-- Step oeis-a006318.R1.H1.R1.H1.R1.H1
-- Credit: @AlexZander-666
-- Polynomial and target from the merged oeis-a006318 reductions, Apache-2.0.

open Polynomial OMA.S_oeis_a006318

namespace SchroderSmall

private theorem hornerValue (f : ℕ[X]) (b : ℕ) :
    f.divX.eval b * b + f.coeff 0 = f.eval b := by
  simpa using congrArg (eval b) (divX_mul_X_add f)

private theorem digitStep {f : ℕ[X]} {b : ℕ} (h : f.eval 1 < b) :
    f.coeff 0 = f.eval b % b ∧ f.divX.eval b = f.eval b / b ∧ f.divX.eval 1 < b := by
  have h₁ := hornerValue f 1
  rw [mul_one] at h₁
  have h₀ : f.coeff 0 < b := by omega
  rw [← hornerValue f b, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt h₀,
    Nat.add_comm (_ * b), Nat.add_mul_div_right _ _ (by omega : 0 < b), Nat.div_eq_of_lt h₀, Nat.zero_add]
  exact ⟨rfl, rfl, by omega⟩

private def agree (p b : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, u, v => u == v
  | k + 1, u, v => u % b % p == v % b % p && agree p b k (u / b) (v / b)

private theorem agreeSound {p b : ℕ} (k i : ℕ) {f g : ℕ[X]}
    (hf : f.eval 1 < b) (hg : g.eval 1 < b)
    (h : agree p b k (f.eval b) (g.eval b)) :
    f.coeff i % p = g.coeff i % p := by
  induction i generalizing k f g with
  | zero =>
    obtain ⟨f₀, _, _⟩ := digitStep hf
    obtain ⟨g₀, _, _⟩ := digitStep hg
    rw [f₀, g₀]
    cases k with
    | zero => rw [show f.eval b = g.eval b from beq_iff_eq.mp h]
    | succ k => exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).1
  | succ i ih =>
    obtain ⟨_, fs, hf'⟩ := digitStep hf
    obtain ⟨_, gs, hg'⟩ := digitStep hg
    rw [← coeff_divX, ← coeff_divX]
    cases k with
    | zero =>
      have he : f.eval b = g.eval b := beq_iff_eq.mp h
      apply ih 0 hf' hg'
      change (f.divX.eval b == g.divX.eval b) = true
      rw [fs, gs, he, beq_self_eq_true]
    | succ k =>
      apply ih k hf' hg'
      rw [fs, gs]
      exact (Bool.and_eq_true_iff.mp h).2

-- A block of base-a digits denotes a polynomial, lowest coefficient first.
private noncomputable def block (a : ℕ) : ℕ → ℕ → ℕ[X]
  | 0, _ => 0
  | m + 1, v => block a m (v / a) * X + C (v % a)

private def value (a z : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | m + 1, v => value a z m (v / a) * z + v % a

private theorem evalBlock (a z m v : ℕ) : (block a m v).eval z = value a z m v := by
  induction m generalizing v with
  | zero => simp [block, value]
  | succ m ih => simp [block, value, ih]

private theorem sumBound {a : ℕ} (ha : 0 < a) (m v : ℕ) :
    (block a m v).eval 1 ≤ m * a := by
  induction m generalizing v with
  | zero => simp [block]
  | succ m ih =>
    simp only [block, eval_add, eval_mul, eval_X, mul_one, eval_C, Nat.succ_mul]
    exact Nat.add_le_add (ih _) (Nat.le_of_lt (Nat.mod_lt _ ha))

private noncomputable def image (p m a : ℕ) : (ZMod p)[X] :=
  (block p m a).map (Nat.castRingHom (ZMod p))

private def wide (p m : ℕ) := 2 * (m * p) ^ 2 + 1

-- The quotient is supplied with its sign reversed. Thus both sides have
-- nonnegative coefficients before reduction modulo p.
private def stepOK (p m f a bit q r : ℕ) : Bool :=
  let b := wide p m
  let v := value p b m
  agree p b (2 * m + 1) ((v a) ^ 2 * b ^ bit + v q * v f) (v r)

private theorem stepSound {p m f a bit q r : ℕ} (hp : 0 < p)
    (h : stepOK p m f a bit q r) :
    image p m a ^ 2 * X ^ bit + image p m q * image p m f = image p m r := by
  let A := block p m
  let P := A a ^ 2 * X ^ bit + A q * A f
  have hP : P.eval 1 < wide p m := by
    simp only [P, eval_add, eval_mul, eval_pow, eval_X, one_pow, mul_one, wide]
    have h₁ := Nat.pow_le_pow_left (sumBound hp m a) 2
    have h₂ := Nat.mul_le_mul (sumBound hp m q) (sumBound hp m f)
    dsimp only [A]
    nlinarith
  have hR : (A r).eval 1 < wide p m := by
    have hh := sumBound hp m r
    dsimp only [A, wide]
    nlinarith [Nat.le_self_pow (by decide : 2 ≠ 0) (m * p)]
  have hTest : agree p (wide p m) (2 * m + 1) (P.eval (wide p m)) ((A r).eval (wide p m)) := by
    simpa only [P, A, eval_add, eval_mul, eval_pow, eval_X, evalBlock, stepOK] using h
  have heq : P.map (Nat.castRingHom (ZMod p)) = image p m r := by
    ext i
    simp only [image, coeff_map]
    exact (ZMod.natCast_eq_natCast_iff' _ _ _).2 (agreeSound _ i hP hR hTest)
  simpa only [P, A, image, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
    map_X] using heq

private def chainOK (p m f target : ℕ) : ℕ → ℕ → List (ℕ × ℕ × ℕ) → Bool
  | e, a, [] => e == target && a == p
  | e, a, (bit, q, r) :: rest =>
    stepOK p m f a bit q r && chainOK p m f target (e * 2 + bit) r rest

private theorem chainSound {p m f target : ℕ} (hp : 0 < p)
    (steps : List (ℕ × ℕ × ℕ)) (e a : ℕ)
    (ha : (AdjoinRoot.root (image p m f)) ^ e = AdjoinRoot.mk _ (image p m a))
    (h : chainOK p m f target e a steps) :
    (AdjoinRoot.root (image p m f)) ^ target = AdjoinRoot.mk _ (image p m p) := by
  induction steps generalizing e a with
  | nil =>
    obtain ⟨he, hr⟩ := Bool.and_eq_true_iff.mp h
    simpa only [beq_iff_eq.mp he, beq_iff_eq.mp hr] using ha
  | cons step rest ih =>
    rcases step with ⟨bit, q, r⟩
    obtain ⟨hs, ht⟩ := Bool.and_eq_true_iff.mp h
    apply ih _ _ _ ht
    rw [pow_add, pow_mul, ha]
    have hh := congrArg (AdjoinRoot.mk (image p m f)) (stepSound hp hs)
    simpa only [map_add, map_mul, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_self, mul_zero,
      add_zero] using hh

private theorem blockZero (p m : ℕ) : block p m 0 = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [block, ih]

private theorem imageX (p n : ℕ) (hp : 1 < p) : image p (n + 2) p = X := by
  simp [image, block, Nat.div_self (by omega : 0 < p), Nat.div_eq_of_lt hp,
    Nat.mod_eq_of_lt hp, blockZero]

private def fastS (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n + 1), Nat.fast_choose (n + k) (2 * k) *
    (Nat.fast_choose (2 * k) k / (k + 1))

private theorem fastS_eq (n : ℕ) : fastS n = schroder n := by
  simp only [fastS, schroder, catalan_eq_centralBinom_div, Nat.centralBinom, Nat.choose_eq_fast_choose]

private def modulusCode (p : ℕ) : ℕ → ℕ
  | 0 => fastS 0 % p
  | n + 1 => modulusCode p n * p + fastS (n + 1) % p

private theorem schroderSucc (p n : ℕ) :
    schroderPoly p (n + 1) = schroderPoly p n * X + C (schroder (n + 1) : ZMod p) := by
  unfold schroderPoly
  rw [Finset.sum_range_succ, Finset.sum_mul]
  simp only [Nat.sub_self, pow_zero, mul_one, add_left_inj]
  apply Finset.sum_congr rfl
  intro k hk
  rw [show n + 1 - k = n - k + 1 by have := Finset.mem_range.mp hk; omega, pow_succ, mul_assoc]

private theorem imageModulus (p n : ℕ) (hp : 0 < p) :
    image p (n + 1) (modulusCode p n) = schroderPoly p n := by
  have castMod (v : ℕ) : ((v % p : ℕ) : ZMod p) = (v : ZMod p) :=
    (ZMod.natCast_eq_natCast_iff' _ _ _).2 (Nat.mod_mod _ _)
  induction n with
  | zero =>
    simp [image, block, modulusCode, schroderPoly, fastS_eq, schroder]
    simpa only [Nat.cast_one, map_natCast, map_one] using congrArg (Polynomial.C (R := ZMod p)) (castMod 1)
  | succ n ih =>
    rw [schroderSucc, ← ih]
    let v := modulusCode p n
    let c := fastS (n + 1)
    have hd : (v * p + c % p) / p = v := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt (Nat.mod_lt _ hp),
        Nat.zero_add]
    have hr : (v * p + c % p) % p = c % p := by simp
    change (block p (n + 2) (v * p + c % p)).map _ = _
    rw [block, hd, hr, Polynomial.map_add, Polynomial.map_mul, map_X, map_C]
    change image p (n + 1) v * X + C ((c % p : ℕ) : ZMod p) = _
    rw [castMod, show c = schroder (n + 1) from fastS_eq _]

private def passes (p n : ℕ) : Prop :=
  schroderPoly p n ∣ (X ^ (p ^ n) - X : (ZMod p)[X])

private theorem certificate (n p f : ℕ) (hp : 1 < p)
    (hf : modulusCode p (n + 1) = f) (steps : List (ℕ × ℕ × ℕ))
    (hc : chainOK p (n + 2) f (p ^ (n + 1)) 1 p steps) :
    passes p (n + 1) := by
  unfold passes
  have he := imageModulus p (n + 1) (by omega)
  rw [hf] at he
  rw [← he, ← AdjoinRoot.mk_eq_zero, map_sub, map_pow, AdjoinRoot.mk_X, sub_eq_zero]
  have hX := imageX p n hp
  simpa only [hX, AdjoinRoot.mk_X] using
    chainSound (Nat.zero_lt_of_lt hp) steps 1 p (by rw [hX, AdjoinRoot.mk_X, pow_one]) hc

private def hasWitness (n : ℕ) : Prop :=
  ∃ t : ℕ, t.Prime ∧ t ≠ 2 ∧ t < n * (n + 1) ∧
    schroderPoly t n ∣ (X ^ (t ^ n) - X : (ZMod t)[X])

private theorem witness {p n : ℕ} (hp : p.Prime) (h₂ : p ≠ 2) (hb : p < n * (n + 1))
    (hd : passes p n) : hasWitness n := ⟨p, hp, h₂, hb, hd⟩

/- Shorter version of the proof by @AlexZander-666: the squaring chains are recomputed by the
kernel instead of being written out. `sqr` squares on packed 64-bit lanes and divides by the monic
modulus with lane-wise Barrett reduction mod `p`; `chainOK` still checks every step. -/

private def fl (n c : ℕ) : ℕ := c * ((2 ^ (64 * n) - 1) / 18446744073709551615)

private def nr (p w r : ℕ) : ℕ :=
  Nat.sub r (Nat.mul (Nat.land (Nat.shiftRight (Nat.add r (fl w (Nat.sub 1099511627776 p))) 40)
    (fl w 1)) p)

private def nm (p w x : ℕ) : ℕ :=
  nr p w (Nat.sub x (Nat.mul (Nat.land (Nat.shiftRight (Nat.mul x (Nat.div 68719476736 p)) 36)
    (fl w 268435455)) p))

private def ul (p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, v => Nat.add (Nat.mod v p) (Nat.shiftLeft (ul p k (Nat.div v p)) 64)

private def pkp (p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, L => Nat.add (Nat.land L 18446744073709551615) (Nat.mul p (pkp p k (Nat.shiftRight L 64)))

private def tp (m j X : ℕ) : ℕ := Nat.land (Nat.shiftRight X (Nat.mul 64 (m - 1 + j))) 18446744073709551615

private def dv (p m F : ℕ) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, X, Q => (X, Q)
  | j + 1, X, Q => dv p m F j
      (nm p (2 * m) (Nat.add X (Nat.shiftLeft (Nat.mul (tp m j X) (Nat.sub (fl m p) F)) (Nat.mul 64 j))))
      (Nat.add Q (Nat.shiftLeft (tp m j X) (Nat.mul 64 j)))

private def sqr (p m F a b : ℕ) : ℕ × ℕ :=
  dv p m F (m - 1) (nm p (2 * m) (Nat.shiftLeft (Nat.mul (ul p m a) (ul p m a)) (Nat.mul 64 b))) 0

private def qr (p m : ℕ) (XQ : ℕ × ℕ) : ℕ × ℕ :=
  (pkp p m (nm p (2 * m) (Nat.sub (fl (m - 1) p) XQ.2)), pkp p m XQ.1)

private def bl : ℕ → ℕ → List ℕ
  | 0, _ => []
  | f + 1, x => bif Nat.ble x 1 then [] else bl f (Nat.div x 2) ++ [Nat.mod x 2]

private def ch (p m F : ℕ) : List ℕ → ℕ → List (ℕ × ℕ × ℕ)
  | [], _ => []
  | b :: bs, a => (b, (qr p m (sqr p m F a b)).1, (qr p m (sqr p m F a b)).2) ::
      ch p m F bs (qr p m (sqr p m F a b)).2

private def stp (p n : ℕ) : List (ℕ × ℕ × ℕ) :=
  ch p (n + 2) (ul p (n + 2) (modulusCode p (n + 1))) (bl 1000 (p ^ (n + 1))) p

private theorem deg (n p : ℕ) (hp : 1 < p)
    (h : chainOK p (n + 2) (modulusCode p (n + 1)) (p ^ (n + 1)) 1 p (stp p n)) : passes p (n + 1) :=
  certificate n p _ hp rfl (stp p n) h

end SchroderSmall

open SchroderSmall

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_oeis_a006318_R1_H1_R1_H1_R1.H1 := by
  intro n hn hp hbound
  change hasWitness n
  interval_cases n
  · exact absurd hp (by decide)
  · exact witness (p := 7) (by norm_num) (by decide) (by decide) (deg 4 7 (by decide) (by decide +kernel))
  · exact absurd hp (by decide)
  · exact witness (p := 3) (by norm_num) (by decide) (by decide) (deg 6 3 (by decide) (by decide +kernel))
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact witness (p := 13) (by norm_num) (by decide) (by decide) (deg 10 13 (by decide) (by decide +kernel))
  · exact absurd hp (by decide)
  · exact witness (p := 13) (by norm_num) (by decide) (by decide) (deg 12 13 (by decide) (by decide +kernel))
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact witness (p := 19) (by norm_num) (by decide) (by decide) (deg 16 19 (by decide) (by decide +kernel))
  · exact absurd hp (by decide)
  · exact witness (p := 31) (by norm_num) (by decide) (by decide) (deg 18 31 (by decide) (by decide +kernel))
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact witness (p := 3) (by norm_num) (by decide) (by decide) (deg 22 3 (by decide) (by decide +kernel))
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact witness (p := 383) (by norm_num) (by decide) (by decide) (deg 28 383 (by decide) (by decide +kernel))
  · exact absurd hp (by decide)
  · exact witness (p := 151) (by norm_num) (by decide) (by decide) (deg 30 151 (by decide) (by decide +kernel))
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact witness (p := 107) (by norm_num) (by decide) (by decide) (deg 36 107 (by decide) (by decide +kernel))
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact witness (p := 7) (by norm_num) (by decide) (by decide) (deg 40 7 (by decide) (by decide +kernel))
  · exact absurd hp (by decide)
  · exact witness (p := 137) (by norm_num) (by decide) (by decide) (deg 42 137 (by decide) (by decide +kernel))
