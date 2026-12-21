import OMAStatements.S_oeis_a187467

-- Credit: @i-kacba
-- A prime multiplier at n = 42228 refutes the claimed zero.

namespace RieselCertificate

open QuadraticAlgebra

private theorem omega_sq {R : Type} [CommRing R] (b : R) :
    (omega : QuadraticAlgebra R 1 b)^2 = 1 + algebraMap R _ b * omega := by
  rw [pow_two]
  ext <;> simp [QuadraticAlgebra.omega]

private theorem omega_inv {R : Type} [CommRing R] (b : R) :
    (omega : QuadraticAlgebra R 1 b) * (omega - algebraMap R _ b) = 1 := by
  rw [mul_sub, ← pow_two, omega_sq]
  ring

private theorem omega_frob {p : ℕ} (pp : Nat.Prime p) (p2 : p ≠ 2) (b : ZMod p)
    (hD : b ^ 2 + 4 ≠ 0) :
    (omega : QuadraticAlgebra (ZMod p) 1 b)^p = omega ∨
      (omega : QuadraticAlgebra (ZMod p) 1 b)^p = algebraMap _ _ b - omega := by
  let R := ZMod p
  let A := QuadraticAlgebra R 1 b
  letI : Fact p.Prime := ⟨pp⟩
  letI : CharP A p := charP_of_injective_algebraMap (R := R) (A := A)
    (algebraMap R A).injective p
  have odd := Nat.odd_iff.mp (pp.odd_of_ne_two p2)
  have htwo : (2 : R) ≠ 0 := by
    intro z
    have h := (ZMod.natCast_eq_zero_iff 2 p).mp z
    exact p2 (Nat.le_antisymm (Nat.le_of_dvd (by decide) h) pp.two_le)
  let s : A := 2 * omega - algebraMap R A b
  have ssq : s ^ 2 = algebraMap R A (b ^ 2 + 4) := by
    simp only [s, map_add, map_pow, map_ofNat]
    linear_combination (4 : A) * (omega_sq b)
  let u : R := (b^2+4)^((p-1)/2)
  have u2 : u^2 = 1 := by
    dsimp [u]
    rw [← pow_mul, show (p-1)/2*2 = p-1 by omega]
    exact ZMod.pow_card_sub_one_eq_one hD
  have sp : s^p = algebraMap R A u * s := by
    rw [show s^p = s^(2*((p-1)/2)+1) by congr 1 <;> omega, pow_succ, pow_mul, ssq]
    simp [u, map_pow]
  have frob : s^p = 2*(omega : A)^p - algebraMap R A b := by
    dsimp only [s]
    rw [sub_pow_char, mul_pow, ← map_pow]
    have ht : (2 : A)^p = 2 := by
      simpa only [map_pow, map_ofNat] using congrArg (algebraMap R A) (ZMod.pow_card (2 : R))
    rw [ht, ZMod.pow_card]
  have cancel (x y : A) (h : 2*x = 2*y) : x=y := by
    have hI : algebraMap R A 2⁻¹ * 2 = 1 := by
      simpa only [map_mul, map_ofNat, map_one] using
        congrArg (algebraMap R A) (inv_mul_cancel₀ htwo)
    simpa only [← mul_assoc, hI, one_mul] using
      congrArg (fun t => algebraMap R A 2⁻¹ * t) h
  rcases sq_eq_one_iff.mp u2 with h | h
  · left
    rw [h, map_one, one_mul, frob] at sp
    exact cancel _ _ (by dsimp [s] at sp; linear_combination sp)
  · right
    rw [h, map_neg, map_one, neg_one_mul, frob] at sp
    exact cancel _ _ (by dsimp [s] at sp; linear_combination sp)

private theorem power_period {p : ℕ} (pp : Nat.Prime p) (p2 : p ≠ 2) (b : ZMod p)
    (hD : b^2+4 ≠ 0) :
    ((omega : QuadraticAlgebra (ZMod p) 1 b)^2)^(p-1) = 1 ∨
      ((omega : QuadraticAlgebra (ZMod p) 1 b)^2)^(p+1) = 1 := by
  let A := QuadraticAlgebra (ZMod p) 1 b
  rcases omega_frob pp p2 b hD with h | h
  · left
    have hv : (omega : A)^(p-1)*omega = omega := by
      rw [← pow_succ, show p-1+1=p by have := pp.pos; omega]; exact h
    have hv' := congrArg (fun t : A => t*(omega-algebraMap _ _ b)) hv
    have inv : (omega : A)*(omega-algebraMap _ _ b)=1 := omega_inv b
    have hv'' : (omega : A)^(p-1)=1 := by simpa only [mul_assoc, inv, mul_one] using hv'
    rw [← pow_mul, mul_comm, pow_mul, hv'', one_pow]
  · right
    have hv : (omega : A)^(p+1) = -1 := by
      rw [pow_succ,h]
      linear_combination (-1 : A) * (omega_inv b)
    rw [← pow_mul, mul_comm, pow_mul, hv, neg_one_sq]

private def lowerRing {N p B : ℕ} (h : p ∣ N) :
    QuadraticAlgebra (ZMod N) 1 (B : ZMod N) →+* QuadraticAlgebra (ZMod p) 1 (B : ZMod p) where
  toFun x := ⟨ZMod.castHom h (ZMod p) x.re, ZMod.castHom h (ZMod p) x.im⟩
  map_zero' := by ext <;> simp only [re_zero, im_zero, map_zero]
  map_one' := by ext <;> simp only [re_one, im_one, map_one, map_zero]
  map_add' x y := by ext <;> simp only [re_add, im_add, map_add]
  map_mul' x y := by ext <;> simp only [re_mul, im_mul, map_add, map_mul, map_one, map_natCast]

private theorem two_pow_dvd_of_odd_tail {A : Type*} [Monoid A] (y : A) (s u : ℕ)
    (hu : Odd u) (h : y^(2^s*u) ≠ 1) (h' : y^(2^(s+1)*u)=1) :
    2^(s+1) ∣ orderOf y := by
  let d := orderOf y
  have hu0 : u ≠ 0 := by have h := Nat.odd_iff.mp hu; omega
  have hd : d ∣ 2^(s+1)*u := orderOf_dvd_of_pow_eq_one h'
  have hd0 : d ≠ 0 := by
    intro hz
    rw [hz, zero_dvd_iff, mul_eq_zero] at hd
    exact hd.elim (pow_ne_zero _ (by decide)) hu0
  have hf := (Nat.factorization_le_iff_dvd hd0 (mul_ne_zero (pow_ne_zero _ (by decide)) hu0)).2 hd
  by_contra! hbad
  apply h
  apply (orderOf_dvd_iff_pow_eq_one).1
  apply (Nat.factorization_le_iff_dvd hd0 (mul_ne_zero (pow_ne_zero _ (by decide)) hu0)).1
  intro q
  have hup : u.factorization 2 = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    have h := Nat.odd_iff.mp hu
    omega
  have hbase (k : ℕ) : (2^k*u).factorization = k • (Nat.factorization 2) + u.factorization := by
    rw [Nat.factorization_mul (pow_ne_zero _ (by decide)) hu0, Nat.factorization_pow]
  by_cases hq : q=2
  · subst q
    have hs := (Nat.prime_two.pow_dvd_iff_le_factorization hd0).not.mp hbad
    rw [hbase s]
    simp [Nat.prime_two.factorization, hup]
    omega
  · have ht := hf q
    rw [hbase (s+1)] at ht
    rw [hbase s]
    simpa [Nat.prime_two.factorization, hq] using ht

/-- A quadratic-algebra Lucas test when the power of two in `N+1` is large enough.
Any prime factor of `N` is congruent to `1` or `-1` modulo that power of two. -/
private theorem certify {N B s u : ℕ} (N2 : 2 ≤ N) (Nodd : Odd N)
    (hcop : N.Coprime (B^2+4)) (hu : Odd u) (he : N+1=2^(s+1)*u)
    (hbound : N < (2^(s+1)-1)^2)
    (hcheck : (omega : QuadraticAlgebra (ZMod N) 1 (B : ZMod N))^(N+1) = -1) :
    N.Prime := by
  by_contra hnp
  let p := N.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpd : p ∣ N := Nat.minFac_dvd N
  have hp2 : p ≠ 2 := by
    intro h
    have hd : 2 ∣ N := h ▸ hpd
    have hn := Nat.odd_iff.mp Nodd
    omega
  let R := ZMod p
  let A := QuadraticAlgebra R 1 (B : R)
  let y : A := (omega : A)^2
  have hh := congrArg (lowerRing (B:=B) hpd) hcheck
  have hmap : lowerRing (B:=B) hpd omega = (omega : A) := by
    ext
    · exact map_zero (ZMod.castHom hpd (ZMod p))
    · exact map_one (ZMod.castHom hpd (ZMod p))
  have hf : (omega : A)^(N+1) = -1 := by simpa only [map_pow, hmap, map_neg, map_one] using hh
  have hN : y^(2^s*u) = -1 := by
    dsimp only [y]
    rw [← pow_mul, show 2*(2^s*u) = N+1 by rw [he,pow_succ]; ring]
    exact hf
  have hne : (-1 : A) ≠ 1 := by
    intro h
    have h0 : (-1 : R) = 1 := by
      change ((-1 : A).re) = (1 : A).re
      exact congrArg QuadraticAlgebra.re h
    have h2 : (2 : R)=0 := by linear_combination -h0
    have hpd2 := (ZMod.natCast_eq_zero_iff 2 p).1 h2
    exact hp2 (Nat.le_antisymm (Nat.le_of_dvd (by decide) hpd2) hp.two_le)
  have hy1 : y^(2^(s+1)*u)=1 := by
    rw [show 2^(s+1)*u = (2^s*u)*2 by rw [pow_succ]; ring, pow_mul, hN, neg_one_sq]
  have hord := two_pow_dvd_of_odd_tail y s u hu (hN.trans_ne hne) hy1
  have hD : (B : R)^2+4 ≠ 0 := by
    intro h
    have hh : ((B^2+4 : ℕ) : R) = 0 := by push_cast; exact h
    exact (hp.coprime_iff_not_dvd.mp (hcop.coprime_dvd_left hpd))
      ((ZMod.natCast_eq_zero_iff _ p).1 hh)
  have hsize : 2^(s+1) ≤ p+1 := by
    rcases power_period hp hp2 (B : R) hD with hz | hz
    · exact (Nat.le_of_dvd (by have := hp.two_le; omega)
        (hord.trans (orderOf_dvd_of_pow_eq_one hz))).trans (by omega)
    · exact Nat.le_of_dvd (by positivity) (hord.trans (orderOf_dvd_of_pow_eq_one hz))
  have hsq := Nat.minFac_sq_le_self (by omega : 0<N) hnp
  have hlow : 2^(s+1)-1 ≤ p := by omega
  exact (not_lt_of_ge ((Nat.pow_le_pow_left hlow 2).trans hsq)) hbound

end RieselCertificate

namespace RieselCertificate

open QuadraticAlgebra

/-- Binary powering with both quadratic-algebra coefficients reduced modulo `N`. -/
private def powCoeffs (N B : ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0, _ => (1,0)
  | fuel+1, e =>
    let (x,y) := powCoeffs N B fuel (e/2)
    let a := (x*x+y*y)%N
    let b := (2*x*y+B*y*y)%N
    if e%2 = 0 then (a,b) else (b,(a+B*b)%N)

private def pairIn (N B : ℕ) (x : ℕ × ℕ) : QuadraticAlgebra (ZMod N) 1 (B : ZMod N) :=
  ⟨x.1, x.2⟩

private theorem powCoeffs_spec (N B fuel e : ℕ) (he : e < 2^fuel) :
    pairIn N B (powCoeffs N B fuel e) = (omega : QuadraticAlgebra (ZMod N) 1 (B : ZMod N))^e := by
  induction fuel generalizing e with
  | zero =>
    have h : e=0 := by simpa using he
    subst e
    ext <;> simp [pairIn, powCoeffs]
  | succ fuel ih =>
    rw [pow_succ] at he
    have hd : e / 2 < 2^fuel := by omega
    have hre : e = (e/2)*2+e%2 := by omega
    have hw := ih (e/2) hd
    set v := powCoeffs N B fuel (e/2) with hv
    let a := (v.1*v.1+v.2*v.2)%N
    let b := (2*v.1*v.2+B*v.2*v.2)%N
    have hs : pairIn N B (a,b) = (pairIn N B v)^2 := by
      ext <;> simp [pairIn, a, b, pow_two, ZMod.natCast_mod] <;> ring
    have hm : pairIn N B (b,(a+B*b)%N) = pairIn N B (a,b) * omega := by
      ext <;> simp [pairIn, QuadraticAlgebra.omega, ZMod.natCast_mod] <;> ring
    change pairIn N B (if e%2 = 0 then (a,b) else (b,(a+B*b)%N)) = _
    conv_rhs => rw [hre, pow_add, pow_mul, ← hw]
    rcases Nat.mod_two_eq_zero_or_one e with h | h
    · simpa only [h, ite_true, pow_zero, mul_one] using hs
    · simpa only [h, one_ne_zero, ite_false, pow_one, hs] using hm

/-- Successive doubling of an exponent updates its Lucas trace by `x ↦ x² - 2`. -/
private def lucasIter (N : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | s + 1, x => lucasIter N s ((x*x + N - 2) % N)

private theorem lucasIter_spec (N B : ℕ) (hN : 2 ≤ N) (s x : ℕ)
    {v w : QuadraticAlgebra (ZMod N) 1 (B : ZMod N)} (hvw : v*w = 1)
    (hx : algebraMap (ZMod N) _ (x : ZMod N) = v + w) :
    algebraMap (ZMod N) _ (lucasIter N s x : ZMod N) = v^(2^s) + w^(2^s) := by
  induction s generalizing x v w with
  | zero => simpa only [lucasIter, pow_zero, pow_one] using hx
  | succ s ih =>
    rw [lucasIter, pow_succ, mul_comm (2^s) 2, pow_mul, pow_mul]
    apply ih _ (by rw [← mul_pow, hvw, one_pow])
    rw [ZMod.natCast_mod, Nat.cast_sub (by omega : 2 ≤ x*x + N), Nat.cast_add,
      Nat.cast_mul, ZMod.natCast_self, add_zero, Nat.cast_ofNat, map_sub, map_mul,
      map_ofNat, hx]
    linear_combination 2 * hvw

private def initialTrace (N B fuel u : ℕ) : ℕ :=
  let c := powCoeffs N B fuel (2*u)
  (2*c.1 + B*c.2) % N

private theorem eq_neg_one_of_lucas {N B fuel s u : ℕ} (hN : 2 ≤ N)
    (he : N+1 = 2^(s+2)*u) (hu : 2*u < 2^fuel)
    (h : lucasIter N s (initialTrace N B fuel u) = 0) :
    (omega : QuadraticAlgebra (ZMod N) 1 (B : ZMod N))^(N+1) = -1 := by
  let A := QuadraticAlgebra (ZMod N) 1 (B : ZMod N)
  let q : A := omega
  let v : A := q^(2*u)
  have hstar : star q = algebraMap (ZMod N) A (B : ZMod N) - q := by
    rw [QuadraticAlgebra.star_eq]
    simp [q, QuadraticAlgebra.trace_omega]
  have hq : q * star q = -1 := by
    rw [hstar]
    linear_combination - (omega_inv (B : ZMod N))
  have hv : v * star v = 1 := by
    dsimp only [v]
    rw [star_pow, ← mul_pow, hq, pow_mul, neg_one_sq, one_pow]
  have hx : (initialTrace N B fuel u : ZMod N) = trace v := by
    change _ = trace ((omega : A)^(2*u))
    rw [← powCoeffs_spec N B fuel (2*u) hu, trace_def]
    simp [initialTrace, pairIn, ZMod.natCast_mod]
  have hm := lucasIter_spec N B hN s (initialTrace N B fuel u) hv
    (hx.symm ▸ algebraMap_trace_eq_add_star (z := v))
  rw [h, Nat.cast_zero, map_zero] at hm
  let y := v^(2^s)
  let z := (star v)^(2^s)
  have hsum : y + z = 0 := hm.symm
  have hprod : y*z = 1 := by
    dsimp only [y, z]
    rw [← mul_pow, hv, one_pow]
  have hsq : y^2 = -1 := by linear_combination y*hsum - hprod
  dsimp only [y, v] at hsq
  rw [← pow_mul, ← pow_mul] at hsq
  have hexp : (2*u)*(2^s*2) = N+1 := by rw [he, pow_succ, pow_succ]; ring
  rwa [hexp] at hsq

end RieselCertificate

namespace RieselCertificate

private def candidate : ℕ := 553649 * 2^42228 - 1

private theorem lucasIter_add (N i j x : ℕ) :
    lucasIter N (i+j) x = lucasIter N j (lucasIter N i x) := by
  induction i generalizing x with
  | zero => simp [lucasIter]
  | succ i ih => simpa only [Nat.succ_add, lucasIter] using ih ((x*x + N - 2) % N)

/- The earlier proof of this step printed the residues after every 4096 Lucas steps and checked
each transition separately. Here the kernel runs the steps in chunks of 4096, evaluating the
residue to a numeral after each chunk. -/
private def frc (v : ℕ) (k : ℕ → ℕ) : ℕ := match v with
  | 0 => k 0
  | v + 1 => k (v + 1)

private theorem frc_eq (v : ℕ) (k : ℕ → ℕ) : frc v k = k v := by cases v <;> rfl

private def lucasChunks (N : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | c + 1, x => frc (lucasIter N 4096 x) (lucasChunks N c)

private theorem lucasChunks_eq (N : ℕ) : ∀ c x, lucasChunks N c x = lucasIter N (4096 * c) x
  | 0, _ => rfl
  | c + 1, x => by
    rw [lucasChunks, frc_eq, lucasChunks_eq N c, ← lucasIter_add,
      show 4096 + 4096 * c = 4096 * (c + 1) by ring]

set_option maxRecDepth 120000 in
set_option maxHeartbeats 0 in
private theorem checkTrace : lucasIter candidate 1266
    (lucasChunks candidate 10 (initialTrace candidate 1 22 553649)) = 0 := by
  decide +kernel

private theorem traceZero :
    lucasIter candidate 42226 (initialTrace candidate 1 22 553649) = 0 := by
  rw [show 42226 = 4096 * 10 + 1266 by decide, lucasIter_add, ← lucasChunks_eq]
  exact checkTrace

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem candidate_prime : candidate.Prime := by
  apply certify (B := 1) (s := 42227) (u := 553649)
  · decide +kernel
  · exact Nat.odd_iff.mpr (by decide +kernel)
  · decide +kernel
  · exact Nat.odd_iff.mpr (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · apply eq_neg_one_of_lucas (fuel := 22) (s := 42226) (u := 553649)
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · exact traceZero

open OMA.S_oeis_a187467

private theorem term_nonzero {n p : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (h : (p * 2^n - 1).Prime) : a n ≠ 0 := by
  let i := Nat.count Nat.Prime p
  have hi : Nat.nth Nat.Prime i = p := Nat.nth_count hp
  have hi0 : i ≠ 0 := by
    intro hz
    rw [hz, Nat.nth_prime_zero_eq_two] at hi
    omega
  have hi1 : IsWitness n (i + 1) := by
    refine ⟨by omega, ?_⟩
    simpa only [prime, Nat.add_sub_cancel, hi] using h
  have hne : ({k : ℕ | IsWitness n k} : Set ℕ).Nonempty := ⟨i + 1, hi1⟩
  have hmin : IsWitness n (a n) := Nat.sInf_mem hne
  exact Nat.ne_of_gt (lt_of_lt_of_le (by decide : 0 < 2) hmin.1)

end RieselCertificate

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a187467.main) := by
  intro h
  have hnonzero : OMA.S_oeis_a187467.a 42228 ≠ 0 :=
    RieselCertificate.term_nonzero (n := 42228) (p := 553649) (by norm_num) (by decide)
      RieselCertificate.candidate_prime
  exact hnonzero h.1
