import OMAReductions.R_oeis_a302993_R1

/-
Majorize the filtered prime product by a periodic score using capped valuations.
The Chinese remainder theorem makes the valuation weights independent.
For the primes above 256 bound the score tail by its fourth-base exponential
moment. Rounded finite convolutions handle the remaining primes.
The certified strict margin absorbs the final incomplete period.

Shortened from @pankajarm's proof: the DP table and the prime blocks are now computed
(by `dpStages` and `segment`) instead of written out.
-/

open Finset

namespace A302993CRT

/-- A truncated valuation, with zero in the last divisibility class. -/
def cappedVal (p cap n : ℕ) : Fin (cap + 1) :=
  ⟨if n = 0 then cap else min cap (n.factorization p), by split <;> omega⟩

/-- The number of representatives of one capped valuation in a prime-power period. -/
def stateCount (p cap e : ℕ) : ℕ :=
  if e < cap then (p - 1) * p ^ (cap - e - 1) else 1

theorem cappedVal_dvd_iff {p cap k : ℕ} (hp : p.Prime) (hk : k ≤ cap) (n : ℕ) :
    k ≤ (cappedVal p cap n).val ↔ p ^ k ∣ n := by
  by_cases hn : n = 0
  · simp [hn, cappedVal, hk]
  · simp [cappedVal, hn, hk, hp.pow_dvd_iff_le_factorization hn]

theorem cappedVal_mod {p cap M : ℕ} (hp : p.Prime) (hM : p ^ cap ∣ M) (n : ℕ) :
    cappedVal p cap (n % M) = cappedVal p cap n := by
  apply Fin.ext
  have h (k : ℕ) (hk : k ≤ cap) :
      p ^ k ∣ n % M ↔ p ^ k ∣ n := by
    rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero,
      Nat.mod_mod_of_dvd n ((Nat.pow_dvd_pow p hk).trans hM)]
  apply Nat.le_antisymm
  · rw [cappedVal_dvd_iff hp (Nat.le_of_lt_succ (cappedVal p cap (n % M)).isLt),
      ← h _ (Nat.le_of_lt_succ (cappedVal p cap (n % M)).isLt),
      ← cappedVal_dvd_iff hp (Nat.le_of_lt_succ (cappedVal p cap (n % M)).isLt)]
  · rw [cappedVal_dvd_iff hp (Nat.le_of_lt_succ (cappedVal p cap n).isLt),
      h _ (Nat.le_of_lt_succ (cappedVal p cap n).isLt),
      ← cappedVal_dvd_iff hp (Nat.le_of_lt_succ (cappedVal p cap n).isLt)]

theorem factorization_eq_of_cappedVal_lt {p cap n : ℕ}
    (hn : n ≠ 0) (h : (cappedVal p cap n).val < cap) :
    n.factorization p = (cappedVal p cap n).val := by
  simp only [cappedVal, if_neg hn] at h ⊢
  omega

private theorem count_multiples {a : ℕ} (ha : 0 < a) (b : ℕ) :
    ((range (a * b)).filter (fun x => a ∣ x)).card = b := by
  have hinj : Function.Injective (fun x : ℕ => a * x) :=
    fun _ _ h => Nat.eq_of_mul_eq_mul_left ha h
  have hset : (range (a * b)).filter (fun x => a ∣ x) = (range b).image (fun x => a * x) := by
    ext x
    simp only [mem_filter, mem_range, mem_image]
    constructor
    · rintro ⟨hlt, y, rfl⟩
      exact ⟨y, Nat.lt_of_mul_lt_mul_left hlt, rfl⟩
    · rintro ⟨y, hlt, rfl⟩
      exact ⟨Nat.mul_lt_mul_of_pos_left hlt ha, dvd_mul_right a y⟩
  rw [hset, card_image_of_injective _ hinj, card_range]

private theorem count_pow_multiples {p cap k : ℕ} (hp : p.Prime) (hk : k ≤ cap) :
    ((range (p ^ cap)).filter (fun x => p ^ k ∣ x)).card = p ^ (cap - k) := by
  rw [← Nat.sub_add_cancel hk, pow_add, mul_comm]
  simpa only [Nat.add_sub_cancel] using count_multiples (pow_pos hp.pos k) (p ^ (cap - k))

/-- Switch between a finite residue type and the equivalent range of naturals. -/
theorem card_fin_filter (n : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    Fintype.card {x : Fin n // P x.val} = ((range n).filter P).card := by
  let e : {x : Fin n // P x.val} ≃ ↥((range n).filter P) :=
    { toFun := fun x => ⟨x.val.val, mem_filter.mpr ⟨mem_range.mpr x.val.isLt, x.property⟩⟩
      invFun := fun x =>
        ⟨⟨x.val, mem_range.mp (mem_filter.mp x.property).1⟩, (mem_filter.mp x.property).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  simpa only [Fintype.card_coe] using Fintype.card_congr e

theorem card_cappedVal {p cap : ℕ} (hp : p.Prime) (e : Fin (cap + 1)) :
    Fintype.card {x : Fin (p ^ cap) // cappedVal p cap x.val = e} = stateCount p cap e.val := by
  rw [card_fin_filter (p ^ cap) (fun x => cappedVal p cap x = e)]
  by_cases he : e.val < cap
  · have he' : e.val ≤ cap := Nat.le_of_lt he
    have he'' : e.val + 1 ≤ cap := he
    let big := (range (p ^ cap)).filter (fun x => p ^ e.val ∣ x)
    let small := (range (p ^ cap)).filter (fun x => p ^ (e.val + 1) ∣ x)
    have hs : small ⊆ big := by
      intro x hx
      obtain ⟨hx₁, hx₂⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨hx₁, (Nat.pow_dvd_pow p (Nat.le_succ e.val)).trans hx₂⟩
    have hset : (range (p ^ cap)).filter (fun x => cappedVal p cap x = e) = big \ small := by
      ext x
      simp only [big, small, mem_filter, mem_sdiff, ← cappedVal_dvd_iff hp he',
        ← cappedVal_dvd_iff hp he'']
      constructor
      · rintro ⟨hx, h⟩
        simp [hx, h]
      · rintro ⟨⟨hx, hl⟩, hu⟩
        refine ⟨hx, Fin.ext ?_⟩
        have hnot : ¬ e.val + 1 ≤ (cappedVal p cap x).val := fun h => hu ⟨hx, h⟩
        omega
    rw [hset, card_sdiff_of_subset hs, count_pow_multiples hp he', count_pow_multiples hp he'',
      stateCount, if_pos he]
    rw [show cap - e.val = (cap - (e.val + 1)) + 1 by omega, pow_succ', Nat.sub_mul, Nat.add_sub_cancel, one_mul]
  · have heq : e.val = cap := by have := e.isLt; omega
    have hset : (range (p ^ cap)).filter (fun x => cappedVal p cap x = e) =
        (range (p ^ cap)).filter (fun x => p ^ cap ∣ x) := by
      ext x
      simp only [mem_filter, ← cappedVal_dvd_iff hp le_rfl]
      constructor
      · rintro ⟨hx, h⟩
        exact ⟨hx, h.symm ▸ heq.ge⟩
      · rintro ⟨hx, h⟩
        refine ⟨hx, Fin.ext ?_⟩
        have := (cappedVal p cap x).isLt
        omega
    rw [hset, count_pow_multiples hp le_rfl, Nat.sub_self, pow_zero, stateCount, if_neg he]

section CRT

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Chinese remainder equivalence with coordinates equal to ordinary remainders. -/
noncomputable def crt (q : ι → ℕ) (hq : ∀ i, 0 < q i)
    (hcop : Pairwise (fun i j => (q i).Coprime (q j))) :
    Fin (∏ i, q i) ≃ (∀ i, Fin (q i)) := by
  classical
  let f (x : Fin (∏ i, q i)) (i : ι) : Fin (q i) := ⟨x.val % q i, Nat.mod_lt _ (hq i)⟩
  refine Equiv.ofBijective f ((Fintype.bijective_iff_surjective_and_card f).2 ⟨?_, by simp⟩)
  intro a
  let z := Nat.chineseRemainderOfFinset (fun i => (a i).val) q univ
    (fun i _ => (hq i).ne') (fun _ _ _ _ h => hcop h)
  have hz : z.val < ∏ i, q i := Nat.chineseRemainderOfFinset_lt_prod ..
  refine ⟨⟨z.val, hz⟩, funext fun i => Fin.ext ?_⟩
  change z.val % q i = (a i).val
  have hzmod : z.val % q i = (a i).val % q i := z.property i (mem_univ i)
  exact hzmod.trans (Nat.mod_eq_of_lt (a i).isLt)

theorem crt_apply_val (q : ι → ℕ) (hq : ∀ i, 0 < q i)
    (hcop : Pairwise (fun i j => (q i).Coprime (q j))) (x : Fin (∏ i, q i)) (i : ι) :
    (crt q hq hcop x i).val = x.val % q i := rfl

theorem card_good (p cap : ι → ℕ) (hp : ∀ i, (p i).Prime) (hd : Function.Injective p)
    (Good : (∀ i, Fin (cap i + 1)) → Prop) [DecidablePred Good] :
    Fintype.card {x : Fin (∏ i, p i ^ cap i) // Good (fun i => cappedVal (p i) (cap i) x.val)} =
      ∑ v ∈ univ.filter Good, ∏ i, stateCount (p i) (cap i) (v i).val := by
  classical
  let q : ι → ℕ := fun i => p i ^ cap i
  let qpos (i : ι) : 0 < q i := pow_pos (hp i).pos _
  let qcop : Pairwise (fun i j => (q i).Coprime (q j)) := fun {i j} hij =>
    Nat.coprime_pow_primes (cap i) (cap j) (hp i) (hp j) (hd.ne hij)
  let val (a : ∀ i, Fin (q i)) (i : ι) : Fin (cap i + 1) := cappedVal (p i) (cap i) (a i).val
  have hval (x : Fin (∏ i, q i)) :
      (fun i => cappedVal (p i) (cap i) x.val) = val (crt q qpos qcop x) := by
    funext i
    simp only [val, crt_apply_val]
    exact (cappedVal_mod (hp i) (dvd_refl (q i)) x.val).symm
  let e : {x : Fin (∏ i, q i) // Good (fun i => cappedVal (p i) (cap i) x.val)} ≃
      {a : (∀ i, Fin (q i)) // Good (val a)} :=
    (crt q qpos qcop).subtypeEquiv fun x => by rw [hval]
  rw [Fintype.card_congr e, Fintype.card_subtype]
  let s := univ.filter (fun a => Good (val a))
  have hmaps : (s : Set (∀ i, Fin (q i))).MapsTo val (univ.filter Good) := by
    intro a ha
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp ha).2⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  apply Finset.sum_congr rfl
  intro v hv
  have hgood : Good v := (mem_filter.mp hv).2
  have hfiber : s.filter (fun a => val a = v) = univ.filter (fun a => val a = v) := by
    ext a
    simp only [s, mem_filter, mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨h ▸ hgood, h⟩⟩
  rw [hfiber, ← Fintype.card_subtype]
  let e' : {a : (∀ i, Fin (q i)) // val a = v} ≃
      {a : (∀ i, Fin (q i)) // ∀ i, cappedVal (p i) (cap i) (a i).val = v i} :=
    Equiv.subtypeEquivRight fun _ => funext_iff
  let e'' := Equiv.subtypePiEquivPi
    (p := fun i (a : Fin (q i)) => cappedVal (p i) (cap i) a.val = v i)
  rw [Fintype.card_congr (e'.trans e''), Fintype.card_pi]
  exact Finset.prod_congr rfl fun i _ => card_cappedVal (hp i) (v i)

/-- Count good residue classes directly in one period of natural numbers. -/
theorem card_good_range (p cap : ι → ℕ) (hp : ∀ i, (p i).Prime) (hd : Function.Injective p)
    (Good : (∀ i, Fin (cap i + 1)) → Prop) [DecidablePred Good] :
    ((range (∏ i, p i ^ cap i)).filter (fun n => Good (fun i => cappedVal (p i) (cap i) n))).card =
      ∑ v ∈ univ.filter Good, ∏ i, stateCount (p i) (cap i) (v i).val :=
  (card_fin_filter _ _).symm.trans (card_good p cap hp hd Good)

omit [DecidableEq ι] in
/-- A condition on all capped valuations is periodic modulo the joint period. -/
theorem good_mod_iff (p cap : ι → ℕ) (hp : ∀ i, (p i).Prime)
    (Good : (∀ i, Fin (cap i + 1)) → Prop) (n : ℕ) :
    Good (fun i => cappedVal (p i) (cap i) (n % (∏ j, p j ^ cap j))) ↔
      Good (fun i => cappedVal (p i) (cap i) n) := by
  have h i : p i ^ cap i ∣ ∏ j, p j ^ cap j := Finset.dvd_prod_of_mem _ (mem_univ i)
  simp only [cappedVal_mod (hp _) (h _)]

end CRT

section Weighted

/-- Evaluate a function over tuples, weighted by the product of the coordinate multiplicities. -/
def mass {n : ℕ} {α : Fin n → Type*} [∀ i, Fintype (α i)]
    (w : ∀ i, α i → ℕ) (f : (∀ i, α i) → ℕ) :=
  ∑ v, (∏ i, w i (v i)) * f v

/-- Splitting the last coordinate gives the same order as a left fold through the prime rows. -/
theorem mass_snoc {n : ℕ} {α : Fin (n+1) → Type*} [∀ i, Fintype (α i)]
    (w : ∀ i, α i → ℕ) (f : (∀ i, α i) → ℕ) :
    mass w f = ∑ a : α (Fin.last n), w (Fin.last n) a *
      mass (fun i : Fin n => w i.castSucc) (fun v => f (Fin.snoc v a)) := by
  classical
  unfold mass
  rw [← (Fin.snocEquiv α).sum_comp, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v _
  simp only [Fin.snocEquiv_apply, Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
  ac_rfl

/-- Total weight of the state vectors whose scores sum to at least the threshold. -/
def thresholdMass {n : ℕ} {α : Fin n → Type*} [∀ i, Fintype (α i)]
    (w s : ∀ i, α i → ℕ) (k : ℕ) : ℕ :=
  mass w (fun v => if k ≤ ∑ i, s i (v i) then 1 else 0)

theorem thresholdMass_zero {α : Fin 0 → Type*} [∀ i, Fintype (α i)]
    (w s : ∀ i, α i → ℕ) (k : ℕ) :
    thresholdMass w s k = if k = 0 then 1 else 0 := by
  classical
  simp [thresholdMass, mass]

/-- Turning a threshold into a remaining threshold gives the convolution used by the
certificate's finite table. This identity never enumerates a whole period. -/
theorem thresholdMass_snoc {n : ℕ} {α : Fin (n+1) → Type*} [∀ i, Fintype (α i)]
    (w s : ∀ i, α i → ℕ) (k : ℕ) :
    thresholdMass w s k = ∑ a : α (Fin.last n), w (Fin.last n) a *
      thresholdMass (fun i : Fin n => w i.castSucc) (fun i : Fin n => s i.castSucc)
        (k - s (Fin.last n) a) := by
  classical
  unfold thresholdMass
  rw [mass_snoc]
  apply Finset.sum_congr rfl
  intro a _
  congr 2
  funext v
  simp only [Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, Nat.sub_le_iff_le_add]

/-- Count a threshold depending on the head valuations, with the tail certified by
a sum of integer scores. The right side matches the two stages of the certificate. -/
theorem card_threshold_range {h t : ℕ} (p cap : Fin h ⊕ Fin t → ℕ)
    (hp : ∀ i, (p i).Prime) (hd : Function.Injective p)
    (need : (∀ i : Fin h, Fin (cap (.inl i) + 1)) → ℕ)
    (score : ∀ i : Fin t, Fin (cap (.inr i) + 1) → ℕ) :
    ((range (∏ j, p j ^ cap j)).filter (fun n =>
      need (fun i => cappedVal (p (.inl i)) (cap (.inl i)) n) ≤
        ∑ i, score i (cappedVal (p (.inr i)) (cap (.inr i)) n))).card =
    mass (fun (i : Fin h) (e : Fin (cap (.inl i) + 1)) =>
      stateCount (p (.inl i)) (cap (.inl i)) e.val) (fun head =>
        thresholdMass (fun (i : Fin t) (e : Fin (cap (.inr i) + 1)) =>
          stateCount (p (.inr i)) (cap (.inr i)) e.val) score (need head)) := by
  classical
  let α (j : Fin h ⊕ Fin t) := Fin (cap j + 1)
  let G (v : ∀ j, α j) := need (fun i => v (.inl i)) ≤ ∑ i, score i (v (.inr i))
  rw [card_good_range p cap hp hd G, Finset.sum_filter]
  rw [← (Equiv.sumPiEquivProdPi α).symm.sum_comp, Fintype.sum_prod_type]
  unfold thresholdMass mass
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  simp [Fintype.prod_sum_type, Equiv.sumPiEquivProdPi, mul_ite]

/-- The product valuation weights partition all residue classes in the period. -/
theorem total_weight {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p cap : ι → ℕ) (hp : ∀ i, (p i).Prime) (hd : Function.Injective p) :
    (∑ v : ∀ i, Fin (cap i + 1), ∏ i, stateCount (p i) (cap i) (v i).val) =
      ∏ i, p i ^ cap i := by
  simpa using (card_good_range p cap hp hd (fun _ => True)).symm

/-- Multiplying row polynomials packs the weighted tuple scores as digits. The offset may
depend on the complete head tuple, whereas each tail score depends on its own coordinate. -/
theorem packed_weight {H T : Type*} [Fintype H] [Fintype T] [DecidableEq H] [DecidableEq T]
    (α : H ⊕ T → Type*) [∀ i, Fintype (α i)] (w : ∀ i, α i → ℕ)
    (offset : (∀ i : H, α (.inl i)) → ℕ) (score : ∀ i : T, α (.inr i) → ℕ) (B : ℕ) :
    (∑ v : ∀ i, α i, (∏ i, w i (v i)) *
      B ^ (offset (fun i => v (.inl i)) + ∑ i, score i (v (.inr i)))) =
    (∑ head : ∀ i : H, α (.inl i), (∏ i, w (.inl i) (head i)) * B ^ offset head) *
      (∏ i : T, ∑ e : α (.inr i), w (.inr i) e * B ^ score i e) := by
  classical
  rw [← (Equiv.sumPiEquivProdPi α).symm.sum_comp, Fintype.sum_prod_type, Finset.sum_mul,
    Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  simp [Fintype.prod_sum_type, Equiv.sumPiEquivProdPi, pow_add, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, mul_assoc, mul_left_comm, mul_comm]

end Weighted

end A302993CRT

/- The periodic sieve follows the certificate in the team proof of A180481.R1.H1. -/
namespace A302993Prime

private def periodMask (d : ℕ) := (2^(d*(50001/d+1))-1)/(2^d-1)
private def periods := (List.range 222).map (fun i => i+2)
private def checks (d : ℕ) := decide (0 < d ∧
  periodMask d % 2^d = 1 ∧
  (periodMask d >>> d) % 2^(50001-d) = periodMask d % 2^(50001-d))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1800000 in
private theorem allPeriods : periods.all checks = true := by decide +kernel

private theorem marks (d : ℕ) (hd : d ∈ periods) (n : ℕ) (hn : n < 50001) :
    (periodMask d).testBit n = true ↔ d ∣ n := by
  obtain ⟨hp, hlow, hshift⟩ : 0 < d ∧ periodMask d % 2^d = 1 ∧
      (periodMask d >>> d) % 2^(50001-d) = periodMask d % 2^(50001-d) :=
    of_decide_eq_true (List.all_eq_true.mp allPeriods d hd)
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases ht : n < d
    · have h := congrArg (fun w : ℕ => w.testBit n) hlow
      simp only [Nat.testBit_mod_two_pow, ht, decide_true, Bool.true_and] at h
      rw [h, Nat.testBit_one_eq_true_iff_self_eq_zero]
      constructor
      · rintro rfl
        exact dvd_zero _
      · intro hv
        by_contra hn'
        have := Nat.le_of_dvd (Nat.pos_of_ne_zero hn') hv
        omega
    · have hb : n-d < 50001-d := by omega
      have h := congrArg (fun w : ℕ => w.testBit (n-d)) hshift
      simp only [Nat.testBit_mod_two_pow, hb, decide_true, Bool.true_and, Nat.testBit_shiftRight,
        Nat.add_sub_of_le (show d ≤ n by omega)] at h
      rw [h, ih (n-d) (by omega) (by omega), Nat.dvd_sub_iff_left (by omega) (dvd_refl d)]

private def unionMask : List ℕ → ℕ
  | [] => 0
  | d :: ds => periodMask d ||| unionMask ds

private theorem union_spec (ds : List ℕ) (n : ℕ) :
    (unionMask ds).testBit n = true ↔ ∃ d ∈ ds, (periodMask d).testBit n = true := by
  induction ds with
  | nil => simp [unionMask]
  | cons d ds ih => simp [unionMask, ih]

def primeBits : ℕ := 0x828000000020008a00828000000800208000200800808008820028800000200828008000800200020028800000820800200820000000008028020a08000008000220008808000220020a00028000028800000828000008020000a00020200000008008828200020a00200008000a20208000020020020008228008020800a00020000208000000000800020800a00a00800000a20200800828008220800028000000000000a20020028000008808000220000808000028208800000208828200800200200000228020008008000200220000028008000200800800808000200000220808000820000008028020000800820000020000208200000000220208008808200020808000020020020008200008028020800a00000000a20000228028000200000a20008020800200808020020800008020820208220800000008000200800a00800028200008028008000020208220808020000800200020008000200000020028820208808000208000000a08020000020000220000000020000020008000200200200820200000a00a08800000000a00208800008800008008828000800208820008000200a00020808020000008008808020020800208828000000800800020000000a00200800028200000828020000020200800008008a00800020820200000008828000200200a00000820000000200808008220800000000000208000208020020208a20000000008008820800200000008020800220808000200800020008028000200220020200800008208020000000000820800200800200200020000a20200a00800220200008800800200000000208028000200000a08828000000008200020200000000020800008800808820008008020200020808008000808800008020020200228000200200200008028008800000208820200a20000000808000800208228008008220808000000220000000200000020a00800208000000000000020028228820200000020008a00200808008000000a08808020028000800820020028220000208800220a00808020000200000a00000800200000000000020228a20000820000000220800008000020200a00020800228020800a20000000a00000200008008200000208020008000808a08000000000000008028200000808008020000020008000820020020000808000200020008020000008800a00200008200800200800820200820208000028000000008820028020200000220800208000808200808020a20208200800020a00000008000020020a00200000200000200808800208a20808220000028820800820008020020808000808200a00000200008008a00200220828020020000808000000200208028020000800008a20008000a00200a20820008000808220808000800a08000000220200000208028000020200800000008200200808820008220a08220008000000208800028208000800800800200800000028008028200000208020200000000800020020820008028820200a00208a00020020a00800220000000220000208808000820800020000200200200820800000820008800800228200208820020008000808808008000000200a20000000000000a00800020020808200008000800a00800808208800800800000228800000000800000220808000000000000208200000200220800020000220020208028000028800800820800000800000a08000220000208808000200020200000020008820208200828028200000808008020200200020808020800000808808000000808800800000200208008020000200a08800000000200808800008020020008028808000a00008220020200000000008028228020200808020000a20000820008208820200800000008a00008800000200020800820000200a20008008000208200800820020000800808000800028020208028808200020a00028008020000a08020000028220008000000000200000000028228000800000000200020800008000228220008800820200200000a08008000220208200800220000000820000000800200020808000000800228800008820800000000008020200808020208000800028008000a00000000800000020000828000000820208020008008000a00828820028020200208820220800008000820000800200200008020a20000a00020228000000220000200800008200028020200800800008000820000200800000220200800028200820000820000008800a08820028008020800200800200200200028828008200200800020220020808208000200820200000808008800808808020028800000220008228020800020000000000208020000200a00000820808200020208008020020020200008800000200800208000028020008020820000020000228808200820208008000200800800a00008020800800a08000020a20000008008208000a00000000000020800000000000020008228000220000008228820028000800000020028020008800820200200008020008008820800008028008020800000820000200000008008220200200208808020a00200828000008800000000020000a00200800008200020008208000028a00000800800000200008a00808020200008020808208000a00008000208800a08000000020820000828028008800a00200008020200008000020028200800200808200a20008020828200000800228000000800800a00820028800000000000000220000828008000020000000820000220808008000220000808208000028000a00208000228020a00800020200800000800000008220208a20028028220208000800220200008020808020220000000800220800800200008228800a00208020028000000000800000800808808028000200a00000008208000808028000220020208020008208800a00200028200020a00000800020000008828000000a20208808000020000000a20800208000000020800200200a08000808220a00000228000008820800800800000a00208028020000220a08820020008a00208a00000000220800220000200800a08020008000a00000a00008020820208a08000028000208008020200820000000000008000808020008028000000200008200000a00008020028a00000800800008820208000800008200008020800008a00800228000020220200000000000000000228808000020000220828008000000208808228020808800000220a20000828808000a00000008028020800800820008200000008208000020220800008000200200a00828028020020208000020200820000000800208820200208020020820800000000200020000a20008020020200228000028000200008800000800a00000800008200008820800200000a00820020000800808200820020200000a20008220820a00008008008000200028000020800000800800008220000000028208800800220008000800200000028200200008200000000800a08000020220000800800820228000000208800000200008020000200820208008028028800008000808208000808200800020000808008020028200800820800208020a08000020000020008800000208a20200000008000200200020820020200000808808000820000220800220000800828000020800808200800020a20208008828008820800828008028220000220008200020008000808220000a08020800000000a00000008028020208a00000000000200808020000a00008008000000800a00a00820020020800008808000220008000820208a00000a00020200800000008800008820208828008208800a08a20000000220a00020000208000800208000000a00000008028028000200000828000020200208800028020000000820000020200000008000a20800820028000000800208008000000008000800028800800220828000800800208000208200000828800008200008028028000a00200820020200200008200008000020a08228028208a00200000820208000000208000200220000800000200220200800008020020808200808208000800200808000220200220000008a00a00200800020800208208020200200000828808000800000020020020220008a00020020000808828008200800200020800028200000800028200000808800820200020008020008208020008820020020a00208a00020000220008000000000000a08220808000800a00008000208020208800020028a00000000020208820200800000020800a08020800008220800200800200020000228000200000200a08800200800008a00800020020000808820000200200820020008800200020000020020808208008000000808008000200000800008800208020200800020220000008800028208000800828008000020200200000000200000008808020800008200028020000800220020228820808208020020800208800820200220800200000020020a00820808220020000028808200200200020820208a00000800000028020a08000000228800208820020008a20200a08000020020000020008008000800200008000000a00200008208200800228008020000800000800020a20200020808000800800200008008200808a20028028220808020000200a00008200020008200000208028200000000208800008820200008028008220200a08008020000808a00028200000000028800020a00800008020000a00200020820200000200208020028000208000000008800808a28008008000200000000220000800a20800220800a00028008208800800a08800200820800200020000820200008000200200808808028000220008800800208020800a00800200200008020020028000000228028028020208a00000020a20008828820008000000020008008220808a00000008200008a20000000820200000800008200800028808020820208800020008200200000828000000808a28020000a00008800808020200008a00808200020200000000028000200028008228800800a00800200200008000028008000800820000000800a08020020028000008a00000000a00800008808220000200a20820208800000200800020200200028008000200008220020028800208220820020000808008800020a00800228008200a00200200808200000a00000820200a00000820020200020008828008008020200a00820000200000000000020820008208008200a00800000820020820a08200820228a20008008828200000000020008020200200020808020020800828800000a00008200028000200000000828220000800208000220200000820008008000000a28008000000200800008000000008220800200020208008008200200800808020000020000200000208800000020028000a20008020020000220808820800200220000808800200200200028820028000200228000220820800808020020000208028828000020200200028028a00000020000028220800a00008020a00a08008020000800800a00800008000a08000020028020200020800000a00200a00000008800200a00028220000800800008020020a08208800020800800a00020228820000808020208220000828000000020000808000028800a08000808000020008200808200020000020820228200800020828000800008208820000a00208808000000800a08008000008000008800820020000008828000200220a00028008008800000020820208000200800000208220000028800208220800000020020a00200820008000200000020800220000a08200000228800000000028008000808208800228a20000020000008200800028008000020008820820028220000800000000820208208800208200200a28800000000008808820028a00200800820000a00200808020008000800220000208200808800800200200808220028020000a00820808028020a08800020208020000820800200200200a08020008200808220020200000800220000000800200208808020800000208808028000808008820200020008808808208220808220008000800200220008228200000028000000a20a08220008000800200800020028020808808820028000200000820008a00008020020000000a08000020008020000220008220800000000800008a00800208000220000a00a00000008800000028020208a00008a20008000200a00000808020200008a08000020a00a00228828020000200020808200020800200800200020008020008008020208208020000220800a00020008000000a08800220020800000808020200200a00000008820808808800008200208820000000800208220000028a00008820808200200008a08808220000000020020020a00200808020000820008800020200820200008008208220000828020020820200020828008020808208808200020800220020220200800a20000008800208000020020220208028028008000808200000000a20208000008228220000028000020a20000008800008200a00820028208800208200800008800000828820208200208a00000000800800a00028020220000200000200220000220808000000a00000808000820a08008800008820008008008200800200028000020220800800808200220808800000200020000228028020000800a20000208800a00a00800008000008020808200020200a00000020800a08000828208020800000008020200800020008220800a00008800008820800808800208220200000808000000a00020028008020008a20000228000000808000020020008228020200a00200028808208800008008000200220208808028200000808828008028200000a00000028000000020800020200a08000820008800800a08008220020808008820028000208820028000020200a00020020800a08820020008000000008808200200800208008208a00000a28028200820800208000020a20008808000200a20000200028008200208800820200220800220800020800800000808020a00200028828000000a08008020220800000020800008a00200a08028008800008800020208220800820808220220208000820028800200a00020200800008a00820200200000000820008800a08800000028020208020000020020800228800220800008228028020000800808820008000008208020228200200820008000020a00020000000800a00220808008200008a20800200200208200000220000000a20020008820008808820220000208800020008800a08220028028220208200808028220000a08000200020800020000020000a00028020028020008000000208820200828800208020000808000028200208000008020020008800808200220808208828028000000208808000800a08200020228800008028028000a00000220008020a00a00820028200020000800808000220a08028800020200000008020220000a00000820000020200820828200820208208028008020a08200800020220808a00000200800808028020200200a00820800208820200008800008200000020008008800008200028028220a08800820208200808800000020a20000208020220800200a28828000800000008020220820000008828008a00008a08000020a20800a20808208200000008800200800208200028200200000228800020020200808800208000000820828008220000808008000a00a08820800228020808228008020800200208020000000800220028228800000808000220a00008008008200820a08a00020000820808000820028000008a20800200a00008208820000a00200208000200820200a00800000020208028028200a00a00a08020000020000a20008228000800828008200020a00000828208a00200000800008800a08a08800020220008028800200a00008220008028200000820808020220800228008000820808220800200a00800a00828228020800808000028a20200020000208000a00028028008800a08820828000000800a28000020220208008820028800000200028020000208800820020220008808028000000a08220008008020208200808000220808220008000a20a00200800220200a00828808228820808a00800200220200028008000020a08808020000800000220808008220008208008220a20800208828200000a00220820228000808a00020208800000800020200a20a00028008028a00208020008028020808a20808200000a00028000208200200a28820008000808008020028820000820820200a00200a20000028820000200828228220008808808220800808008008228a00800828808228800200800020208200000000828008a20a08a00008020020a08220020208200808028000020820208228800020a00a00828028220020808208800208220200808800008a20008a20008028a00a00200800220220808820808020200808220028208a00800a20828208020a08200820000a00208808808008a20208828028020220208820808228020800228800200a20a08208028228800800a28028208820a00a08800228a20208828828208a20a08a28ac

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1800000 in
private theorem sieve_eq : primeBits >>> 224 =
    (((2^50001-1) ^^^ (unionMask periods % 2^50001)) >>> 224) := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1800000 in
theorem primeBits_spec (n : ℕ) (hb : n ≤ 50000) : primeBits.testBit n = true ↔ n.Prime := by
  have hb' : n < 50001 := by omega
  by_cases h : n < 224
  · have ht : ∀ i : Fin 224, primeBits.testBit i.val = true ↔ i.val.Prime := by decide +kernel
    exact ht ⟨n,h⟩
  have he := congrArg (fun w : ℕ => w.testBit (n-224)) sieve_eq
  simp only [Nat.testBit_shiftRight, Nat.add_sub_of_le (show 224 ≤ n by omega),
    Nat.testBit_xor, Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one, hb', decide_true,
    Bool.true_and, Bool.true_xor] at he
  rw [he, Bool.not_eq_true']
  have hperiod (d : ℕ) : d ∈ periods ↔ 2 ≤ d ∧ d ≤ 223 := by
    simp only [periods, List.mem_map, List.mem_range]
    constructor
    · rintro ⟨x,hx,rfl⟩
      omega
    · rintro ⟨hx,hy⟩
      exact ⟨d-2, by omega, by omega⟩
  constructor
  · intro hv
    apply Nat.prime_def_le_sqrt.mpr
    refine ⟨by omega, ?_⟩
    intro d hd hle hdiv
    have hroot : n.sqrt < 224 := Nat.sqrt_lt.mpr (by omega)
    have hm := (hperiod d).mpr ⟨hd,by omega⟩
    have ht := (union_spec periods n).mpr ⟨d,hm,(marks d hm n hb').mpr hdiv⟩
    simp_all
  · intro hp
    cases hv : (unionMask periods).testBit n with
    | false => rfl
    | true =>
      obtain ⟨d,hd,hh⟩ := (union_spec periods n).mp hv
      have hl := (hperiod d).mp hd
      have h1 := Nat.prime_def_lt.mp hp |>.2 d (by omega) ((marks d hd n hb').mp hh)
      omega

end A302993Prime

open Filter Finset

namespace A302993Upper

/-- Every integer counted by the original predicate maps to its residue and block number. -/
theorem count_le_blocks (good residue : ℕ → Prop) [DecidablePred good] [DecidablePred residue]
    {M X : ℕ} (hgood : ∀ a, good a → residue (a % M)) (hm : 0 < M) :
    ((range X).filter good).card ≤ ((range M).filter residue).card * (X / M + 1) := by
  let pair : ℕ → ℕ × ℕ := fun a => (a % M, a / M)
  rw [← card_range (X / M + 1), ← card_product]
  apply card_le_card_of_injOn pair
  · intro a ha
    obtain ⟨haX, hg⟩ := mem_filter.mp ha
    apply mem_product.mpr
    exact ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hm), hgood _ hg⟩,
      mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (mem_range.mp haX).le))⟩
  · intro a _ b _ h
    have hm' : a % M = b % M := congrArg Prod.fst h
    have hd : a / M = b / M := congrArg Prod.snd h
    calc
      a = a % M + M * (a / M) := (Nat.mod_add_div a M).symm
      _ = b % M + M * (b / M) := by rw [hm', hd]
      _ = b := Nat.mod_add_div b M

/-- A strict upper bound on the residue fraction absorbs the incomplete final period. -/
theorem eventually_pow_upper (good residue : ℕ → Prop)
    [DecidablePred good] [DecidablePred residue] {M : ℕ} {c : ℝ}
    (hgood : ∀ a, good a → residue (a % M)) (hm : 0 < M)
    (hc : (((range M).filter residue).card : ℝ) / M < c) :
    ∀ᶠ n : ℕ in atTop, (((range (10 ^ n)).filter good).card : ℝ) ≤ c * (10 : ℝ) ^ n := by
  let A := ((range M).filter residue).card
  let d : ℝ := (A : ℝ) / M
  have hd : 0 < c - d := sub_pos.mpr hc
  have hm' : (0 : ℝ) < M := by exact_mod_cast hm
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt ((A : ℝ) / (c - d)) (by norm_num : (1 : ℝ) < 10)
  refine eventually_atTop.mpr ⟨N, fun n hn => ?_⟩
  have hδ : (A : ℝ) ≤ 10 ^ n * (c - d) :=
    (div_le_iff₀ hd).mp (hN.le.trans (pow_le_pow_right₀ (by norm_num) hn))
  have hcount : (((range (10 ^ n)).filter good).card : ℝ) ≤
      (A : ℝ) * (((10 ^ n / M : ℕ) : ℝ) + 1) := by
    exact_mod_cast count_le_blocks good residue (X := 10 ^ n) hgood hm
  have hdiv : (((10 ^ n / M : ℕ) : ℝ)) ≤ (10 : ℝ)^n / M := by
    apply (le_div_iff₀ hm').mpr
    exact_mod_cast Nat.div_mul_le_self (10^n) M
  calc
    _ ≤ (A : ℝ) * (((10^n / M : ℕ) : ℝ) + 1) := hcount
    _ ≤ (A : ℝ) * ((10 : ℝ)^n / M + 1) :=
      mul_le_mul_of_nonneg_left (add_le_add_left hdiv 1) (by positivity)
    _ = d * (10 : ℝ)^n + A := by dsimp [d]; ring
    _ ≤ _ := by linarith only [hδ]

end A302993Upper

namespace A302993Upper

open Finset A302993CRT

noncomputable def factor (p e : ℕ) : ℝ := if e = 0 then 1 else 1 + 1 / (p : ℝ)^e

theorem one_le_factor (p e : ℕ) : 1 ≤ factor p e := by
  unfold factor
  split
  · exact le_rfl
  · exact le_add_of_nonneg_right (by positivity)

/-- At each actual prime divisor of m the capped factor dominates its true factor. -/
theorem product_le_capped (m bound : ℕ) (primes : Finset ℕ) (cap : ℕ → ℕ)
    (hm : 0 < m) (hc : ∀ p ∈ primes, 0 < cap p)
    (hcover : ∀ p, p.Prime → p ≤ bound → p ∈ primes) :
    (∏ p ∈ m.primeFactors.filter (fun p => p ≤ bound), (1 + 1 / (p : ℝ)^m.factorization p)) ≤
      ∏ p ∈ primes, factor p (cappedVal p (cap p) m).val := by
  classical
  let small := m.primeFactors.filter (fun p => p ≤ bound)
  have hsub : small ⊆ primes := by
    intro p hp
    obtain ⟨h1, h2⟩ := mem_filter.mp hp
    exact hcover p (Nat.prime_of_mem_primeFactors h1) h2
  calc
    _ ≤ ∏ p ∈ small, factor p (cappedVal p (cap p) m).val := by
      apply prod_le_prod (fun _ _ => by positivity)
      intro p hp
      have hf := (mem_filter.mp hp).1
      have hp1 := Nat.prime_of_mem_primeFactors hf
      have hfact := hp1.factorization_pos_of_dvd hm.ne' (Nat.dvd_of_mem_primeFactors hf)
      have hcap := hc p (hsub hp)
      have he : (cappedVal p (cap p) m).val = min (cap p) (m.factorization p) := by
        simp only [cappedVal, if_neg hm.ne']
      have hmin : 0 < min (cap p) (m.factorization p) := lt_min hcap hfact
      rw [he, factor, if_neg hmin.ne']
      apply add_le_add_right
      apply one_div_le_one_div_of_le (pow_pos (by exact_mod_cast hp1.pos) _)
      exact pow_le_pow_right₀ (by exact_mod_cast hp1.one_le) (min_le_right ..)
    _ ≤ _ := prod_le_prod_of_subset_of_one_le hsub
      (fun p _ => zero_le_one.trans (one_le_factor p _))
      (fun p _ _ => one_le_factor p _)

/-- A strict product inequality forces the certified integral score past the head threshold. -/
theorem scores_reach_threshold {m bound threshold : ℕ} {base : ℝ}
    (head tail : Finset ℕ) (disjoint : Disjoint head tail) (cap score : ℕ → ℕ)
    (hm : 0 < m) (hbase : 1 ≤ base) (hc : ∀ p ∈ head ∪ tail, 0 < cap p)
    (hcover : ∀ p, p.Prime → p ≤ bound → p ∈ head ∪ tail)
    (hrow : ∀ p ∈ tail, factor p (cappedVal p (cap p) m).val ≤ base ^ score p)
    (hhead : 0 < threshold →
       (∏ p ∈ head, factor p (cappedVal p (cap p) m).val) * base ^ (threshold - 1) ≤ 199/100)
    (hexceeds : (199/100 : ℝ) < ∏ p ∈ m.primeFactors.filter (fun p => p ≤ bound),
        (1 + 1 / (p : ℝ)^m.factorization p)) : threshold ≤ ∑ p ∈ tail, score p := by
  by_contra! hlt
  have ht := (hexceeds.trans_le (product_le_capped m bound (head ∪ tail) cap hm hc hcover))
  rw [prod_union disjoint] at ht
  have ht' : (∏ p ∈ tail, factor p (cappedVal p (cap p) m).val) ≤
      base ^ (threshold - 1) := by
    calc
      _ ≤ ∏ p ∈ tail, base ^ score p :=
        prod_le_prod (fun p _ => zero_le_one.trans (one_le_factor p _)) hrow
      _ = base ^ (∑ p ∈ tail, score p) := prod_pow_eq_pow_sum ..
      _ ≤ _ := pow_le_pow_right₀ hbase (by omega)
  have hpos : 0 ≤ ∏ p ∈ head, factor p (cappedVal p (cap p) m).val :=
    prod_nonneg fun p _ => zero_le_one.trans (one_le_factor p _)
  exact (not_lt_of_ge (hhead (by omega))) (ht.trans_le (mul_le_mul_of_nonneg_left ht' hpos))

end A302993Upper

namespace A302993UpperNumeric

structure Row where
  p : Nat
  extras : List Nat
  deriving Inhabited

def Row.cap (r : Row) : Nat := r.extras.length + 1

def Row.score (r : Row) (e : Nat) : Nat :=
  if e = 0 then 0 else r.extras[e-1]?.getD 1

def Row.q (r : Row) : Nat := r.p ^ r.cap

def smallRows : Array Row :=

#[
  ⟨7, [35, 6]⟩, ⟨11, [23, 3]⟩, ⟨13, [20, 2]⟩, ⟨17, [15]⟩, ⟨19, [14]⟩,
  ⟨23, [11]⟩, ⟨29, [9]⟩, ⟨31, [9]⟩, ⟨37, [7]⟩, ⟨41, [7]⟩,
  ⟨43, [6]⟩, ⟨47, [6]⟩, ⟨53, [5]⟩, ⟨59, [5]⟩, ⟨61, [5]⟩,
  ⟨67, [4]⟩, ⟨71, [4]⟩, ⟨73, [4]⟩, ⟨79, [4]⟩, ⟨83, [4]⟩,
  ⟨89, [3]⟩, ⟨97, [3]⟩, ⟨101, [3]⟩, ⟨103, [3]⟩, ⟨107, [3]⟩,
  ⟨109, [3]⟩, ⟨113, [3]⟩, ⟨127, [3]⟩, ⟨131, [2]⟩, ⟨137, [2]⟩,
  ⟨139, [2]⟩, ⟨149, [2]⟩, ⟨151, [2]⟩, ⟨157, [2]⟩, ⟨163, [2]⟩,
  ⟨167, [2]⟩, ⟨173, [2]⟩, ⟨179, [2]⟩, ⟨181, [2]⟩, ⟨191, [2]⟩,
  ⟨193, [2]⟩, ⟨197, [2]⟩, ⟨199, [2]⟩, ⟨211, [2]⟩, ⟨223, [2]⟩,
  ⟨227, [2]⟩, ⟨229, [2]⟩, ⟨233, [2]⟩, ⟨239, [2]⟩, ⟨241, [2]⟩,
  ⟨251, [2]⟩]

def maskGood (p : ℕ) : Bool := decide (7 ≤ p) && A302993Prime.primeBits.testBit p
def segment (lo len : ℕ) : List ℕ := (List.range' lo len).filter maskGood
def primes0 : Array Nat := (segment 257 620).toArray

def primes1 : Array Nat := (segment 877 690).toArray

def primes2 : Array Nat := (segment 1567 742).toArray

def primes3 : Array Nat := (segment 2309 758).toArray

def primes4 : Array Nat := (segment 3067 786).toArray

def primes5 : Array Nat := (segment 3853 810).toArray

def primes6 : Array Nat := (segment 4663 840).toArray

def primes7 : Array Nat := (segment 5503 820).toArray

def primes8 : Array Nat := (segment 6323 870).toArray

def primes9 : Array Nat := (segment 7193 888).toArray

def primes10 : Array Nat := (segment 8081 852).toArray

def primes11 : Array Nat := (segment 8933 854).toArray

def primes12 : Array Nat := (segment 9787 900).toArray

def primes13 : Array Nat := (segment 10687 946).toArray

def primes14 : Array Nat := (segment 11633 884).toArray

def primes15 : Array Nat := (segment 12517 900).toArray

def primes16 : Array Nat := (segment 13417 984).toArray

def primes17 : Array Nat := (segment 14401 870).toArray

def primes18 : Array Nat := (segment 15271 870).toArray

def primes19 : Array Nat := (segment 16141 996).toArray

def primes20 : Array Nat := (segment 17137 924).toArray

def primes21 : Array Nat := (segment 18061 1018).toArray

def primes22 : Array Nat := (segment 19079 932).toArray

def primes23 : Array Nat := (segment 20011 970).toArray

def primes24 : Array Nat := (segment 20981 900).toArray

def primes25 : Array Nat := (segment 21881 972).toArray

def primes26 : Array Nat := (segment 22853 948).toArray

def primes27 : Array Nat := (segment 23801 998).toArray

def primes28 : Array Nat := (segment 24799 994).toArray

def primes29 : Array Nat := (segment 25793 938).toArray

def primes30 : Array Nat := (segment 26731 1042).toArray

def primes31 : Array Nat := (segment 27773 930).toArray

def primes32 : Array Nat := (segment 28703 1020).toArray

def primes33 : Array Nat := (segment 29723 1058).toArray

def primes34 : Array Nat := (segment 30781 970).toArray

def primes35 : Array Nat := (segment 31751 968).toArray

def primes36 : Array Nat := (segment 32719 928).toArray

def primes37 : Array Nat := (segment 33647 1026).toArray

def primes38 : Array Nat := (segment 34673 1080).toArray

def primes39 : Array Nat := (segment 35753 986).toArray

def primes40 : Array Nat := (segment 36739 952).toArray

def primes41 : Array Nat := (segment 37691 1092).toArray

def primes42 : Array Nat := (segment 38783 1016).toArray

def primes43 : Array Nat := (segment 39799 1054).toArray

def primes44 : Array Nat := (segment 40853 998).toArray

def primes45 : Array Nat := (segment 41851 900).toArray

def primes46 : Array Nat := (segment 42751 1138).toArray

def primes47 : Array Nat := (segment 43889 990).toArray

def primes48 : Array Nat := (segment 44879 1092).toArray

def primes49 : Array Nat := (segment 45971 1086).toArray

def primes50 : Array Nat := (segment 47057 1016).toArray

def primes51 : Array Nat := (segment 48073 1036).toArray

def primes52 : Array Nat := (segment 49109 892).toArray

def blocks : Array (Array Nat) := #[
  primes0, primes1, primes2, primes3, primes4, primes5, primes6, primes7, primes8, primes9, primes10, primes11, primes12, primes13, primes14, primes15, primes16, primes17, primes18, primes19, primes20, primes21, primes22, primes23,
  primes24, primes25, primes26, primes27, primes28, primes29, primes30, primes31, primes32, primes33, primes34, primes35, primes36, primes37, primes38, primes39, primes40, primes41, primes42, primes43, primes44, primes45, primes46, primes47,
  primes48, primes49, primes50, primes51, primes52]

def bigRows : Array Row := blocks.flatten.map fun p => ⟨p, []⟩

def rows : Array Row := bigRows ++ smallRows

def thresholds : Array Nat := #[
  177, 130, 167, 175, 177, 177, 103, 56, 93, 101, 103, 103, 150, 103, 140, 148, 150, 150, 168, 121, 158, 166, 167, 168,
  174, 127, 164, 172, 173, 174, 176, 129, 166, 174, 176, 176, 177, 130, 167, 175, 176, 177, 177, 130, 167, 175, 176, 177,
  73, 26, 63, 71, 73, 73, 0, 0, 0, 0, 0, 0, 46, 0, 36, 44, 46, 46, 64, 17, 54, 62, 63, 64,
  70, 23, 60, 68, 69, 70, 72, 25, 62, 70, 72, 72, 73, 26, 63, 71, 72, 73, 73, 26, 63, 71, 72, 73,
  120, 73, 110, 118, 119, 120, 46, 0, 36, 44, 46, 46, 93, 46, 83, 91, 92, 93, 110, 64, 100, 108, 110, 110,
  117, 70, 107, 115, 116, 117, 119, 72, 109, 117, 118, 119, 119, 73, 109, 117, 119, 119, 120, 73, 110, 118, 119, 120,
  147, 100, 137, 145, 146, 147, 73, 26, 63, 71, 73, 73, 120, 73, 110, 118, 119, 120, 137, 91, 127, 135, 137, 137,
  144, 97, 134, 142, 143, 144, 146, 99, 136, 144, 145, 146, 146, 100, 136, 144, 146, 146, 147, 100, 137, 145, 146, 147,
  161, 115, 151, 159, 161, 161, 88, 41, 78, 86, 87, 88, 134, 88, 124, 132, 134, 134, 152, 105, 142, 150, 152, 152,
  158, 112, 148, 156, 158, 158, 160, 114, 150, 158, 160, 160, 161, 114, 151, 159, 161, 161, 161, 115, 151, 159, 161, 161,
  169, 122, 159, 167, 169, 169, 95, 49, 85, 93, 95, 95, 142, 95, 132, 140, 142, 142, 160, 113, 150, 158, 159, 160,
  166, 119, 156, 164, 166, 166, 168, 121, 158, 166, 168, 168, 169, 122, 159, 167, 168, 169, 169, 122, 159, 167, 169, 169,
  173, 126, 163, 171, 173, 173, 99, 52, 89, 97, 99, 99, 146, 99, 136, 144, 146, 146, 164, 117, 154, 162, 163, 164,
  170, 123, 160, 168, 169, 170, 172, 125, 162, 170, 172, 172, 173, 126, 163, 171, 172, 173, 173, 126, 163, 171, 173, 173,
  175, 128, 165, 173, 175, 175, 101, 54, 91, 99, 101, 101, 148, 101, 138, 146, 148, 148, 166, 119, 156, 164, 165, 166,
  172, 125, 162, 170, 171, 172, 174, 127, 164, 172, 174, 174, 175, 128, 165, 173, 174, 175, 175, 128, 165, 173, 174, 175,
  176, 129, 166, 174, 176, 176, 102, 55, 92, 100, 102, 102, 149, 102, 139, 147, 149, 149, 167, 120, 157, 165, 166, 167,
  173, 126, 163, 171, 172, 173, 175, 128, 165, 173, 175, 175, 176, 129, 166, 174, 175, 176, 176, 129, 166, 174, 175, 176,
  177, 130, 166, 174, 176, 176, 103, 56, 93, 101, 102, 103, 149, 103, 139, 147, 149, 149, 167, 120, 157, 165, 167, 167,
  173, 127, 163, 171, 173, 173, 175, 129, 165, 173, 175, 175, 176, 129, 166, 174, 176, 176, 176, 130, 166, 174, 176, 176]

def threshold (a b c : Nat) : Nat := thresholds[(a * 8 + b) * 6 + c]!

end A302993UpperNumeric

namespace A302993UpperNumeric

def precision : Nat := 2 ^ 35

def initialEntry (k : Nat) : Nat :=
  min precision ((15 * precision + 2 * 4^k - 1) / (2 * 4^k))

def initial : Array Nat := (Array.range 178).map initialEntry

def weight (p c e : Nat) : Nat := if e < c then (p-1) * p^(c-e-1) else 1

def entry (r : Row) (v : Array Nat) (k : Nat) : Nat :=
  let total := ((List.range (r.cap+1)).map fun e =>
    weight r.p r.cap e * v[k - r.score e]!).sum
  (total + r.q - 1) / r.q

def step (v : Array Nat) (r : Row) : Array Nat :=
  v.mapIdx fun k _ => entry r v k

def solve (rs : Array Row) : Array Nat := rs.foldl step initial

def largeProd (offset : Nat) : Nat :=
  (blocks.toList.map fun ps => (ps.toList.map fun p => p+offset).prod).prod

def headSum (u : Array Nat) : Nat :=
  ((List.range 10).map fun a => weight 2 9 a *
    ((List.range 8).map fun b => weight 3 7 b *
      ((List.range 6).map fun c => weight 5 5 c *
        u[threshold a b c]!).sum).sum).sum

end A302993UpperNumeric

namespace A302993UpperNumeric

/-- One rounded DP stage (as in `step`), with the 178 entries packed in 36-bit lanes. -/
def dpStep : Nat → Row → Nat
  | 0, _ => 0
  | V+1, r => (List.range 178).foldr (fun k acc => (((List.range (r.cap+1)).map fun e =>
      weight r.p r.cap e * (((V+1) >>> (36*(k - r.score e))) % 2^36)).sum + r.q - 1) / r.q + acc <<< 36) 0

def dpStages : Nat → List Row → List Nat
  | V, [] => [V]
  | V, r :: rs => V :: dpStages (dpStep V r) rs

def packed : Array Nat :=
  (dpStages ((List.range 178).foldr (fun k acc => initialEntry k + acc <<< 36) 0) smallRows.toList).toArray

def prob (i k : Nat) : Nat :=
  (packed[i]! >>> (36*k)) % (2^36)

def rowNumerator (i k : Nat) : Nat :=
  let r := smallRows[i]!
  ((List.range (r.cap+1)).map fun e => weight r.p r.cap e * prob i (k - r.score e)).sum

def cellOK (i k : Nat) : Bool :=
  decide (rowNumerator i k ≤ (smallRows[i]!).q * prob (i+1) k)

def rowOK (i : Nat) : Bool := (List.range 178).all (cellOK i)

def headTotal : Nat :=
  ((List.range 10).map fun a => weight 2 9 a *
    ((List.range 8).map fun b => weight 3 7 b *
      ((List.range 6).map fun c => weight 5 5 c *
        prob 51 (threshold a b c)).sum).sum).sum

end A302993UpperNumeric

open A302993UpperNumeric

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem certifiedRows : (List.range 51).all rowOK = true := by decide +kernel

open A302993UpperNumeric

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem moment_checked : 2 * largeProd 3 < 15 * largeProd 0 := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1200000 in
theorem initial_checked : (List.range 178).all (fun k => decide (initialEntry k ≤ prob 0 k)) = true := by decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1200000 in
theorem head_checked : 125 * headTotal < 9 * precision * (2^9 * 3^7 * 5^5) := by decide +kernel

open Finset A302993CRT

namespace A302993UpperDP

/-- Rounding a natural numerator up after division always majorizes the original numerator. -/
theorem le_mul_round_up (a q : ℕ) (hq : 0 < q) : a ≤ q * ((a + q - 1) / q) := by
  have h := Nat.div_add_mod (a + q - 1) q
  have hm := Nat.mod_lt (a + q - 1) hq
  omega

/-- A finite dynamic-programming table may round each update upwards.
Its entry bounds the exact weighted threshold count divided by the joint period.
Only thresholds up to the declared cutoff are needed. -/
theorem thresholdMass_le_of_rows {D T : ℕ} (u : ℕ → ℕ → ℕ)
    (hbase : ∀ k ≤ T, (if k = 0 then D else 0) ≤ u 0 k)
    {n : ℕ} {α : Fin n → Type*} [∀ i, Fintype (α i)]
    (q : Fin n → ℕ) (w s : ∀ i, α i → ℕ)
    (hrow : ∀ i : Fin n, ∀ k ≤ T,
      (∑ a, w i a * u i.val (k - s i a)) ≤ q i * u (i.val + 1) k)
    (k : ℕ) (hk : k ≤ T) :
    D * thresholdMass w s k ≤ (∏ i, q i) * u n k := by
  induction n generalizing k with
  | zero =>
    simpa [thresholdMass_zero, mul_ite] using hbase k hk
  | succ n ih =>
    let Q := ∏ i : Fin n, q i.castSucc
    let i := Fin.last n
    rw [thresholdMass_snoc, Fin.prod_univ_castSucc, Finset.mul_sum]
    calc
      _ ≤ ∑ a : α i, w i a * (Q * u n (k - s i a)) := by
        refine Finset.sum_le_sum fun a _ => ?_
        rw [mul_left_comm]
        apply Nat.mul_le_mul_left
        apply ih (fun j => q j.castSucc) (fun j => w j.castSucc) (fun j => s j.castSucc)
        · exact fun j => hrow j.castSucc
        · exact (Nat.sub_le _ _).trans hk
      _ = Q * (∑ a : α i, w i a * u n (k - s i a)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro a _
        ac_rfl
      _ ≤ Q * (q i * u (n + 1) k) := Nat.mul_le_mul_left _ (hrow i k hk)
      _ = _ := (Nat.mul_assoc ..).symm

/-- Integrating the conditional tail bound against the head valuation weights preserves it. -/
theorem scale_mass_le {h D Q : ℕ} {α : Fin h → Type*} [∀ i, Fintype (α i)]
    (w : ∀ i, α i → ℕ) (f g : (∀ i, α i) → ℕ) (hf : ∀ v, D * f v ≤ Q * g v) :
    D * mass w f ≤ Q * mass w g := by
  unfold mass
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro v _
  rw [mul_left_comm D, mul_left_comm Q]
  exact Nat.mul_le_mul_left _ (hf v)

end A302993UpperDP

open Finset A302993CRT A302993UpperDP

namespace A302993UpperDP

/-- Product of the local exponential moments bounds the mass above a score threshold. -/
theorem exponential_moment {n : ℕ} {α : Fin n → Type*} [∀ i, Fintype (α i)]
    (w s : ∀ i, α i → ℕ) {b : ℕ} (hb : 0 < b) (k : ℕ) :
    b ^ k * thresholdMass w s k ≤ ∏ i, ∑ a, w i a * b ^ s i a := by
  classical
  unfold thresholdMass mass
  rw [Finset.mul_sum, Fintype.prod_sum]
  apply Finset.sum_le_sum
  intro v _
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  dsimp only
  by_cases h : k ≤ ∑ i, s i (v i)
  · rw [if_pos h, mul_one, Nat.mul_comm (b ^ k)]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hb h)
  · simp [h]

/-- The same fibers have total mass equal to the product of the local total weights. -/
theorem thresholdMass_le_total {n : ℕ} {α : Fin n → Type*} [∀ i, Fintype (α i)]
    (w s : ∀ i, α i → ℕ) (k : ℕ) : thresholdMass w s k ≤ ∏ i, ∑ a, w i a := by
  classical
  unfold thresholdMass mass
  rw [Fintype.prod_sum]
  apply Finset.sum_le_sum
  intro v _
  dsimp only
  split <;> simp

/-- Integer-valued Markov bound for the whole group of large primes. -/
theorem markov_rows {n : ℕ} {α : Fin n → Type*} [∀ i, Fintype (α i)]
    (w s : ∀ i, α i → ℕ) {b den num : ℕ} (hb : 0 < b) (hden : 0 < den)
    (Q : ℕ) (htotal : (∏ i, ∑ a, w i a) ≤ Q)
    (hmom : den * (∏ i, ∑ a, w i a * b ^ s i a) ≤ num * Q)
    (D k : ℕ) :
    D * thresholdMass w s k ≤ Q * min D ((num*D + den*b^k - 1)/(den*b^k)) := by
  let scale := den * b^k
  have hpos : 0 < scale := Nat.mul_pos hden (pow_pos hb k)
  rw [← Nat.mul_min_mul_left]
  apply le_min
  · rw [Nat.mul_comm Q]
    exact Nat.mul_le_mul_left _ ((thresholdMass_le_total w s k).trans htotal)
  · apply Nat.le_of_mul_le_mul_left (c := scale) _ hpos
    calc
      _ = D * (den * (b^k * thresholdMass w s k)) := by unfold scale; ring
      _ ≤ D * (den * (∏ i, ∑ a, w i a * b^s i a)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (exponential_moment w s hb k))
      _ ≤ D * (num*Q) := Nat.mul_le_mul_left _ hmom
      _ = Q * (num*D) := by ring
      _ ≤ Q * (scale * ((num * D + scale - 1) / scale)) :=
        Nat.mul_le_mul_left _ (le_mul_round_up _ scale hpos)
      _ = _ := by unfold scale; ring

/-- Rows following an already bounded initial block propagate any rounded majorant. -/
theorem extend_tail {α : ℕ → Type*} [∀ i, Fintype (α i)]
    (q : ℕ → ℕ) (w s : ∀ i, α i → ℕ) (u : ℕ → ℕ → ℕ) (D b T n : ℕ)
    (hbase : ∀ k ≤ T, D * thresholdMass (fun i : Fin b => w i.val)
      (fun i => s i.val) k ≤ (∏ i : Fin b, q i.val) * u 0 k)
    (hrow : ∀ i < n, ∀ k ≤ T, (∑ a, w (b+i) a * u i (k - s (b+i) a))
      ≤ q (b+i) * u (i+1) k) (k : ℕ) (hk : k ≤ T) :
    D * thresholdMass (fun i : Fin (b+n) => w i.val) (fun i => s i.val) k ≤
      (∏ i : Fin (b+n), q i.val) * u n k := by
  induction n generalizing k with
  | zero => exact hbase k hk
  | succ n ih =>
    let Q := ∏ i : Fin (b+n), q i.val
    rw [Nat.add_succ b n, thresholdMass_snoc, Fin.prod_univ_castSucc, Finset.mul_sum]
    calc
      _ ≤ ∑ a : α (b+n), w (b+n) a * (Q * u n (k - s (b+n) a)) := by
        refine Finset.sum_le_sum fun a _ => ?_
        rw [mul_left_comm]
        exact Nat.mul_le_mul_left _ (ih (fun j hj => hrow j (Nat.lt_succ_of_lt hj))
          _ ((Nat.sub_le _ _).trans hk))
      _ = Q * (∑ a : α (b+n), w (b+n) a * u n (k - s (b+n) a)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ => by ac_rfl
      _ ≤ Q * (q (b+n) * u (n+1) k) := Nat.mul_le_mul_left _ (hrow n (Nat.lt_succ_self n) k hk)
      _ = _ := (Nat.mul_assoc ..).symm

end A302993UpperDP

namespace A302993UpperNumeric

open Finset A302993CRT A302993UpperDP

def combined (ps : Array ℕ) (sm : Array Row) : Array Row :=
  ps.map (fun p => ⟨p, []⟩) ++ sm

def coord (rs : Array Row) (i : ℕ) := Fin (rs[i]!.cap+1)
instance (rs : Array Row) (i : ℕ) : Fintype (coord rs i) := inferInstanceAs (Fintype (Fin _))
def weights (rs : Array Row) (i : ℕ) (e : coord rs i) := stateCount rs[i]!.p rs[i]!.cap e.val
def scores (rs : Array Row) (i : ℕ) (e : coord rs i) := rs[i]!.score e.val

theorem sum_range_list (n : ℕ) (f : ℕ → ℕ) :
    (∑ e : Fin n, f e.val) = ((List.range n).map f).sum := by
  rw [← Fin.sum_ofFn]
  congr 1
  apply List.ext_getElem <;> simp

private theorem small_at (ps : Array ℕ) (sm : Array Row) {i : ℕ} (hi : i < sm.size) :
    (combined ps sm)[ps.size+i]! = sm[i]! := by
  have h : ps.size+i < (combined ps sm).size := by simpa [combined] using hi
  rw [getElem!_pos (combined ps sm) _ h, getElem!_pos sm _ hi]
  simp [combined, Array.getElem_append_right, Array.size_map]

private theorem big_at (ps : Array ℕ) (sm : Array Row) (i : Fin ps.size) :
    (combined ps sm)[i.val]! = ⟨ps[i.val], []⟩ := by
  have h : i.val < (combined ps sm).size := by simp [combined]; omega
  have hi : i.val < (ps.map (fun p => Row.mk p [])).size := by simp
  rw [getElem!_pos (combined ps sm) _ h]
  simp only [combined, Array.getElem_append_left hi, Array.getElem_map]

private def rowMoment (r : Row) (t : ℕ) : ℕ :=
  ∑ e : Fin (r.cap+1), stateCount r.p r.cap e.val * t ^ r.score e.val

private theorem moment_local (p t : ℕ) : rowMoment ⟨p, []⟩ t = p-1+t := by
  change (∑ e : Fin 2, stateCount p 1 e.val * t ^ (Row.mk p []).score e.val) = _
  simp [Fin.sum_univ_two, stateCount, Row.score]

private theorem prod_index_map (a : Array ℕ) (f : Fin a.size → ℕ) (g : ℕ → ℕ)
    (hf : ∀ i, f i = g a[i]) : (∏ i, f i) = (a.toList.map g).prod := by
  rw [← Fin.prod_ofFn]
  apply congrArg List.prod
  apply List.ext_getElem
  · simp
  · intro j h₁ h₂
    simp only [List.getElem_ofFn, List.getElem_map, Array.getElem_toList]
    exact hf ⟨j, by simpa using h₁⟩

private theorem moment_prod (ps : Array ℕ) (sm : Array Row) (t : ℕ) :
    (∏ i : Fin ps.size, ∑ e, weights (combined ps sm) i.val e * t ^ scores (combined ps sm) i.val e) =
      (ps.toList.map (fun p => p-1+t)).prod := by
  apply prod_index_map ps
  intro i
  change rowMoment ((combined ps sm)[i.val]!) t = _
  rw [big_at]; exact moment_local _ _

private theorem large_period (ps : Array ℕ) (sm : Array Row) :
    (∏ i : Fin ps.size, ((combined ps sm)[i.val]!).q) = (ps.toList.map (·+0)).prod := by
  apply prod_index_map ps
  intro i
  rw [big_at]; simp [Row.q, Row.cap]

private theorem moment_four (ps : Array ℕ) (sm : Array Row) (hp : ∀ p ∈ ps.toList, 0 < p) :
    (∏ i : Fin ps.size, ∑ e, weights (combined ps sm) i.val e * 4 ^ scores (combined ps sm) i.val e) =
      (ps.toList.map (·+3)).prod := by
  rw [moment_prod]
  apply congrArg List.prod
  apply List.map_congr_left
  intro p hmem
  have := hp p hmem
  omega

private theorem moment_one (ps : Array ℕ) (sm : Array Row) (hp : ∀ p ∈ ps.toList, 0 < p) :
    (∏ i : Fin ps.size, ∑ e, weights (combined ps sm) i.val e) = (ps.toList.map (·+0)).prod := by
  have h := moment_prod ps sm 1
  simp only [one_pow, mul_one] at h
  rw [h]
  apply congrArg List.prod
  apply List.map_congr_left
  intro p hmem
  have := hp p hmem
  omega

def nextNumerator (r : Row) (u : ℕ → ℕ) (k : ℕ) : ℕ :=
  ((List.range (r.cap+1)).map fun e => weight r.p r.cap e * u (k - r.score e)).sum

private def nextMass (r : Row) (u : ℕ → ℕ) (k : ℕ) : ℕ :=
  ∑ e : Fin (r.cap+1), weight r.p r.cap e.val * u (k - r.score e.val)

private theorem next_eq (r : Row) (u : ℕ → ℕ) (k : ℕ) : nextMass r u k = nextNumerator r u k :=
  sum_range_list _ (fun e => weight r.p r.cap e * u (k-r.score e))

theorem array_bound (ps : Array ℕ) (sm : Array Row) (u : ℕ → ℕ → ℕ) (D T : ℕ)
    (hp : ∀ p ∈ ps.toList, 0 < p)
    (hmom : 2 * (ps.toList.map (·+3)).prod ≤ 15 * (ps.toList.map (·+0)).prod)
    (hini : ∀ k ≤ T, min D ((15*D + 2*4^k-1)/(2*4^k)) ≤ u 0 k)
    (hsmall : ∀ i < sm.size, ∀ k ≤ T,
      nextNumerator sm[i]! (u i) k ≤ sm[i]!.q * u (i+1) k) (k : ℕ) (hk : k ≤ T) :
    D * thresholdMass (fun i : Fin (combined ps sm).size => weights (combined ps sm) i.val)
        (fun i => scores (combined ps sm) i.val) k ≤
      (∏ i : Fin (combined ps sm).size, (combined ps sm)[i.val]!.q) * u sm.size k := by
  have hr : (combined ps sm).size = ps.size + sm.size := by simp [combined]
  rw [hr]
  apply extend_tail (α := coord (combined ps sm)) (fun i => (combined ps sm)[i]!.q)
    (weights (combined ps sm)) (scores (combined ps sm)) u D ps.size T sm.size
  · intro l hl
    rw [large_period]
    have h := markov_rows (fun i : Fin ps.size => weights (combined ps sm) i.val)
      (fun i => scores (combined ps sm) i.val) (b := 4) (den := 2) (num := 15)
      (by decide) (by decide) _ (moment_one ps sm hp).le
      (by rw [moment_four ps sm hp]; exact hmom) D l
    exact h.trans (Nat.mul_le_mul_left _ (hini l hl))
  · intro i hi l hl
    change nextMass (combined ps sm)[ps.size+i]! (u i) l ≤ _
    rw [small_at ps sm hi, next_eq]
    exact hsmall i hi l hl
  · exact hk

end A302993UpperNumeric

namespace A302993UpperNumeric

open Finset A302993CRT

def rowAt (i : ℕ) : Row := rows[i]!
abbrev alphaAt := coord rows
abbrev wAt := weights rows
abbrev sAt := scores rows

private theorem prod_blocks (bs : Array (Array ℕ)) (c : ℕ) :
    (bs.toList.map fun ps => (ps.toList.map fun p => p+c).prod).prod =
      (bs.flatten.toList.map (fun p => p+c)).prod := by
  simp [List.map_flatten, List.prod_flatten, Function.comp_def]

private theorem largeProd_spec (c : ℕ) :
    largeProd c = (blocks.flatten.toList.map (fun p => p+c)).prod := prod_blocks blocks c

set_option maxRecDepth 25000 in
private theorem block_pos : blocks.toList.all (fun a => a.toList.all (fun p => decide (0 < p))) = true := by
  decide +kernel

private theorem pos_from_blocks (bs : Array (Array ℕ))
    (h : bs.toList.all (fun a => a.toList.all (fun p => decide (0 < p))) = true) :
    ∀ p ∈ bs.flatten.toList, 0 < p := by
  intro p hp
  rw [Array.toList_flatten] at hp
  obtain ⟨l, hl, hp⟩ := List.mem_flatten.mp hp
  obtain ⟨xs, hxs, rfl⟩ := List.mem_map.mp hl
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h xs hxs) p hp)

theorem tail_checked (k : ℕ) (hk : k ≤ 177) :
    precision * thresholdMass (fun i : Fin rows.size => wAt i.val)
        (fun i => sAt i.val) k ≤ (∏ i : Fin rows.size, (rowAt i.val).q) * prob 51 k := by
  have hs : smallRows.size = 51 := by decide +kernel
  have h := array_bound blocks.flatten smallRows prob precision 177 (pos_from_blocks blocks block_pos)
    (by rw [← largeProd_spec 3, ← largeProd_spec 0]; exact moment_checked.le)
    (fun l hl => of_decide_eq_true (List.all_eq_true.mp initial_checked l
      (List.mem_range.mpr (Nat.lt_succ_of_le hl))))
    (fun i hi l hl => of_decide_eq_true (List.all_eq_true.mp
      (List.all_eq_true.mp certifiedRows i (List.mem_range.mpr (hs ▸ hi))) l
      (List.mem_range.mpr (Nat.lt_succ_of_le hl)))) k hk
  rw [hs] at h
  exact h

end A302993UpperNumeric

open A302993UpperNumeric A302993Prime
namespace A302993Upper

theorem segment_join (s a b : ℕ) :
    segment s a ++ segment (s+a) b = segment s (a+b) := by
  unfold A302993UpperNumeric.segment
  rw [← List.filter_append, List.range'_append_1]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1800000 in
theorem segment_small : smallRows.toList.map Row.p = segment 0 257 := by decide +kernel

theorem segment_0 : primes0.toList = segment 257 620 := rfl

theorem segment_1 : primes1.toList = segment 877 690 := rfl

theorem segment_2 : primes2.toList = segment 1567 742 := rfl

theorem segment_3 : primes3.toList = segment 2309 758 := rfl

theorem segment_4 : primes4.toList = segment 3067 786 := rfl

theorem segment_5 : primes5.toList = segment 3853 810 := rfl

theorem segment_6 : primes6.toList = segment 4663 840 := rfl

theorem segment_7 : primes7.toList = segment 5503 820 := rfl

theorem segment_8 : primes8.toList = segment 6323 870 := rfl

theorem segment_9 : primes9.toList = segment 7193 888 := rfl

theorem segment_10 : primes10.toList = segment 8081 852 := rfl

theorem segment_11 : primes11.toList = segment 8933 854 := rfl

theorem segment_12 : primes12.toList = segment 9787 900 := rfl

theorem segment_13 : primes13.toList = segment 10687 946 := rfl

theorem segment_14 : primes14.toList = segment 11633 884 := rfl

theorem segment_15 : primes15.toList = segment 12517 900 := rfl

theorem segment_16 : primes16.toList = segment 13417 984 := rfl

theorem segment_17 : primes17.toList = segment 14401 870 := rfl

theorem segment_18 : primes18.toList = segment 15271 870 := rfl

theorem segment_19 : primes19.toList = segment 16141 996 := rfl

theorem segment_20 : primes20.toList = segment 17137 924 := rfl

theorem segment_21 : primes21.toList = segment 18061 1018 := rfl

theorem segment_22 : primes22.toList = segment 19079 932 := rfl

theorem segment_23 : primes23.toList = segment 20011 970 := rfl

theorem segment_24 : primes24.toList = segment 20981 900 := rfl

theorem segment_25 : primes25.toList = segment 21881 972 := rfl

theorem segment_26 : primes26.toList = segment 22853 948 := rfl

theorem segment_27 : primes27.toList = segment 23801 998 := rfl

theorem segment_28 : primes28.toList = segment 24799 994 := rfl

theorem segment_29 : primes29.toList = segment 25793 938 := rfl

theorem segment_30 : primes30.toList = segment 26731 1042 := rfl

theorem segment_31 : primes31.toList = segment 27773 930 := rfl

theorem segment_32 : primes32.toList = segment 28703 1020 := rfl

theorem segment_33 : primes33.toList = segment 29723 1058 := rfl

theorem segment_34 : primes34.toList = segment 30781 970 := rfl

theorem segment_35 : primes35.toList = segment 31751 968 := rfl

theorem segment_36 : primes36.toList = segment 32719 928 := rfl

theorem segment_37 : primes37.toList = segment 33647 1026 := rfl

theorem segment_38 : primes38.toList = segment 34673 1080 := rfl

theorem segment_39 : primes39.toList = segment 35753 986 := rfl

theorem segment_40 : primes40.toList = segment 36739 952 := rfl

theorem segment_41 : primes41.toList = segment 37691 1092 := rfl

theorem segment_42 : primes42.toList = segment 38783 1016 := rfl

theorem segment_43 : primes43.toList = segment 39799 1054 := rfl

theorem segment_44 : primes44.toList = segment 40853 998 := rfl

theorem segment_45 : primes45.toList = segment 41851 900 := rfl

theorem segment_46 : primes46.toList = segment 42751 1138 := rfl

theorem segment_47 : primes47.toList = segment 43889 990 := rfl

theorem segment_48 : primes48.toList = segment 44879 1092 := rfl

theorem segment_49 : primes49.toList = segment 45971 1086 := rfl

theorem segment_50 : primes50.toList = segment 47057 1016 := rfl

theorem segment_51 : primes51.toList = segment 48073 1036 := rfl

theorem segment_52 : primes52.toList = segment 49109 892 := rfl

private theorem join_1_3 : (primes1.toList ++ primes2.toList) = segment 877 1432 := by
  rw [segment_1, segment_2]
  exact segment_join 877 690 742

private theorem join_0_3 : (primes0.toList ++ (primes1.toList ++ primes2.toList)) = segment 257 2052 := by
  rw [segment_0, join_1_3]
  exact segment_join 257 620 1432

private theorem join_4_6 : (primes4.toList ++ primes5.toList) = segment 3067 1596 := by
  rw [segment_4, segment_5]
  exact segment_join 3067 786 810

private theorem join_3_6 : (primes3.toList ++ (primes4.toList ++ primes5.toList)) = segment 2309 2354 := by
  rw [segment_3, join_4_6]
  exact segment_join 2309 758 1596

private theorem join_0_6 : ((primes0.toList ++ (primes1.toList ++ primes2.toList)) ++ (primes3.toList ++ (primes4.toList ++ primes5.toList))) = segment 257 4406 := by
  rw [join_0_3, join_3_6]
  exact segment_join 257 2052 2354

private theorem join_7_9 : (primes7.toList ++ primes8.toList) = segment 5503 1690 := by
  rw [segment_7, segment_8]
  exact segment_join 5503 820 870

private theorem join_6_9 : (primes6.toList ++ (primes7.toList ++ primes8.toList)) = segment 4663 2530 := by
  rw [segment_6, join_7_9]
  exact segment_join 4663 840 1690

private theorem join_9_11 : (primes9.toList ++ primes10.toList) = segment 7193 1740 := by
  rw [segment_9, segment_10]
  exact segment_join 7193 888 852

private theorem join_11_13 : (primes11.toList ++ primes12.toList) = segment 8933 1754 := by
  rw [segment_11, segment_12]
  exact segment_join 8933 854 900

private theorem join_9_13 : ((primes9.toList ++ primes10.toList) ++ (primes11.toList ++ primes12.toList)) = segment 7193 3494 := by
  rw [join_9_11, join_11_13]
  exact segment_join 7193 1740 1754

private theorem join_6_13 : ((primes6.toList ++ (primes7.toList ++ primes8.toList)) ++ ((primes9.toList ++ primes10.toList) ++ (primes11.toList ++ primes12.toList))) = segment 4663 6024 := by
  rw [join_6_9, join_9_13]
  exact segment_join 4663 2530 3494

private theorem join_0_13 : (((primes0.toList ++ (primes1.toList ++ primes2.toList)) ++ (primes3.toList ++ (primes4.toList ++ primes5.toList))) ++ ((primes6.toList ++ (primes7.toList ++ primes8.toList)) ++ ((primes9.toList ++ primes10.toList) ++ (primes11.toList ++ primes12.toList)))) = segment 257 10430 := by
  rw [join_0_6, join_6_13]
  exact segment_join 257 4406 6024

private theorem join_14_16 : (primes14.toList ++ primes15.toList) = segment 11633 1784 := by
  rw [segment_14, segment_15]
  exact segment_join 11633 884 900

private theorem join_13_16 : (primes13.toList ++ (primes14.toList ++ primes15.toList)) = segment 10687 2730 := by
  rw [segment_13, join_14_16]
  exact segment_join 10687 946 1784

private theorem join_17_19 : (primes17.toList ++ primes18.toList) = segment 14401 1740 := by
  rw [segment_17, segment_18]
  exact segment_join 14401 870 870

private theorem join_16_19 : (primes16.toList ++ (primes17.toList ++ primes18.toList)) = segment 13417 2724 := by
  rw [segment_16, join_17_19]
  exact segment_join 13417 984 1740

private theorem join_13_19 : ((primes13.toList ++ (primes14.toList ++ primes15.toList)) ++ (primes16.toList ++ (primes17.toList ++ primes18.toList))) = segment 10687 5454 := by
  rw [join_13_16, join_16_19]
  exact segment_join 10687 2730 2724

private theorem join_20_22 : (primes20.toList ++ primes21.toList) = segment 17137 1942 := by
  rw [segment_20, segment_21]
  exact segment_join 17137 924 1018

private theorem join_19_22 : (primes19.toList ++ (primes20.toList ++ primes21.toList)) = segment 16141 2938 := by
  rw [segment_19, join_20_22]
  exact segment_join 16141 996 1942

private theorem join_22_24 : (primes22.toList ++ primes23.toList) = segment 19079 1902 := by
  rw [segment_22, segment_23]
  exact segment_join 19079 932 970

private theorem join_24_26 : (primes24.toList ++ primes25.toList) = segment 20981 1872 := by
  rw [segment_24, segment_25]
  exact segment_join 20981 900 972

private theorem join_22_26 : ((primes22.toList ++ primes23.toList) ++ (primes24.toList ++ primes25.toList)) = segment 19079 3774 := by
  rw [join_22_24, join_24_26]
  exact segment_join 19079 1902 1872

private theorem join_19_26 : ((primes19.toList ++ (primes20.toList ++ primes21.toList)) ++ ((primes22.toList ++ primes23.toList) ++ (primes24.toList ++ primes25.toList))) = segment 16141 6712 := by
  rw [join_19_22, join_22_26]
  exact segment_join 16141 2938 3774

private theorem join_13_26 : (((primes13.toList ++ (primes14.toList ++ primes15.toList)) ++ (primes16.toList ++ (primes17.toList ++ primes18.toList))) ++ ((primes19.toList ++ (primes20.toList ++ primes21.toList)) ++ ((primes22.toList ++ primes23.toList) ++ (primes24.toList ++ primes25.toList)))) = segment 10687 12166 := by
  rw [join_13_19, join_19_26]
  exact segment_join 10687 5454 6712

private theorem join_0_26 : ((((primes0.toList ++ (primes1.toList ++ primes2.toList)) ++ (primes3.toList ++ (primes4.toList ++ primes5.toList))) ++ ((primes6.toList ++ (primes7.toList ++ primes8.toList)) ++ ((primes9.toList ++ primes10.toList) ++ (primes11.toList ++ primes12.toList)))) ++ (((primes13.toList ++ (primes14.toList ++ primes15.toList)) ++ (primes16.toList ++ (primes17.toList ++ primes18.toList))) ++ ((primes19.toList ++ (primes20.toList ++ primes21.toList)) ++ ((primes22.toList ++ primes23.toList) ++ (primes24.toList ++ primes25.toList))))) = segment 257 22596 := by
  rw [join_0_13, join_13_26]
  exact segment_join 257 10430 12166

private theorem join_27_29 : (primes27.toList ++ primes28.toList) = segment 23801 1992 := by
  rw [segment_27, segment_28]
  exact segment_join 23801 998 994

private theorem join_26_29 : (primes26.toList ++ (primes27.toList ++ primes28.toList)) = segment 22853 2940 := by
  rw [segment_26, join_27_29]
  exact segment_join 22853 948 1992

private theorem join_30_32 : (primes30.toList ++ primes31.toList) = segment 26731 1972 := by
  rw [segment_30, segment_31]
  exact segment_join 26731 1042 930

private theorem join_29_32 : (primes29.toList ++ (primes30.toList ++ primes31.toList)) = segment 25793 2910 := by
  rw [segment_29, join_30_32]
  exact segment_join 25793 938 1972

private theorem join_26_32 : ((primes26.toList ++ (primes27.toList ++ primes28.toList)) ++ (primes29.toList ++ (primes30.toList ++ primes31.toList))) = segment 22853 5850 := by
  rw [join_26_29, join_29_32]
  exact segment_join 22853 2940 2910

private theorem join_33_35 : (primes33.toList ++ primes34.toList) = segment 29723 2028 := by
  rw [segment_33, segment_34]
  exact segment_join 29723 1058 970

private theorem join_32_35 : (primes32.toList ++ (primes33.toList ++ primes34.toList)) = segment 28703 3048 := by
  rw [segment_32, join_33_35]
  exact segment_join 28703 1020 2028

private theorem join_35_37 : (primes35.toList ++ primes36.toList) = segment 31751 1896 := by
  rw [segment_35, segment_36]
  exact segment_join 31751 968 928

private theorem join_37_39 : (primes37.toList ++ primes38.toList) = segment 33647 2106 := by
  rw [segment_37, segment_38]
  exact segment_join 33647 1026 1080

private theorem join_35_39 : ((primes35.toList ++ primes36.toList) ++ (primes37.toList ++ primes38.toList)) = segment 31751 4002 := by
  rw [join_35_37, join_37_39]
  exact segment_join 31751 1896 2106

private theorem join_32_39 : ((primes32.toList ++ (primes33.toList ++ primes34.toList)) ++ ((primes35.toList ++ primes36.toList) ++ (primes37.toList ++ primes38.toList))) = segment 28703 7050 := by
  rw [join_32_35, join_35_39]
  exact segment_join 28703 3048 4002

private theorem join_26_39 : (((primes26.toList ++ (primes27.toList ++ primes28.toList)) ++ (primes29.toList ++ (primes30.toList ++ primes31.toList))) ++ ((primes32.toList ++ (primes33.toList ++ primes34.toList)) ++ ((primes35.toList ++ primes36.toList) ++ (primes37.toList ++ primes38.toList)))) = segment 22853 12900 := by
  rw [join_26_32, join_32_39]
  exact segment_join 22853 5850 7050

private theorem join_40_42 : (primes40.toList ++ primes41.toList) = segment 36739 2044 := by
  rw [segment_40, segment_41]
  exact segment_join 36739 952 1092

private theorem join_39_42 : (primes39.toList ++ (primes40.toList ++ primes41.toList)) = segment 35753 3030 := by
  rw [segment_39, join_40_42]
  exact segment_join 35753 986 2044

private theorem join_42_44 : (primes42.toList ++ primes43.toList) = segment 38783 2070 := by
  rw [segment_42, segment_43]
  exact segment_join 38783 1016 1054

private theorem join_44_46 : (primes44.toList ++ primes45.toList) = segment 40853 1898 := by
  rw [segment_44, segment_45]
  exact segment_join 40853 998 900

private theorem join_42_46 : ((primes42.toList ++ primes43.toList) ++ (primes44.toList ++ primes45.toList)) = segment 38783 3968 := by
  rw [join_42_44, join_44_46]
  exact segment_join 38783 2070 1898

private theorem join_39_46 : ((primes39.toList ++ (primes40.toList ++ primes41.toList)) ++ ((primes42.toList ++ primes43.toList) ++ (primes44.toList ++ primes45.toList))) = segment 35753 6998 := by
  rw [join_39_42, join_42_46]
  exact segment_join 35753 3030 3968

private theorem join_47_49 : (primes47.toList ++ primes48.toList) = segment 43889 2082 := by
  rw [segment_47, segment_48]
  exact segment_join 43889 990 1092

private theorem join_46_49 : (primes46.toList ++ (primes47.toList ++ primes48.toList)) = segment 42751 3220 := by
  rw [segment_46, join_47_49]
  exact segment_join 42751 1138 2082

private theorem join_49_51 : (primes49.toList ++ primes50.toList) = segment 45971 2102 := by
  rw [segment_49, segment_50]
  exact segment_join 45971 1086 1016

private theorem join_51_53 : (primes51.toList ++ primes52.toList) = segment 48073 1928 := by
  rw [segment_51, segment_52]
  exact segment_join 48073 1036 892

private theorem join_49_53 : ((primes49.toList ++ primes50.toList) ++ (primes51.toList ++ primes52.toList)) = segment 45971 4030 := by
  rw [join_49_51, join_51_53]
  exact segment_join 45971 2102 1928

private theorem join_46_53 : ((primes46.toList ++ (primes47.toList ++ primes48.toList)) ++ ((primes49.toList ++ primes50.toList) ++ (primes51.toList ++ primes52.toList))) = segment 42751 7250 := by
  rw [join_46_49, join_49_53]
  exact segment_join 42751 3220 4030

private theorem join_39_53 : (((primes39.toList ++ (primes40.toList ++ primes41.toList)) ++ ((primes42.toList ++ primes43.toList) ++ (primes44.toList ++ primes45.toList))) ++ ((primes46.toList ++ (primes47.toList ++ primes48.toList)) ++ ((primes49.toList ++ primes50.toList) ++ (primes51.toList ++ primes52.toList)))) = segment 35753 14248 := by
  rw [join_39_46, join_46_53]
  exact segment_join 35753 6998 7250

private theorem join_26_53 : ((((primes26.toList ++ (primes27.toList ++ primes28.toList)) ++ (primes29.toList ++ (primes30.toList ++ primes31.toList))) ++ ((primes32.toList ++ (primes33.toList ++ primes34.toList)) ++ ((primes35.toList ++ primes36.toList) ++ (primes37.toList ++ primes38.toList)))) ++ (((primes39.toList ++ (primes40.toList ++ primes41.toList)) ++ ((primes42.toList ++ primes43.toList) ++ (primes44.toList ++ primes45.toList))) ++ ((primes46.toList ++ (primes47.toList ++ primes48.toList)) ++ ((primes49.toList ++ primes50.toList) ++ (primes51.toList ++ primes52.toList))))) = segment 22853 27148 := by
  rw [join_26_39, join_39_53]
  exact segment_join 22853 12900 14248

private theorem join_0_53 : (((((primes0.toList ++ (primes1.toList ++ primes2.toList)) ++ (primes3.toList ++ (primes4.toList ++ primes5.toList))) ++ ((primes6.toList ++ (primes7.toList ++ primes8.toList)) ++ ((primes9.toList ++ primes10.toList) ++ (primes11.toList ++ primes12.toList)))) ++ (((primes13.toList ++ (primes14.toList ++ primes15.toList)) ++ (primes16.toList ++ (primes17.toList ++ primes18.toList))) ++ ((primes19.toList ++ (primes20.toList ++ primes21.toList)) ++ ((primes22.toList ++ primes23.toList) ++ (primes24.toList ++ primes25.toList))))) ++ ((((primes26.toList ++ (primes27.toList ++ primes28.toList)) ++ (primes29.toList ++ (primes30.toList ++ primes31.toList))) ++ ((primes32.toList ++ (primes33.toList ++ primes34.toList)) ++ ((primes35.toList ++ primes36.toList) ++ (primes37.toList ++ primes38.toList)))) ++ (((primes39.toList ++ (primes40.toList ++ primes41.toList)) ++ ((primes42.toList ++ primes43.toList) ++ (primes44.toList ++ primes45.toList))) ++ ((primes46.toList ++ (primes47.toList ++ primes48.toList)) ++ ((primes49.toList ++ primes50.toList) ++ (primes51.toList ++ primes52.toList)))))) = segment 257 49744 := by
  rw [join_0_26, join_26_53]
  exact segment_join 257 22596 27148

set_option maxRecDepth 12000 in
private theorem blocks_eq : blocks.toList = [primes0, primes1, primes2, primes3, primes4, primes5, primes6, primes7, primes8, primes9, primes10, primes11, primes12, primes13, primes14, primes15, primes16, primes17, primes18, primes19, primes20, primes21, primes22, primes23, primes24, primes25, primes26, primes27, primes28, primes29, primes30, primes31, primes32, primes33, primes34, primes35, primes36, primes37, primes38, primes39, primes40, primes41, primes42, primes43, primes44, primes45, primes46, primes47, primes48, primes49, primes50, primes51, primes52] := by rfl

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1600000 in
theorem big_prime_keys : blocks.flatten.toList = segment 257 49744 := by
  rw [← join_0_53, Array.toList_flatten, blocks_eq]
  simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
    List.append_nil, List.append_assoc]

end A302993Upper

namespace A302993Upper

open A302993UpperNumeric
open A302993Prime

def keys : List ℕ := rows.toList.map Row.p

private theorem keys_eq : keys = segment 257 49744 ++ segment 0 257 := by
  unfold keys rows bigRows
  simp only [Array.toList_append, Array.toList_map, List.map_append, List.map_map,
    Function.comp_def, List.map_id_fun', id_eq, big_prime_keys, segment_small]

private theorem all_eq : segment 0 257 ++ segment 257 49744 =
    (List.range 50001).filter maskGood := by
  rw [List.range_eq_range']
  exact segment_join 0 257 49744

theorem keys_nodup : keys.Nodup := by
  rw [keys_eq]
  apply List.perm_append_comm.nodup
  rw [all_eq]
  exact List.nodup_range.filter _

theorem mem_keys {p : ℕ} : p ∈ keys ↔ 7 ≤ p ∧ p ≤ 50000 ∧ p.Prime := by
  rw [keys_eq, List.perm_append_comm.mem_iff, all_eq]
  simp only [List.mem_filter, List.mem_range, maskGood, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨h, hlo, hb⟩
    exact ⟨hlo, by omega, (primeBits_spec p (by omega)).mp hb⟩
  · rintro ⟨hlo,h,hp⟩
    exact ⟨by omega, hlo, (primeBits_spec p h).mpr hp⟩

theorem large_mem_lower {p : ℕ} (h : p ∈ blocks.flatten.toList) : 257 ≤ p := by
  rw [big_prime_keys] at h
  have h' := List.mem_range'.mp (List.mem_filter.mp h).1
  obtain ⟨i,_,he⟩ := h'
  omega


end A302993Upper

namespace A302993RowIndex

open A302993UpperNumeric

def keyList (xs : Array Row) := xs.toList.map Row.p

def entry (xs : Array Row) (i : Fin xs.size) : Row := xs[i.val]!

def hp : Fin 3 → ℕ := ![2,3,5]
def hc : Fin 3 → ℕ := ![9,7,5]
def idxPrime (xs : Array Row) : Fin 3 ⊕ Fin xs.size → ℕ :=
  Sum.elim hp (fun i => (entry xs i).p)
def idxCap (xs : Array Row) : Fin 3 ⊕ Fin xs.size → ℕ :=
  Sum.elim hc (fun i => (entry xs i).cap)

theorem entry_mem (xs : Array Row) (i : Fin xs.size) : entry xs i ∈ xs.toList := by
  rw [entry,getElem!_pos xs i.val i.isLt]
  exact Array.getElem_mem_toList i.isLt

private theorem get_key (xs : Array Row) (i : Fin xs.size) :
    (keyList xs).get ⟨i.val, by simpa only [keyList,List.length_map,Array.length_toList] using i.isLt⟩ =
      (entry xs i).p := by
  simp [keyList,entry,i.isLt]

theorem p_mem (xs : Array Row) (i : Fin xs.size) : (entry xs i).p ∈ keyList xs :=
  List.mem_map.mpr ⟨_, entry_mem xs i, rfl⟩

theorem p_injective {xs : Array Row} (hxs : (keyList xs).Nodup) :
    Function.Injective (fun i : Fin xs.size => (entry xs i).p) := by
  intro i j h
  change (entry xs i).p = (entry xs j).p at h
  rw [← get_key xs i, ← get_key xs j] at h
  exact Fin.ext (congrArg (fun u : Fin (keyList xs).length => u.val) (hxs.injective_get h))

theorem p_covers {xs : Array Row} {p : ℕ} (h : p ∈ keyList xs) :
    ∃ i : Fin xs.size, (entry xs i).p = p := by
  obtain ⟨j,hj⟩ := List.mem_iff_get.mp h
  let i : Fin xs.size := ⟨j.val,by simpa only [keyList,List.length_map,Array.length_toList] using j.isLt⟩
  refine ⟨i, ?_⟩
  rw [← get_key xs i]
  exact hj

theorem prime_valid {xs : Array Row}
    (hs : ∀ p ∈ keyList xs, p.Prime) (i : Fin 3 ⊕ Fin xs.size) : (idxPrime xs i).Prime := by
  rcases i with i | i
  · change (hp i).Prime
    fin_cases i <;> decide
  · exact hs _ (p_mem xs i)

theorem cap_pos (xs : Array Row) (i : Fin 3 ⊕ Fin xs.size) : 0 < idxCap xs i := by
  rcases i with i | i
  · change 0 < hc i
    fin_cases i <;> decide
  · exact Nat.succ_pos _

theorem prime_inj {xs : Array Row} (hs : (keyList xs).Nodup)
    (h7 : ∀ p ∈ keyList xs, 7 ≤ p) : Function.Injective (idxPrime xs) := by
  intro a b h
  rcases a with a | a <;> rcases b with b | b
  · have hh : Function.Injective hp := by decide
    exact congrArg Sum.inl (hh h)
  · have h' := h7 _ (p_mem xs b)
    change hp a = (entry xs b).p at h
    fin_cases a <;> simp [hp] at h <;> omega
  · have h' := h7 _ (p_mem xs a)
    change (entry xs a).p = hp b at h
    fin_cases b <;> simp [hp] at h <;> omega
  · exact congrArg Sum.inr (p_injective hs h)

theorem prime_cover {xs : Array Row} (hs : ∀ p, 7 ≤ p → p ≤ 50000 → p.Prime → p ∈ keyList xs)
    {p : ℕ} (hpr : p.Prime) (hb : p ≤ 50000) : ∃ i, idxPrime xs i = p := by
  by_cases h : 7 ≤ p
  · obtain ⟨i,hi⟩ := p_covers (hs p h hb hpr)
    exact ⟨.inr i,hi⟩
  · have ht : p < 7 := by omega
    interval_cases p <;> first | exact ⟨.inl 0,rfl⟩ | exact ⟨.inl 1,rfl⟩ | exact ⟨.inl 2,rfl⟩ |
      norm_num at hpr

end A302993RowIndex

namespace A302993Upper

open A302993UpperNumeric A302993RowIndex

abbrev TailIndex := Fin rows.size
abbrev tailRow := entry rows
abbrev headP := hp
abbrev headC := hc
abbrev prime := idxPrime rows
abbrev cap := idxCap rows

theorem tailRow_mem (i : TailIndex) : tailRow i ∈ rows.toList := entry_mem rows i

theorem tailPrime_mem (i : TailIndex) : (tailRow i).p ∈ keys := p_mem rows i

theorem tailPrime_injective : Function.Injective (fun i : TailIndex => (tailRow i).p) :=
  p_injective (xs := rows) keys_nodup

theorem primes_are_prime (i : Fin 3 ⊕ TailIndex) : (prime i).Prime :=
  prime_valid (xs := rows) (fun _ h => (mem_keys.mp h).2.2) i

theorem caps_pos (i : Fin 3 ⊕ TailIndex) : 0 < cap i := cap_pos rows i

theorem prime_injective : Function.Injective prime :=
  prime_inj (xs := rows) keys_nodup (fun _ h => (mem_keys.mp h).1)

theorem prime_covers {p : ℕ} (hp : p.Prime) (hb : p ≤ 50000) : ∃ i, prime i = p :=
  prime_cover (xs := rows) (fun _ h₁ h₂ h₃ => mem_keys.mpr ⟨h₁,h₂,h₃⟩) hp hb

end A302993Upper

namespace A302993Upper

open A302993UpperNumeric

def fnum (p e : ℕ) : ℕ := if e = 0 then 1 else p^e+1
def fden (p e : ℕ) : ℕ := if e = 0 then 1 else p^e

theorem den_pos {p : ℕ} (hp : 0 < p) (e : ℕ) : 0 < fden p e := by
  unfold fden
  split
  · exact Nat.one_pos
  · exact pow_pos hp _

theorem factor_eq {p : ℕ} (hp : 0 < p) (e : ℕ) :
    factor p e = (fnum p e : ℝ) / (fden p e : ℝ) := by
  by_cases he : e = 0
  · simp [factor, fnum, fden, he]
  · have hq : (p : ℝ)^e ≠ 0 := (pow_pos (by exact_mod_cast hp) _).ne'
    simp only [factor, fnum, fden, if_neg he, Nat.cast_add, Nat.cast_one, Nat.cast_pow, add_div,
      div_self hq]

def checkRow (r : Row) : Bool := (List.range (r.cap + 1)).all fun e =>
  decide (0 < r.p ∧ fnum r.p e * 256 ^ r.score e ≤ fden r.p e * 257 ^ r.score e)

private theorem big_checked {p : ℕ} (hp : 257 ≤ p) : checkRow ⟨p, []⟩ = true := by
  apply List.all_eq_true.mpr
  intro e he
  have he' : e < 2 := List.mem_range.mp he
  apply decide_eq_true
  constructor
  · change 0 < p
    omega
  · interval_cases e <;> simp [Row.score, fnum, fden]
    omega

private theorem small_checked : smallRows.toList.all checkRow = true := by decide +kernel

theorem rows_upper : rows.toList.all checkRow = true := by
  apply List.all_eq_true.mpr
  intro r hr
  simp only [rows, Array.toList_append, List.mem_append] at hr
  rcases hr with hb | hs
  · simp only [bigRows, Array.toList_map, List.mem_map] at hb
    obtain ⟨p,hp,rfl⟩ := hb
    exact big_checked (large_mem_lower hp)
  · exact List.all_eq_true.mp small_checked r hs

theorem row_upper {r : Row} (hr : r ∈ rows.toList) {e : ℕ} (he : e ≤ r.cap) :
    factor r.p e ≤ (257/256 : ℝ) ^ r.score e := by
  have h1 : checkRow r = true := List.all_eq_true.mp rows_upper _ hr
  obtain ⟨hp, h⟩ := of_decide_eq_true (List.all_eq_true.mp h1 e (List.mem_range.mpr (by omega)))
  have hd : (0 : ℝ) < fden r.p e := by exact_mod_cast den_pos hp e
  rw [factor_eq hp, div_pow, div_le_div_iff₀ hd (by positivity)]
  calc
    _ ≤ (fden r.p e : ℝ) * 257 ^ r.score e := by exact_mod_cast h
    _ = _ := mul_comm _ _

private def checkHead (a b c : ℕ) : Bool :=
  let k := threshold a b c
  k == 0 || decide
    (100 * (fnum 2 a * fnum 3 b * fnum 5 c) * 257^(k-1) ≤
     199 * (fden 2 a * fden 3 b * fden 5 c) * 256^(k-1))

set_option maxRecDepth 3000 in
set_option maxHeartbeats 1400000 in
private theorem all_heads :
    ∀ a : Fin 10, ∀ b : Fin 8, ∀ c : Fin 6, checkHead a b c = true := by decide +kernel

private theorem head_algebra (a b c k : ℕ)
    (hn : 100 * (fnum 2 a * fnum 3 b * fnum 5 c) * 257^k ≤
        199 * (fden 2 a * fden 3 b * fden 5 c) * 256^k) :
    (factor 2 a * factor 3 b * factor 5 c) * (257/256 : ℝ) ^ k ≤ 199/100 := by
  have hda : (0:ℝ) < fden 2 a := by exact_mod_cast den_pos (by decide : 0 < 2) a
  have hdb : (0:ℝ) < fden 3 b := by exact_mod_cast den_pos (by decide : 0 < 3) b
  have hdc : (0:ℝ) < fden 5 c := by exact_mod_cast den_pos (by decide : 0 < 5) c
  rw [factor_eq (by decide : 0 < 2), factor_eq (by decide : 0 < 3), factor_eq (by decide : 0 < 5),
    div_pow, div_mul_div_comm, div_mul_div_comm, div_mul_div_comm, div_le_div_iff₀ (by positivity) (by norm_num)]
  calc
    _ = 100 * ((fnum 2 a:ℝ) * fnum 3 b * fnum 5 c) * 257^k := by ring
    _ ≤ 199 * ((fden 2 a:ℝ) * fden 3 b * fden 5 c) * 256^k := by exact_mod_cast hn
    _ = _ := by ring

theorem head_upper (a : Fin 10) (b : Fin 8) (c : Fin 6) (h : 0 < threshold a b c) :
    (factor 2 a * factor 3 b * factor 5 c) * (257/256 : ℝ) ^ (threshold a b c-1) ≤ 199/100 := by
  have ha := all_heads a b c
  simp only [checkHead, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at ha
  exact head_algebra _ _ _ _ (ha.resolve_left h.ne')

end A302993Upper

namespace A302993Upper

open Finset Filter A302993CRT A302993UpperNumeric A302993RowIndex

def headVal (m : ℕ) (i : Fin 3) : ℕ := (cappedVal (headP i) (headC i) m).val
def needAt (m : ℕ) : ℕ := threshold (headVal m 0) (headVal m 1) (headVal m 2)

def blockTailVal (xs : Array Row) (m : ℕ) (i : Fin xs.size) : ℕ :=
  (cappedVal (entry xs i).p (entry xs i).cap m).val

def blockScore (xs : Array Row) (m : ℕ) (i : Fin xs.size) : ℕ :=
  (entry xs i).score (blockTailVal xs m i)

def blockAccepts (xs : Array Row) (m : ℕ) : Prop := needAt m ≤ ∑ i, blockScore xs m i
instance (xs : Array Row) (m : ℕ) : Decidable (blockAccepts xs m) :=
  inferInstanceAs (Decidable (_ ≤ _))

def blockPeriod (xs : Array Row) : ℕ := ∏ i, idxPrime xs i ^ idxCap xs i

abbrev tailVal := blockTailVal rows
abbrev scoreAt := blockScore rows
abbrev accepts := blockAccepts rows
abbrev period := blockPeriod rows

private theorem block_accepts_of_product (xs : Array Row)
    (hprime : Function.Injective (idxPrime xs))
    (htail : Function.Injective (fun i : Fin xs.size => (entry xs i).p))
    (hcover : ∀ p : ℕ, p.Prime → p ≤ 50000 → ∃ i, idxPrime xs i = p)
    (hbound : ∀ (i : Fin xs.size) (e : ℕ), e ≤ (entry xs i).cap →
      factor (entry xs i).p e ≤ (257/256 : ℝ)^((entry xs i).score e))
    (m : ℕ) (hm : 0 < m)
    (h : (199/100 : ℝ) < ∏ p ∈ m.primeFactors.filter (fun p => p ≤ 50000),
       (1 + 1 / (p : ℝ)^m.factorization p)) : blockAccepts xs m := by
  classical
  let hp : Finset ℕ := univ.image headP
  let tp : Fin xs.size → ℕ := fun i => (entry xs i).p
  let ts : Finset ℕ := univ.image tp
  let C : ℕ → ℕ := Function.extend (idxPrime xs) (idxCap xs) (fun _ => 1)
  let S : ℕ → ℕ := Function.extend tp (blockScore xs m) (fun _ => 0)
  have cin (i) : C (idxPrime xs i) = idxCap xs i := hprime.extend_apply _ _ _
  have ch (i) : C (headP i) = headC i := cin (.inl i)
  have ct (i) : C (tp i) = (entry xs i).cap := cin (.inr i)
  have st (i) : S (tp i) = blockScore xs m i := htail.extend_apply _ _ _
  have hhi : Function.Injective headP := by decide
  have hti : Function.Injective tp := htail
  have disc : Disjoint hp ts := by
    rw [Finset.disjoint_left]
    intro p hh ht
    obtain ⟨i,_,hi⟩ := mem_image.mp hh
    obtain ⟨j,_,hj⟩ := mem_image.mp ht
    have ha : idxPrime xs (.inl i) = idxPrime xs (.inr j) := hi.trans hj.symm
    have := hprime ha
    contradiction
  have hs := scores_reach_threshold (base:=257/256) (threshold:=needAt m) hp ts disc C S hm
    (by norm_num) (bound:=50000)
  have hCap : ∀ p ∈ hp ∪ ts, 0 < C p := by
    intro p hp'
    rcases mem_union.mp hp' with hh | ht
    · obtain ⟨i,_,rfl⟩ := mem_image.mp hh
      rw [ch]; exact cap_pos xs (.inl i)
    · obtain ⟨i,_,rfl⟩ := mem_image.mp ht
      rw [ct]; exact cap_pos xs (.inr i)
  have covers : ∀ p, p.Prime → p ≤ 50000 → p ∈ hp ∪ ts := by
    intro p pp hb
    obtain ⟨i,hi⟩ := hcover p pp hb
    rcases i with i | i
    · exact mem_union_left ts (mem_image.mpr ⟨i,mem_univ i,hi⟩)
    · exact mem_union_right hp (mem_image.mpr ⟨i,mem_univ i,hi⟩)
  have hrow : ∀ p ∈ ts, factor p (cappedVal p (C p) m).val ≤ (257/256 : ℝ)^S p := by
    intro p hmem
    obtain ⟨i,_,rfl⟩ := mem_image.mp hmem
    rw [ct, st]
    exact hbound i _ (Nat.le_of_lt_succ (cappedVal _ _ _).isLt)
  have hhead : 0 < needAt m →
       (∏ p ∈ hp, factor p (cappedVal p (C p) m).val) * (257/256 : ℝ)^(needAt m-1) ≤ 199/100 := by
    intro hh
    dsimp only [hp]
    rw [prod_image hhi.injOn]
    rw [Fin.prod_univ_three, ch 0, ch 1, ch 2]
    exact head_upper (cappedVal 2 9 m) (cappedVal 3 7 m) (cappedVal 5 5 m) hh
  have hfinal := hs hCap covers hrow hhead h
  dsimp only [ts] at hfinal
  rw [sum_image hti.injOn] at hfinal
  simpa only [blockAccepts,st] using hfinal

theorem accepts_of_product (m : ℕ) (hm : 0 < m)
    (h : (199/100 : ℝ) < ∏ p ∈ m.primeFactors.filter (fun p => p ≤ 50000),
       (1 + 1 / (p : ℝ)^m.factorization p)) : accepts m :=
  block_accepts_of_product rows prime_injective tailPrime_injective (fun _ => prime_covers)
    (fun i _ => row_upper (tailRow_mem i)) m hm h

private theorem block_mod (xs : Array Row) (hp : ∀ i, (idxPrime xs i).Prime) (m : ℕ) :
    blockAccepts xs (m % blockPeriod xs) ↔ blockAccepts xs m :=
  good_mod_iff (idxPrime xs) (idxCap xs) hp
    (fun e => threshold (e (.inl 0)).val (e (.inl 1)).val (e (.inl 2)).val ≤
      ∑ i : Fin xs.size, (entry xs i).score (e (.inr i)).val) m

theorem accepts_mod (m : ℕ) : accepts (m % period) ↔ accepts m :=
  block_mod rows primes_are_prime m

theorem period_pos : 0 < period :=
  Finset.prod_pos (fun i _ => pow_pos (primes_are_prime i).pos _)

theorem h4_of_residue_count
    (hr : (((range period).filter accepts).card : ℝ) / period < 0.072) :
    OMA.R_oeis_a302993_R1.H4 := by
  classical
  exact eventually_pow_upper
    (fun m : ℕ => 0 < m ∧ (199/100 : ℝ) < ∏ p ∈ m.primeFactors.filter (fun p => p ≤ 50000),
      (1 + 1 / (p : ℝ)^m.factorization p)) accepts
    (fun m h => (accepts_mod m).mpr (accepts_of_product m h.1 h.2)) period_pos hr

end A302993Upper

namespace A302993Upper

open Finset A302993CRT A302993UpperDP A302993UpperNumeric A302993RowIndex

abbrev HE := (i : Fin 3) → Fin (headC i + 1)
def need (v : HE) : ℕ := threshold (v 0).val (v 1).val (v 2).val
def wh (i : Fin 3) (e : Fin (headC i + 1)) := stateCount (headP i) (headC i) e.val
def blockTailPeriod (xs : Array Row) := ∏ i : Fin xs.size, (entry xs i).q

theorem need_le (v : HE) : need v ≤ 177 := by
  have h : ∀ a : Fin 10, ∀ b : Fin 8, ∀ c : Fin 6, threshold a b c ≤ 177 := by decide +kernel
  exact h (v 0) (v 1) (v 2)

private def tri : HE ≃ Fin 10 × (Fin 8 × Fin 6) where
  toFun v := (v 0, v 1, v 2)
  invFun t := Fin.cases t.1 (Fin.cases t.2.1 (Fin.cases t.2.2 (fun i => Fin.elim0 i)))
  left_inv v := by funext i; fin_cases i <;> rfl
  right_inv t := by rcases t with ⟨a,b,c⟩; rfl

set_option maxRecDepth 4096 in
theorem head_total :
    mass wh (fun v => prob 51 (need v)) = headTotal := by
  unfold mass
  rw [← tri.symm.sum_comp, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, Fin.prod_univ_three]
  unfold headTotal
  simp_rw [← sum_range_list, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro c _
  change stateCount 2 9 a.val * stateCount 3 7 b.val * stateCount 5 5 c.val *
      prob 51 (threshold a.val b.val c.val) =
    weight 2 9 a.val * (weight 3 7 b.val * (weight 5 5 c.val * prob 51 (threshold a.val b.val c.val)))
  simp only [stateCount, weight, Nat.mul_assoc]

private theorem scaled_fraction_bound {D C T H B P : ℕ}
    (hs : D * C ≤ T * H) (hsmall : 125 * H < 9 * D * B)
    (ht : 0 < T) (hb : 0 < B) (hp : P = B * T) : (C : ℝ) / P < 0.072 := by
  have hP : 0 < P := hp ▸ Nat.mul_pos hb ht
  have hn : 125 * C < 9 * P := by
    apply Nat.lt_of_mul_lt_mul_left (a := D)
    calc
      D * (125 * C) = 125 * (D * C) := by ac_rfl
      _ ≤ 125 * (T * H) := Nat.mul_le_mul_left _ hs
      _ = T * (125 * H) := by ac_rfl
      _ < T * (9 * D * B) := Nat.mul_lt_mul_of_pos_left hsmall ht
      _ = D * (9 * P) := by rw [hp]; ac_rfl
  apply (div_lt_iff₀ (by exact_mod_cast hP)).mpr
  have hr : 125 * (C : ℝ) < 9 * (P : ℝ) := by exact_mod_cast hn
  linarith

private theorem block_count_bound (xs : Array Row)
    (hp : ∀ i, (idxPrime xs i).Prime) (hi : Function.Injective (idxPrime xs))
    (ht : ∀ k, k ≤ 177 →
      precision * thresholdMass (fun i : Fin xs.size => weights xs i.val)
        (fun i => scores xs i.val) k ≤ blockTailPeriod xs * prob 51 k) :
    (((range (blockPeriod xs)).filter (blockAccepts xs)).card : ℝ) / blockPeriod xs < 0.072 := by
  let C := ((range (blockPeriod xs)).filter (blockAccepts xs)).card
  have hcard : C = mass wh (fun v => thresholdMass (fun i : Fin xs.size => weights xs i.val)
      (fun i => scores xs i.val) (need v)) := by
    exact card_threshold_range (idxPrime xs) (idxCap xs) hp hi need
      (fun i e => (entry xs i).score e.val)
  have hscaled : precision * C ≤ blockTailPeriod xs * headTotal := by
    rw [hcard, ← head_total]
    apply scale_mass_le
    exact fun v => ht (need v) (need_le v)
  have hpos : 0 < blockTailPeriod xs := by
    apply Finset.prod_pos
    intro i _
    exact pow_pos (hp (.inr i)).pos _
  have hperiod : blockPeriod xs = (2^9 * 3^7 * 5^5) * blockTailPeriod xs := by
    unfold blockPeriod
    rw [Fintype.prod_sum_type, Fin.prod_univ_three]
    rfl
  exact scaled_fraction_bound hscaled head_checked hpos (by decide) hperiod

theorem count_bound : (((range period).filter accepts).card : ℝ) / period < 0.072 :=
  block_count_bound rows primes_are_prime prime_injective tail_checked

end A302993Upper

theorem OMA.solution : OMA.R_oeis_a302993_R1.H4 :=
  A302993Upper.h4_of_residue_count A302993Upper.count_bound
