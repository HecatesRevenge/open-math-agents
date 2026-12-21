import OMAReductions.R_oeis_a224418_R2

-- Step oeis-a224418.R2.H1: hypothesis H1 of reduction oeis-a224418.R2
-- Credit: @pankajarm
-- Pure-GMP partition DP for p(0..400) + SWAR-GMP Kronecker/Barrett/Brent-Kung
-- Rabin irreducibility verifier for n = 2..400.

namespace OMA_oeis_a224418_R2_H1

open Finset Polynomial

/-! ### Part 1: Fast GMP `pow2` and packed `p(0..400)` DP -/

private def powNatGo : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | fuel + 1, b, e, acc =>
    match Nat.beq e 0 with
    | true => acc
    | false =>
      let acc' := match Nat.beq (e % 2) 1 with
        | true => acc * b
        | false => acc
      powNatGo fuel (b * b) (e / 2) acc'

private def pow2 (e : ℕ) : ℕ := powNatGo 25 2 e 1

private lemma powNatGo_eq : ∀ fuel b e acc : ℕ,
    e < 2 ^ fuel → powNatGo fuel b e acc = acc * b ^ e
  | 0, b, e, acc, he => by
    have h0 : e = 0 := by omega
    subst h0; simp [powNatGo]
  | fuel + 1, b, e, acc, he => by
    unfold powNatGo
    cases h0 : Nat.beq e 0
    · dsimp only
      have he2 : e / 2 < 2 ^ fuel := by
        have : 2 ^ (fuel + 1) = 2 ^ fuel * 2 := pow_succ 2 fuel
        omega
      rw [powNatGo_eq fuel (b * b) (e / 2) _ he2]
      have hdiv : e = 2 * (e / 2) + e % 2 := (Nat.div_add_mod e 2).symm
      have hr : e % 2 < 2 := Nat.mod_lt e (by decide)
      have hsq : (b * b) ^ (e / 2) = b ^ (2 * (e / 2)) := by
        rw [show b * b = b ^ 2 by ring, ← pow_mul]
      rcases (by omega : e % 2 = 0 ∨ e % 2 = 1) with h | h
      · simp only [h]
        rw [hsq]
        conv_rhs => rw [hdiv, h, add_zero]
      · simp only [h]
        rw [hsq]
        conv_rhs => rw [hdiv, h, pow_add, pow_one]
        ring
    · have he0 : e = 0 := Nat.beq_eq.mp h0
      subst he0; simp

private lemma pow2_eq (e : ℕ) (he : e < 2 ^ 25) : pow2 e = 2 ^ e := by
  unfold pow2
  rw [powNatGo_eq 25 2 e 1 he, one_mul]

private def Packed (W N : ℕ) (f : ℕ → ℕ) (V : ℕ) : Prop :=
  V = ∑ n ∈ Finset.range N, f n * 2 ^ (W * n) ∧ ∀ n < N, f n < 2 ^ W

private lemma sum_lt_pow_of_lt (W : ℕ) (f : ℕ → ℕ) :
    ∀ k : ℕ, (∀ i < k, f i < 2 ^ W) → ∑ i ∈ Finset.range k, f i * 2 ^ (W * i) < 2 ^ (W * k)
  | 0, _ => by simp
  | k + 1, hf => by
    rw [Finset.sum_range_succ]
    have ih := sum_lt_pow_of_lt W f k (fun i hi => hf i (by omega))
    have hk : f k ≤ 2 ^ W - 1 := Nat.le_sub_one_of_lt (hf k (by omega))
    have hmul : f k * 2 ^ (W * k) ≤ (2 ^ W - 1) * 2 ^ (W * k) := Nat.mul_le_mul_right _ hk
    have hpow : 2 ^ (W * (k + 1)) = 2 ^ W * 2 ^ (W * k) := by
      rw [← pow_add, show W * (k + 1) = W + W * k by ring]
    have h1 : 1 ≤ 2 ^ W := Nat.one_le_pow W 2 (by decide)
    have hsub : (2 ^ W - 1) * 2 ^ (W * k) + 2 ^ (W * k) = 2 ^ W * 2 ^ (W * k) := by
      rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel]
      exact Nat.le_mul_of_pos_left _ (by omega)
    omega

private lemma packed_lane_div (W N : ℕ) (f : ℕ → ℕ) (V : ℕ) (hP : Packed W N f V)
    (n : ℕ) (hn : n < N) :
    (V / 2 ^ (W * n)) % 2 ^ W = f n := by
  rcases hP with ⟨rfl, hlt⟩
  have hsplit : ∑ i ∈ Finset.range N, f i * 2 ^ (W * i) =
      (∑ i ∈ Finset.range n, f i * 2 ^ (W * i)) +
      (f n * 2 ^ (W * n) +
       (∑ j ∈ Finset.range (N - (n + 1)), f (n + 1 + j) * 2 ^ (W * j)) * 2 ^ (W * (n + 1))) := by
    have hN : N = n + 1 + (N - (n + 1)) := by omega
    conv_lhs => rw [hN, Finset.sum_range_add, Finset.sum_range_succ]
    rw [add_assoc]
    congr 1
    congr 1
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_assoc, ← pow_add, show W * (n + 1 + j) = W * j + W * (n + 1) by ring]
  rw [hsplit]
  set lo := ∑ i ∈ Finset.range n, f i * 2 ^ (W * i)
  set hi := ∑ j ∈ Finset.range (N - (n + 1)), f (n + 1 + j) * 2 ^ (W * j)
  have hlo : lo < 2 ^ (W * n) := sum_lt_pow_of_lt W f n (fun i hi' => hlt i (by omega))
  have hpos : 0 < 2 ^ (W * n) := Nat.pow_pos (by decide)
  have hpow1 : 2 ^ (W * (n + 1)) = 2 ^ W * 2 ^ (W * n) := by
    rw [← pow_add, show W * (n + 1) = W + W * n by ring]
  have hcomb : f n * 2 ^ (W * n) + hi * 2 ^ (W * (n + 1)) = (f n + hi * 2 ^ W) * 2 ^ (W * n) := by
    rw [hpow1]; ring
  rw [hcomb, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hlo, zero_add]
  rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (hlt n hn)]

private lemma packed_add_shift (W N s : ℕ) (f : ℕ → ℕ) (V : ℕ) (hP : Packed W N f V)
    (hs : 1 ≤ s)
    (hbnd : ∀ n < N, f n + (if s ≤ n then f (n - s) else 0) < 2 ^ W) :
    Packed W N (fun n => f n + if s ≤ n then f (n - s) else 0)
      ((V + V * 2 ^ (W * s)) % 2 ^ (W * N)) := by
  refine ⟨?_, hbnd⟩
  rcases hP with ⟨rfl, _⟩
  set f' : ℕ → ℕ := fun n => f n + if s ≤ n then f (n - s) else 0
  have hmain : (∑ i ∈ Finset.range N, f i * 2 ^ (W * i)) +
      (∑ i ∈ Finset.range N, f i * 2 ^ (W * i)) * 2 ^ (W * s) =
      (∑ n ∈ Finset.range N, f' n * 2 ^ (W * n)) +
      (∑ j ∈ Finset.Ico (N - s) N, f j * 2 ^ (W * (j + s - N))) * 2 ^ (W * N) := by
    rw [Finset.sum_mul]
    have hmul : ∑ i ∈ Finset.range N, f i * 2 ^ (W * i) * 2 ^ (W * s) =
        ∑ i ∈ Finset.range N, f i * 2 ^ (W * (i + s)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_assoc, ← pow_add, show W * (i + s) = W * i + W * s by ring]
    rw [hmul]
    have hcut : Finset.range N = Finset.range (N - s) ∪ Finset.Ico (N - s) N := by
      ext x; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range (N - s)) (Finset.Ico (N - s) N) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [Finset.mem_range] at hx1; simp only [Finset.mem_Ico] at hx2; omega
    conv_lhs => arg 2; rw [hcut, Finset.sum_union hdisj]
    have hhigh : ∑ j ∈ Finset.Ico (N - s) N, f j * 2 ^ (W * (j + s)) =
        (∑ j ∈ Finset.Ico (N - s) N, f j * 2 ^ (W * (j + s - N))) * 2 ^ (W * N) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j hj => ?_
      simp only [Finset.mem_Ico] at hj
      rw [mul_assoc, ← pow_add, show W * (j + s) = W * (j + s - N) + W * N by
        have : j + s - N + N = j + s := by omega
        calc W * (j + s) = W * (j + s - N + N) := by rw [this]
          _ = W * (j + s - N) + W * N := Nat.mul_add _ _ _]
    rw [hhigh, ← add_assoc]
    congr 1
    have hlow' : ∑ i ∈ Finset.range (N - s), f i * 2 ^ (W * (i + s)) =
        ∑ n ∈ Finset.range N, (if s ≤ n then f (n - s) else 0) * 2 ^ (W * n) := by
      have hIco : ∑ n ∈ Finset.Ico s N, f (n - s) * 2 ^ (W * n) =
          ∑ i ∈ Finset.range (N - s), f i * 2 ^ (W * (i + s)) := by
        refine Finset.sum_nbij' (fun n => n - s) (fun i => i + s) ?_ ?_ ?_ ?_ ?_
        · intro n hn; simp only [Finset.mem_Ico, Finset.mem_range] at hn ⊢; omega
        · intro i hi; simp only [Finset.mem_range, Finset.mem_Ico] at hi ⊢; omega
        · intro n hn; simp only [Finset.mem_Ico] at hn; omega
        · intro i _; omega
        · intro n hn; simp only [Finset.mem_Ico] at hn
          have : n - s + s = n := by omega
          rw [this]
      rw [← hIco]
      symm
      simp_rw [ite_mul, zero_mul]
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext n; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
    rw [hlow', ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    dsimp only [f']
    ring
  rw [hmain, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (sum_lt_pow_of_lt W f' N hbnd)]

private def pSet (M n : ℕ) : Finset (Nat.Partition n) :=
  Finset.univ.filter (fun π => ∀ x ∈ π.parts, x ≤ M)

private def pCap (M c n : ℕ) : Finset (Nat.Partition n) :=
  Finset.univ.filter (fun π => (∀ x ∈ π.parts, x ≤ M) ∧ π.parts.count M < c)

private lemma pSet_zero (n : ℕ) : (pSet 0 n).card = if n = 0 then 1 else 0 := by
  by_cases hn : n = 0
  · subst hn
    rw [if_pos rfl, Finset.card_eq_one]
    refine ⟨⟨0, by simp, by simp⟩, ?_⟩
    ext π
    simp only [pSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro _
      ext a
      simp only [Multiset.count_zero]
      exact Multiset.count_eq_zero.mpr (fun hx => by
        have hpos := π.parts_pos hx
        have hsum := Multiset.sum_eq_zero_iff.mp π.parts_sum a hx
        omega)
    · rintro rfl; simp
  · rw [if_neg hn, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro π hπ
    simp only [pSet, Finset.mem_filter] at hπ
    have hne : π.parts ≠ 0 := by
      intro h0
      have := π.parts_sum
      rw [h0, Multiset.sum_zero] at this
      exact hn this.symm
    obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hne
    have hpos := π.parts_pos hx
    have hle := hπ.2 x hx
    omega

private lemma pCap_card_lt (M c n : ℕ) (hn : n < 401) : (pCap M c n).card < 2 ^ 403 := by
  have hle1 : (pCap M c n).card ≤ Fintype.card (Nat.Partition n) := by
    calc (pCap M c n).card ≤ (Finset.univ : Finset (Nat.Partition n)).card :=
          Finset.card_le_card (Finset.subset_univ _)
      _ = Fintype.card (Nat.Partition n) := Finset.card_univ
  have hle2 : Fintype.card (Nat.Partition n) ≤ Fintype.card (Composition n) :=
    Fintype.card_le_of_surjective _ Nat.Partition.ofComposition_surj
  rw [composition_card] at hle2
  have hlt : 2 ^ (n - 1) < 2 ^ 403 := Nat.pow_lt_pow_right (by decide) (by omega)
  omega

private lemma pCap_one (M n : ℕ) : pCap (M + 1) 1 n = pSet M n := by
  ext π
  simp only [pCap, pSet, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hle, hcnt⟩ x hx
    have hle' := hle x hx
    have hne : x ≠ M + 1 := by
      intro hEq; subst hEq
      have := Multiset.count_pos.mpr hx
      omega
    omega
  · intro hle
    refine ⟨fun x hx => by have := hle x hx; omega, ?_⟩
    have hnot : M + 1 ∉ π.parts := fun hmem => by have := hle (M + 1) hmem; omega
    rw [Multiset.count_eq_zero_of_notMem hnot]
    decide

private lemma pCap_eq_pSet (M c n : ℕ) (hM : 1 ≤ M) (hc : n < c * M) :
    pCap M c n = pSet M n := by
  ext π
  simp only [pCap, pSet, Finset.mem_filter, Finset.mem_univ, true_and, and_iff_left_iff_imp]
  intro _
  have hle : π.parts.count M * M ≤ π.parts.sum := by
    have hsub : Multiset.replicate (π.parts.count M) M ≤ π.parts :=
      Multiset.le_iff_count.mpr fun a => by
        by_cases ha : a = M
        · subst ha; simp
        · simp [Multiset.count_replicate, Ne.symm ha]
    obtain ⟨t, ht⟩ := Multiset.le_iff_exists_add.mp hsub
    have hsum : (Multiset.replicate (π.parts.count M) M).sum ≤ π.parts.sum := by
      conv_rhs => rw [ht, Multiset.sum_add]
      exact Nat.le_add_right _ _
    simpa [Multiset.sum_replicate] using hsum
  rw [π.parts_sum] at hle
  by_contra hge
  have : c * M ≤ π.parts.count M * M := Nat.mul_le_mul_right M (by omega)
  omega

private lemma pCap_double (M c n : ℕ) (hM : 1 ≤ M) (hc : 1 ≤ c) :
    (pCap M (2 * c) n).card =
      (pCap M c n).card + if c * M ≤ n then (pCap M c (n - c * M)).card else 0 := by
  have hpart := (Finset.card_filter_add_card_filter_not (s := pCap M (2 * c) n)
    (p := fun π => π.parts.count M < c)).symm
  rw [hpart]
  have h1 : (pCap M (2 * c) n).filter (fun π => π.parts.count M < c) = pCap M c n := by
    ext π
    simp only [pCap, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨hle, _⟩, hlt⟩; exact ⟨hle, hlt⟩
    · rintro ⟨hle, hlt⟩; exact ⟨⟨hle, by omega⟩, hlt⟩
  rw [h1]
  congr 1
  by_cases hle : c * M ≤ n
  · rw [if_pos hle]
    have hsub_mem : ∀ π ∈ (pCap M (2 * c) n).filter (fun π => ¬ π.parts.count M < c),
        Multiset.replicate c M ≤ π.parts := by
      intro π hπ
      simp only [Finset.mem_filter, not_lt] at hπ
      rw [Multiset.le_iff_count]
      intro a
      by_cases ha : a = M
      · subst ha; simp [hπ.2]
      · simp [Multiset.count_replicate, Ne.symm ha]
    refine Finset.card_bij
      (fun π hπ =>
        (⟨π.parts - Multiset.replicate c M,
          fun hx => π.parts_pos (Multiset.mem_of_le (Multiset.sub_le_self _ _) hx),
          by
            have hadd := Multiset.sub_add_cancel (hsub_mem π hπ)
            have hsum := congrArg Multiset.sum hadd
            simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, π.parts_sum] at hsum
            omega⟩ : Nat.Partition (n - c * M)))
      ?_ ?_ ?_
    · intro π hπ
      have hπ' := hπ
      simp only [pCap, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hπ' ⊢
      refine ⟨fun x hx => hπ'.1.1 x (Multiset.mem_of_le (Multiset.sub_le_self _ _) hx), ?_⟩
      rw [Multiset.count_sub, Multiset.count_replicate_self]
      omega
    · intro π₁ hπ₁ π₂ hπ₂ heq
      have h1' := congrArg Nat.Partition.parts heq
      dsimp only at h1'
      ext
      have := congrArg (· + Multiset.replicate c M) h1'
      rw [Multiset.sub_add_cancel (hsub_mem π₁ hπ₁),
          Multiset.sub_add_cancel (hsub_mem π₂ hπ₂)] at this
      rw [this]
    · intro π' hπ'
      simp only [pCap, Finset.mem_filter, Finset.mem_univ, true_and] at hπ'
      refine ⟨⟨π'.parts + Multiset.replicate c M,
        fun hx => by
          rw [Multiset.mem_add] at hx
          rcases hx with hx1 | hx2
          · exact π'.parts_pos hx1
          · rw [Multiset.mem_replicate] at hx2; omega,
        by simp [π'.parts_sum, hle]⟩, ?_, ?_⟩
      · simp only [pCap, Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
        refine ⟨⟨fun x hx => by
          rw [Multiset.mem_add] at hx
          rcases hx with hx1 | hx2
          · exact hπ'.1 x hx1
          · rw [Multiset.mem_replicate] at hx2; omega, ?_⟩, ?_⟩
        · rw [Multiset.count_add, Multiset.count_replicate_self]; omega
        · rw [Multiset.count_add, Multiset.count_replicate_self]; omega
      · ext; simp
  · rw [if_neg hle, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro π hπ
    simp only [Finset.mem_filter, not_lt] at hπ
    have hsub : Multiset.replicate c M ≤ π.parts := by
      rw [Multiset.le_iff_count]
      intro a
      by_cases ha : a = M
      · subst ha; simp [hπ.2]
      · simp [Multiset.count_replicate, Ne.symm ha]
    obtain ⟨t, ht⟩ := Multiset.le_iff_exists_add.mp hsub
    have hsum : (Multiset.replicate c M).sum ≤ π.parts.sum := by
      rw [ht, Multiset.sum_add]; exact Nat.le_add_right _ _
    simp only [Multiset.sum_replicate, smul_eq_mul, π.parts_sum] at hsum
    omega

private lemma pSet_eq_univ (M n : ℕ) (h : n ≤ M) :
    (pSet M n).card = OMA.S_oeis_a224418.p n := by
  have : pSet M n = Finset.univ := by
    ext π
    simp only [pSet, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    intro x hx
    exact le_trans (Nat.Partition.le_of_mem_parts hx) h
  rw [this, Finset.card_univ, OMA.S_oeis_a224418.p]

private lemma land_two_pow_sub_one (x k : ℕ) : Nat.land x (2 ^ k - 1) = x % 2 ^ k := by
  apply Nat.eq_of_testBit_eq
  intro i
  change (x &&& (2 ^ k - 1)).testBit i = _
  rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one, Nat.testBit_mod_two_pow]
  by_cases hi : i < k <;> simp [hi]

private def runPCap (mask M : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, V => V
  | steps + 1, c, V =>
    if Nat.blt 400 (c * M) then V
    else runPCap mask M steps (2 * c) (Nat.land (V + (V <<< (403 * (c * M)))) mask)

private def runPRange (mask : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, V => V
  | len + 1, M, V => runPRange mask len (M + 1) (runPCap mask (M + 1) 9 1 V)

private lemma runPCap_sound (mask M : ℕ) (hmask : mask = 2 ^ (403 * 401) - 1) (hM : 1 ≤ M) :
    ∀ steps c V : ℕ,
      1 ≤ c →
      400 < 2 ^ steps * c * M →
      Packed 403 401 (fun n => (pCap M c n).card) V →
      Packed 403 401 (fun n => (pSet M n).card) (runPCap mask M steps c V)
  | 0, c, V, _, hlt, hP => by
    have hlt' : 400 < c * M := by simpa using hlt
    refine ⟨?_, ?_⟩
    · rw [hP.1]
      refine Finset.sum_congr rfl fun n hn => ?_
      simp only [Finset.mem_range] at hn
      dsimp only
      rw [pCap_eq_pSet M c n hM (by omega)]
    · intro n hn
      dsimp only
      rw [← pCap_eq_pSet M c n hM (by omega)]
      exact hP.2 n hn
  | steps + 1, c, V, hc, hlt, hP => by
    unfold runPCap
    split_ifs with hstop
    · have hlt' : 400 < c * M := Nat.blt_eq.mp hstop
      refine ⟨?_, ?_⟩
      · rw [hP.1]
        refine Finset.sum_congr rfl fun n hn => ?_
        simp only [Finset.mem_range] at hn
        dsimp only
        rw [pCap_eq_pSet M c n hM (by omega)]
      · intro n hn
        dsimp only
        rw [← pCap_eq_pSet M c n hM (by omega)]
        exact hP.2 n hn
    · have hcm : 1 ≤ c * M := Nat.mul_pos hc hM
      have hbnd : ∀ n < 401, (pCap M c n).card +
          (if c * M ≤ n then (pCap M c (n - c * M)).card else 0) < 2 ^ 403 := by
        intro n hn
        rw [← pCap_double M c n hM hc]
        exact pCap_card_lt M (2 * c) n hn
      have hP1 := packed_add_shift 403 401 (c * M) (fun n => (pCap M c n).card) V hP hcm hbnd
      have hfun : (fun n => (pCap M c n).card + if c * M ≤ n then (pCap M c (n - c * M)).card else 0) =
          (fun n => (pCap M (2 * c) n).card) := by
        funext n; exact (pCap_double M c n hM hc).symm
      rw [hfun] at hP1
      have hstep_eq : Nat.land (V + (V <<< (403 * (c * M)))) mask =
          (V + V * 2 ^ (403 * (c * M))) % 2 ^ (403 * 401) := by
        rw [hmask, land_two_pow_sub_one, Nat.shiftLeft_eq]
      rw [← hstep_eq] at hP1
      have hlt' : 400 < 2 ^ steps * (2 * c) * M := by
        have : 2 ^ (steps + 1) * c * M = 2 ^ steps * (2 * c) * M := by rw [pow_succ]; ring
        omega
      exact runPCap_sound mask M hmask hM steps (2 * c) _ (by omega) hlt' hP1

private lemma runPRange_sound (mask : ℕ) (hmask : mask = 2 ^ (403 * 401) - 1) :
    ∀ len M V : ℕ,
      Packed 403 401 (fun n => (pSet M n).card) V →
      Packed 403 401 (fun n => (pSet (M + len) n).card) (runPRange mask len M V)
  | 0, M, V, hP => by simpa [runPRange] using hP
  | len + 1, M, V, hP => by
    unfold runPRange
    have hPcap : Packed 403 401 (fun n => (pCap (M + 1) 1 n).card) V := by
      have hfun : (fun n => (pCap (M + 1) 1 n).card) = (fun n => (pSet M n).card) := by
        funext n; rw [pCap_one]
      rwa [hfun]
    have hlt1 : 400 < 2 ^ 9 * 1 * (M + 1) := by
      have : 2 ^ 9 = 512 := by decide
      omega
    have hP1 := runPCap_sound mask (M + 1) hmask (by omega) 9 1 V (by omega) hlt1 hPcap
    have hres := runPRange_sound mask hmask len (M + 1) _ hP1
    rwa [show M + 1 + len = M + (len + 1) by omega] at hres

private def P400 : ℕ :=
  runPRange (pow2 (403 * 401) - 1) 400 0 1

private def P400_LIT : ℕ := [1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, 56, 77, 101, 135, 176, 231, 297, 385, 490, 627, 792, 1002, 1255, 1575, 1958, 2436, 3010, 3718, 4565, 5604, 6842, 8349, 10143, 12310, 14883, 17977, 21637, 26015, 31185, 37338, 44583, 53174, 63261, 75175, 89134, 105558, 124754, 147273, 173525, 204226, 239943, 281589, 329931, 386155, 451276, 526823, 614154, 715220, 831820, 966467, 1121505, 1300156, 1505499, 1741630, 2012558, 2323520, 2679689, 3087735, 3554345, 4087968, 4697205, 5392783, 6185689, 7089500, 8118264, 9289091, 10619863, 12132164, 13848650, 15796476, 18004327, 20506255, 23338469, 26543660, 30167357, 34262962, 38887673, 44108109, 49995925, 56634173, 64112359, 72533807, 82010177, 92669720, 104651419, 118114304, 133230930, 150198136, 169229875, 190569292, 214481126, 241265379, 271248950, 304801365, 342325709, 384276336, 431149389, 483502844, 541946240, 607163746, 679903203, 761002156, 851376628, 952050665, 1064144451, 1188908248, 1327710076, 1482074143, 1653668665, 1844349560, 2056148051, 2291320912, 2552338241, 2841940500, 3163127352, 3519222692, 3913864295, 4351078600, 4835271870, 5371315400, 5964539504, 6620830889, 7346629512, 8149040695, 9035836076, 10015581680, 11097645016, 12292341831, 13610949895, 15065878135, 16670689208, 18440293320, 20390982757, 22540654445, 24908858009, 27517052599, 30388671978, 33549419497, 37027355200, 40853235313, 45060624582, 49686288421, 54770336324, 60356673280, 66493182097, 73232243759, 80630964769, 88751778802, 97662728555, 107438159466, 118159068427, 129913904637, 142798995930, 156919475295, 172389800255, 189334822579, 207890420102, 228204732751, 250438925115, 274768617130, 301384802048, 330495499613, 362326859895, 397125074750, 435157697830, 476715857290, 522115831195, 571701605655, 625846753120, 684957390936, 749474411781, 819876908323, 896684817527, 980462880430, 1071823774337, 1171432692373, 1280011042268, 1398341745571, 1527273599625, 1667727404093, 1820701100652, 1987276856363, 2168627105469, 2366022741845, 2580840212973, 2814570987591, 3068829878530, 3345365983698, 3646072432125, 3972999029388, 4328363658647, 4714566886083, 5134205287973, 5590088317495, 6085253859260, 6622987708040, 7206841706490, 7840656226137, 8528581302375, 9275102575355, 10085065885767, 10963707205259, 11916681236278, 12950095925895, 14070545699287, 15285151248481, 16601598107914, 18028182516671, 19573856161145, 21248279009367, 23061871173849, 25025873760111, 27152408925615, 29454549941750, 31946390696157, 34643126322519, 37561133582570, 40718063627362, 44132934884255, 47826239745920, 51820051838712, 56138148670947, 60806135438329, 65851585970275, 71304185514919, 77195892663512, 83561103925871, 90436839668817, 97862933703585, 105882246722733, 114540884553038, 123888443077259, 133978259344888, 144867692496445, 156618412527946, 169296722391554, 182973889854026, 197726516681672, 213636919820625, 230793554364681, 249291451168559, 269232701252579, 290726957916112, 313891991306665, 338854264248680, 365749566870782, 394723676655357, 425933084409356, 459545750448675, 495741934760846, 534715062908609, 576672674947168, 621837416509615, 670448123060170, 722760953690372, 779050629562167, 839611730366814, 904760108316360, 974834369944625, 1050197489931117, 1131238503938606, 1218374349844333, 1312051800816215, 1412749565173450, 1520980492851175, 1637293969337171, 1762278433057269, 1896564103591584, 2040825852575075, 2195786311682516, 2362219145337711, 2540952590045698, 2732873183547535, 2938929793929555, 3160137867148997, 3397584011986773, 3652430836071053, 3925922161489422, 4219388528587095, 4534253126900886, 4872038056472084, 5234371069753672, 5622992691950605, 6039763882095515, 6486674127079088, 6965850144195831, 7479565078510584, 8030248384943040, 8620496275465025, 9253082936723602, 9930972392403501, 10657331232548839, 11435542077822104, 12269218019229465, 13162217895057704, 14118662665280005, 15142952738857194, 16239786535829663, 17414180133147295, 18671488299600364, 20017426762576945, 21458096037352891, 23000006655487337, 24650106150830490, 26415807633566326, 28305020340996003, 30326181989842964, 32488293351466654, 34800954869440830, 37274405776748077, 39919565526999991, 42748078035954696, 45772358543578028, 49005643635237875, 52462044228828641, 56156602112874289, 60105349839666544, 64325374609114550, 68834885946073850, 73653287861850339, 78801255302666615, 84300815636225119, 90175434980549623, 96450110192202760, 103151466321735325, 110307860425292772, 117949491546113972, 126108517833796355, 134819180623301520, 144117936527873832, 154043597379576030, 164637479165761044, 175943559810422753, 188008647052292980, 200882556287683159, 214618299743286299, 229272286871217150, 244904537455382406, 261578907351144125, 279363328483702152, 298330063062758076, 318555973788329084, 340122810048577428, 363117512048110005, 387632532919029223, 413766180933342362, 441622981929358437, 471314064268398780, 502957566506000020, 536679070310691121, 572612058898037559, 610898403751884101, 651688879997206959, 695143713458946040, 741433159884081684, 790738119649411319, 843250788562528427, 899175348396088349, 958728697912338045, 1022141228367345362, 1089657644424399782, 1161537834849962850, 1238057794119125085, 1319510599727473500, 1406207446561484054, 1498478743590581081, 1596675274490756791, 1701169427975813525, 1812356499739472950, 1930656072350465812, 2056513475336633805, 2190401332423765131, 2332821198543892336, 2484305294265418180, 2645418340688763701, 2816759503217942792, 2998964447736452194, 3192707518433532826, 3398704041358160275, 3617712763867604423, 3850538434667429186, 4098034535626594791, 4361106170762284114, 4640713124699623515, 4937873096788191655, 5253665124416975163, 5589233202595404488, 5945790114707874597, 6324621482504294325, 6727090051741041926].foldr (fun a acc => a + acc * 2 ^ 403) 0

private def P400_eq_lit : PLift (P400 = P400_LIT) := ⟨by decide +kernel⟩

private lemma P400_packed : Packed 403 401 OMA.S_oeis_a224418.p P400 := by
  have h0 : Packed 403 401 (fun n => (pSet 0 n).card) 1 := by
    refine ⟨?_, ?_⟩
    · rw [Finset.sum_eq_single 0]
      · simp [pSet_zero]
      · intro b _ hb; simp [pSet_zero, hb]
      · intro h; simp at h
    · intro n _
      dsimp only
      rw [pSet_zero]
      split_ifs <;> exact lt_of_lt_of_le (by decide : _ < 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by decide : 1 ≤ 403))
  have hrun := runPRange_sound (pow2 (403 * 401) - 1)
    (by rw [pow2_eq _ (by decide)]) 400 0 1 h0
  refine ⟨?_, ?_⟩
  · unfold P400; rw [hrun.1]
    refine Finset.sum_congr rfl fun n hn => ?_
    simp only [Finset.mem_range] at hn
    dsimp only
    rw [pSet_eq_univ 400 n (by omega)]
  · intro n hn
    rw [← pSet_eq_univ 400 n (by omega)]
    exact hrun.2 n hn

/-! ### Part 2: 80-bit SWAR-GMP Polynomial Encoding & Soundness -/

private def lane80 (V i : ℕ) : ℕ := (V >>> (80 * i)) % 2 ^ 80

private noncomputable def decode (q m V : ℕ) : (ZMod q)[X] :=
  ∑ i ∈ Finset.range m, C ((lane80 V i : ℕ) : ZMod q) * X ^ i

private def Valid (B m V : ℕ) : Prop :=
  V < 2 ^ (80 * m) ∧ ∀ i < m, lane80 V i < B

private lemma lane80_eq_div (V i : ℕ) : lane80 V i = (V / 2 ^ (80 * i)) % 2 ^ 80 := by
  simp [lane80, Nat.shiftRight_eq_div_pow]

private lemma lane80_lt (V i : ℕ) : lane80 V i < 2 ^ 80 := by
  rw [lane80_eq_div]; exact Nat.mod_lt _ (by positivity)

private lemma valid_packed {B m V : ℕ} (hB : B ≤ 2 ^ 80) (hV : Valid B m V) :
    Packed 80 m (lane80 V) V := by
  refine ⟨?_, fun i hi => lt_of_lt_of_le (hV.2 i hi) hB⟩
  have hgen : ∀ k U : ℕ, U < 2 ^ (80 * k) → U = ∑ i ∈ Finset.range k, lane80 U i * 2 ^ (80 * i) := by
    intro k
    induction k with
    | zero =>
      intro U hU
      have : U = 0 := by simpa using hU
      simp [this]
    | succ k ih =>
      intro U hU
      have hdiv : U / 2 ^ 80 < 2 ^ (80 * k) := by
        rw [Nat.div_lt_iff_lt_mul (by positivity : 0 < 2 ^ 80)]
        rw [← pow_add, show 80 * k + 80 = 80 * (k + 1) by ring]
        exact hU
      have hih := ih (U / 2 ^ 80) hdiv
      have hsum_shift : 2 ^ 80 * ∑ i ∈ Finset.range k, lane80 (U / 2 ^ 80) i * 2 ^ (80 * i) =
          ∑ i ∈ Finset.range k, lane80 U (i + 1) * 2 ^ (80 * (i + 1)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hl : lane80 (U / 2 ^ 80) i = lane80 U (i + 1) := by
          rw [lane80_eq_div, lane80_eq_div, Nat.div_div_eq_div_mul, ← pow_add,
            show 80 + 80 * i = 80 * (i + 1) by ring]
        rw [hl, ← mul_assoc, mul_comm (2 ^ 80) (lane80 U (i + 1)), mul_assoc, ← pow_add,
          show 80 + 80 * i = 80 * (i + 1) by ring]
      calc U = 2 ^ 80 * (U / 2 ^ 80) + U % 2 ^ 80 := (Nat.div_add_mod U (2 ^ 80)).symm
        _ = (∑ i ∈ Finset.range k, lane80 U (i + 1) * 2 ^ (80 * (i + 1))) + lane80 U 0 * 2 ^ (80 * 0) := by
            rw [hih, hsum_shift, lane80_eq_div]; simp only [mul_zero, pow_zero, Nat.div_one, mul_one]
        _ = ∑ i ∈ Finset.range (k + 1), lane80 U i * 2 ^ (80 * i) := (Finset.sum_range_succ' (fun i => lane80 U i * 2 ^ (80 * i)) k).symm
  exact hgen m V hV.1

private lemma valid_of_sum {B m : ℕ} (hB : B ≤ 2 ^ 80) (a : ℕ → ℕ) (ha : ∀ i < m, a i < B) :
    let V := ∑ i ∈ Finset.range m, a i * 2 ^ (80 * i)
    Valid B m V ∧ ∀ i < m, lane80 V i = a i := by
  intro V
  have hlt80 : ∀ i < m, a i < 2 ^ 80 := fun i hi => lt_of_lt_of_le (ha i hi) hB
  have hP : Packed 80 m a V := ⟨rfl, hlt80⟩
  have hlane : ∀ i < m, lane80 V i = a i := fun i hi => by
    rw [lane80_eq_div]; exact packed_lane_div 80 m a V hP i hi
  exact ⟨⟨sum_lt_pow_of_lt 80 a m hlt80, fun i hi => by rw [hlane i hi]; exact ha i hi⟩, hlane⟩

private lemma valid_mono {B1 B2 m V : ℕ} (h : B1 ≤ B2) (hV : Valid B1 m V) : Valid B2 m V :=
  ⟨hV.1, fun i hi => lt_of_lt_of_le (hV.2 i hi) h⟩

private lemma valid_weaken_len {B m1 m2 V : ℕ} (hm : m1 ≤ m2) (hB : 0 < B) (hV : Valid B m1 V) :
    Valid B m2 V := by
  refine ⟨lt_of_lt_of_le hV.1 (Nat.pow_le_pow_right (by decide) (by omega)), fun i hi => ?_⟩
  by_cases h1 : i < m1
  · exact hV.2 i h1
  · have hge : 2 ^ (80 * m1) ≤ 2 ^ (80 * i) := Nat.pow_le_pow_right (by decide) (by omega)
    rw [lane80_eq_div, Nat.div_eq_of_lt (lt_of_lt_of_le hV.1 hge)]
    simpa using hB

private lemma decode_weaken_len {q m1 m2 V : ℕ} (hm : m1 ≤ m2) (hV : V < 2 ^ (80 * m1)) :
    decode q m2 V = decode q m1 V := by
  unfold decode
  have hsub : Finset.range m1 ⊆ Finset.range m2 := Finset.range_mono hm
  rw [← Finset.sum_subset hsub]
  intro i hi1 hi2
  simp only [Finset.mem_range] at hi1 hi2
  have hge : 2 ^ (80 * m1) ≤ 2 ^ (80 * i) := Nat.pow_le_pow_right (by decide) (by omega)
  rw [lane80_eq_div, Nat.div_eq_of_lt (lt_of_lt_of_le hV hge)]
  simp

private lemma testBit_packed (m : ℕ) (a : ℕ → ℕ) (ha : ∀ i < m, a i < 2 ^ 80) :
    ∀ k : ℕ, (∑ i ∈ Finset.range m, a i * 2 ^ (80 * i)).testBit k =
      if k / 80 < m then (a (k / 80)).testBit (k % 80) else false := by
  induction m with
  | zero => intro k; simp
  | succ m ih =>
    intro k
    rw [Finset.sum_range_succ]
    set lo := ∑ i ∈ Finset.range m, a i * 2 ^ (80 * i)
    have hlo : lo < 2 ^ (80 * m) := sum_lt_pow_of_lt 80 a m (fun i hi => ha i (by omega))
    rw [add_comm, mul_comm (a m) (2 ^ (80 * m)), Nat.testBit_two_pow_mul_add (a m) hlo k]
    by_cases hlt : k < 80 * m
    · rw [if_pos hlt]
      have hdiv : k / 80 < m := by omega
      have hdiv1 : k / 80 < m + 1 := by omega
      rw [if_pos hdiv1]
      have hih := ih (fun i hi => ha i (by omega)) k
      rw [if_pos hdiv] at hih
      exact hih
    · rw [if_neg hlt]
      by_cases hdiv : k / 80 = m
      · rw [if_pos (by omega), hdiv]
        congr 1; omega
      · have hgt : m < k / 80 := by omega
        rw [if_neg (by omega)]
        apply Nat.testBit_lt_two_pow
        have h80 : 80 ≤ k - 80 * m := by omega
        exact lt_of_lt_of_le (ha m (by omega)) (Nat.pow_le_pow_right (by decide : 0 < 2) h80)

private lemma ones_eq_sum (m : ℕ) :
    (2 ^ (80 * m) - 1) / (2 ^ 80 - 1) = ∑ i ∈ Finset.range m, 2 ^ (80 * i) := by
  have hmul : (∑ i ∈ Finset.range m, 2 ^ (80 * i)) * (2 ^ 80 - 1) = 2 ^ (80 * m) - 1 := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, add_mul, ih]
      have h1 : 1 ≤ 2 ^ (80 * m) := Nat.one_le_pow _ _ (by decide)
      have h2 : 1 ≤ 2 ^ 80 := Nat.one_le_pow _ _ (by decide)
      have hpow : 2 ^ (80 * m) * 2 ^ 80 = 2 ^ (80 * (m + 1)) := by
        rw [← pow_add, show 80 * m + 80 = 80 * (m + 1) by ring]
      rw [Nat.mul_sub_left_distrib, mul_one, hpow]
      omega
  rw [← hmul, Nat.mul_div_cancel _ (by decide : 0 < 2 ^ 80 - 1)]

private lemma ones_mul_eq_sum (m d : ℕ) :
    ((2 ^ (80 * m) - 1) / (2 ^ 80 - 1)) * d = ∑ i ∈ Finset.range m, d * 2 ^ (80 * i) := by
  rw [ones_eq_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => mul_comm _ _

private lemma valid_add {B1 B2 m A B : ℕ} (hB : B1 + B2 ≤ 2 ^ 80)
    (hA : Valid B1 m A) (hB' : Valid B2 m B) :
    Valid (B1 + B2) m (A + B) ∧ ∀ i < m, lane80 (A + B) i = lane80 A i + lane80 B i := by
  have hPA := (valid_packed (by omega) hA).1
  have hPB := (valid_packed (by omega) hB').1
  have hsum : A + B = ∑ i ∈ Finset.range m, (lane80 A i + lane80 B i) * 2 ^ (80 * i) := by
    conv_lhs => rw [hPA, hPB]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hsum]
  exact valid_of_sum hB (fun i => lane80 A i + lane80 B i) (fun i hi => by
    have := hA.2 i hi; have := hB'.2 i hi; omega)

private lemma decode_add {q B1 B2 m A B : ℕ} (hB : B1 + B2 ≤ 2 ^ 80)
    (hA : Valid B1 m A) (hB' : Valid B2 m B) :
    decode q m (A + B) = decode q m A + decode q m B := by
  have h := (valid_add hB hA hB').2
  unfold decode
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [h i (Finset.mem_range.mp hi), Nat.cast_add, map_add]
  ring

private lemma valid_mul_scalar {B m c A : ℕ} (hB : c * B ≤ 2 ^ 80) (hc : 0 < c)
    (hA : Valid B m A) :
    Valid (c * B) m (c * A) ∧ ∀ i < m, lane80 (c * A) i = c * lane80 A i := by
  have hB80 : B ≤ 2 ^ 80 := by
    calc B = 1 * B := (one_mul B).symm
      _ ≤ c * B := Nat.mul_le_mul_right B hc
      _ ≤ 2 ^ 80 := hB
  have hPA := (valid_packed hB80 hA).1
  have hsum : c * A = ∑ i ∈ Finset.range m, (c * lane80 A i) * 2 ^ (80 * i) := by
    conv_lhs => rw [hPA]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hsum]
  exact valid_of_sum hB (fun i => c * lane80 A i) (fun i hi =>
    Nat.mul_lt_mul_of_pos_left (hA.2 i hi) hc)

private lemma decode_mul_scalar {q B m c A : ℕ} (hB : c * B ≤ 2 ^ 80) (hc : 0 < c)
    (hA : Valid B m A) :
    decode q m (c * A) = C (c : ZMod q) * decode q m A := by
  have h := (valid_mul_scalar hB hc hA).2
  unfold decode
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [h i (Finset.mem_range.mp hi), Nat.cast_mul, map_mul]
  ring

private lemma valid_shiftLeft {B m s A : ℕ} (hB : B ≤ 2 ^ 80) (hBpos : 0 < B) (hA : Valid B m A) :
    Valid B (m + s) (A <<< (80 * s)) ∧
    ∀ i < m + s, lane80 (A <<< (80 * s)) i = if s ≤ i then lane80 A (i - s) else 0 := by
  have hPA := (valid_packed hB hA).1
  have hsum : A <<< (80 * s) =
      ∑ i ∈ Finset.range (m + s), (if s ≤ i then lane80 A (i - s) else 0) * 2 ^ (80 * i) := by
    rw [Nat.shiftLeft_eq]
    conv_lhs => rw [hPA, Finset.sum_mul]
    have hmul : ∑ i ∈ Finset.range m, lane80 A i * 2 ^ (80 * i) * 2 ^ (80 * s) =
        ∑ i ∈ Finset.range m, lane80 A i * 2 ^ (80 * (i + s)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_assoc, ← pow_add, show 80 * i + 80 * s = 80 * (i + s) by ring]
    rw [hmul]
    symm
    simp_rw [ite_mul, zero_mul]
    rw [← Finset.sum_filter]
    have hfilt : (Finset.range (m + s)).filter (fun i => s ≤ i) = Finset.Ico s (m + s) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
    rw [hfilt]
    refine Finset.sum_nbij' (fun i => i - s) (fun j => j + s) ?_ ?_ ?_ ?_ ?_
    · intro i hi; simp only [Finset.mem_Ico, Finset.mem_range] at hi ⊢; omega
    · intro j hj; simp only [Finset.mem_range, Finset.mem_Ico] at hj ⊢; omega
    · intro i hi; simp only [Finset.mem_Ico] at hi; omega
    · intro j _; omega
    · intro i hi; simp only [Finset.mem_Ico] at hi
      have : i - s + s = i := by omega
      rw [this]
  rw [hsum]
  exact valid_of_sum hB (fun i => if s ≤ i then lane80 A (i - s) else 0) (fun i hi => by
    split_ifs with hsi
    · exact hA.2 (i - s) (by omega)
    · exact hBpos)

private lemma decode_shiftLeft {q B m s A : ℕ} (hB : B ≤ 2 ^ 80) (hBpos : 0 < B) (hA : Valid B m A) :
    decode q (m + s) (A <<< (80 * s)) = decode q m A * X ^ s := by
  have h := (valid_shiftLeft (s := s) hB hBpos hA).2
  unfold decode
  have h1 : ∑ i ∈ Finset.range (m + s), C ((lane80 (A <<< (80 * s)) i : ℕ) : ZMod q) * X ^ i =
      ∑ i ∈ Finset.Ico s (m + s), C ((lane80 A (i - s) : ℕ) : ZMod q) * X ^ i := by
    have hsub : Finset.Ico s (m + s) ⊆ Finset.range (m + s) := fun i hi => by
      simp only [Finset.mem_Ico, Finset.mem_range] at hi ⊢; omega
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun i hi => ?_
      simp only [Finset.mem_Ico] at hi
      rw [h i (by omega), if_pos hi.1]
    · intro i hi1 hi2
      simp only [Finset.mem_range, Finset.mem_Ico] at hi1 hi2
      rw [h i hi1, if_neg (by omega)]; simp
  rw [h1, Finset.sum_mul]
  refine Finset.sum_nbij' (fun i => i - s) (fun j => j + s) ?_ ?_ ?_ ?_ ?_
  · intro i hi; simp only [Finset.mem_Ico, Finset.mem_range] at hi ⊢; omega
  · intro j hj; simp only [Finset.mem_range, Finset.mem_Ico] at hj ⊢; omega
  · intro i hi; simp only [Finset.mem_Ico] at hi; omega
  · intro j _; omega
  · intro i hi; simp only [Finset.mem_Ico] at hi
    rw [mul_assoc, ← pow_add, show i - s + s = i by omega]

private lemma valid_mul_poly {B1 B2 m1 m2 A B : ℕ}
    (hm1 : 0 < m1) (hm2 : 0 < m2) (hB1 : 0 < B1) (hB2 : 0 < B2)
    (hprod : m1 * B1 * B2 ≤ 2 ^ 80)
    (hA : Valid B1 m1 A) (hB : Valid B2 m2 B) :
    let conv (k : ℕ) := ∑ i ∈ Finset.range m1,
      if i ≤ k ∧ k - i < m2 then lane80 A i * lane80 B (k - i) else 0
    Valid (m1 * B1 * B2) (m1 + m2 - 1) (A * B) ∧
    ∀ k < m1 + m2 - 1, lane80 (A * B) k = conv k := by
  intro conv
  have hB1_80 : B1 ≤ 2 ^ 80 := by
    have : 1 * B1 * 1 ≤ m1 * B1 * B2 := by
      exact Nat.mul_le_mul (Nat.mul_le_mul hm1 (le_refl B1)) hB2
    omega
  have hB2_80 : B2 ≤ 2 ^ 80 := by
    have : 1 * 1 * B2 ≤ m1 * B1 * B2 := by
      exact Nat.mul_le_mul (Nat.mul_le_mul hm1 hB1) (le_refl B2)
    omega
  have hPA := (valid_packed hB1_80 hA).1
  have hPB := (valid_packed hB2_80 hB).1
  have hAB : A * B = ∑ k ∈ Finset.range (m1 + m2 - 1), conv k * 2 ^ (80 * k) := by
    conv_lhs => rw [hPA, hPB, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    have hre : ∑ i ∈ Finset.range m1, ∑ j ∈ Finset.range m2,
        lane80 A i * 2 ^ (80 * i) * (lane80 B j * 2 ^ (80 * j)) =
        ∑ i ∈ Finset.range m1, ∑ k ∈ Finset.range (m1 + m2 - 1),
          (if i ≤ k ∧ k - i < m2 then lane80 A i * lane80 B (k - i) else 0) * 2 ^ (80 * k) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      simp only [Finset.mem_range] at hi
      symm
      simp_rw [ite_mul, zero_mul]
      rw [← Finset.sum_filter]
      have hfilt : (Finset.range (m1 + m2 - 1)).filter (fun k => i ≤ k ∧ k - i < m2) =
          Finset.Ico i (i + m2) := by
        ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
      rw [hfilt]
      refine Finset.sum_nbij' (fun k => k - i) (fun j => i + j) ?_ ?_ ?_ ?_ ?_
      · intro k hk; simp only [Finset.mem_Ico, Finset.mem_range] at hk ⊢; omega
      · intro j hj; simp only [Finset.mem_range, Finset.mem_Ico] at hj ⊢; omega
      · intro k hk; simp only [Finset.mem_Ico] at hk; omega
      · intro j _; omega
      · intro k hk; simp only [Finset.mem_Ico] at hk
        rw [show lane80 A i * 2 ^ (80 * i) * (lane80 B (k - i) * 2 ^ (80 * (k - i))) =
          lane80 A i * lane80 B (k - i) * (2 ^ (80 * i) * 2 ^ (80 * (k - i))) by ring]
        rw [← pow_add, show 80 * i + 80 * (k - i) = 80 * k by
          have : i + (k - i) = k := by omega
          calc 80 * i + 80 * (k - i) = 80 * (i + (k - i)) := (Nat.mul_add _ _ _).symm
            _ = 80 * k := by rw [this]]
    rw [hre, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_mul]
  rw [hAB]
  refine valid_of_sum hprod conv fun k _ => ?_
  have hle : conv k ≤ ∑ _i ∈ Finset.range m1, (B1 * B2 - 1) := by
    refine Finset.sum_le_sum fun i hi => ?_
    simp only [Finset.mem_range] at hi
    split_ifs with h
    · have h1 := hA.2 i hi
      have h2 := hB.2 (k - i) h.2
      have hmul : lane80 A i * lane80 B (k - i) < B1 * B2 :=
        Nat.mul_lt_mul'' h1 h2
      omega
    · omega
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hle
  have hlt : m1 * (B1 * B2 - 1) < m1 * (B1 * B2) := by
    have : 0 < B1 * B2 := Nat.mul_pos hB1 hB2
    exact Nat.mul_lt_mul_of_pos_left (by omega) hm1
  have heq : m1 * (B1 * B2) = m1 * B1 * B2 := by ring
  omega

private lemma decode_mul_poly {q B1 B2 m1 m2 A B : ℕ}
    (hm1 : 0 < m1) (hm2 : 0 < m2) (hB1 : 0 < B1) (hB2 : 0 < B2)
    (hprod : m1 * B1 * B2 ≤ 2 ^ 80)
    (hA : Valid B1 m1 A) (hB : Valid B2 m2 B) :
    decode q (m1 + m2 - 1) (A * B) = decode q m1 A * decode q m2 B := by
  have h := (valid_mul_poly hm1 hm2 hB1 hB2 hprod hA hB).2
  unfold decode
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  have hrhs : ∑ i ∈ Finset.range m1, ∑ j ∈ Finset.range m2,
      C ((lane80 A i : ℕ) : ZMod q) * X ^ i * (C ((lane80 B j : ℕ) : ZMod q) * X ^ j) =
      ∑ k ∈ Finset.range (m1 + m2 - 1),
        C (((∑ i ∈ Finset.range m1, if i ≤ k ∧ k - i < m2 then lane80 A i * lane80 B (k - i) else 0 : ℕ) : ZMod q)) * X ^ k := by
    trans ∑ i ∈ Finset.range m1, ∑ k ∈ Finset.range (m1 + m2 - 1),
      C (((if i ≤ k ∧ k - i < m2 then lane80 A i * lane80 B (k - i) else 0 : ℕ) : ZMod q)) * X ^ k
    · refine Finset.sum_congr rfl fun i hi => ?_
      simp only [Finset.mem_range] at hi
      symm
      have hite : ∀ k, C (((if i ≤ k ∧ k - i < m2 then lane80 A i * lane80 B (k - i) else 0 : ℕ) : ZMod q)) * X ^ k =
          if i ≤ k ∧ k - i < m2 then C (((lane80 A i * lane80 B (k - i) : ℕ) : ZMod q)) * X ^ k else 0 := by
        intro k; split_ifs <;> simp
      simp_rw [hite]
      rw [← Finset.sum_filter]
      have hfilt : (Finset.range (m1 + m2 - 1)).filter (fun k => i ≤ k ∧ k - i < m2) =
          Finset.Ico i (i + m2) := by
        ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
      rw [hfilt]
      refine Finset.sum_nbij' (fun k => k - i) (fun j => i + j) ?_ ?_ ?_ ?_ ?_
      · intro k hk; simp only [Finset.mem_Ico, Finset.mem_range] at hk ⊢; omega
      · intro j hj; simp only [Finset.mem_range, Finset.mem_Ico] at hj ⊢; omega
      · intro k hk; simp only [Finset.mem_Ico] at hk; omega
      · intro j _; omega
      · intro k hk; simp only [Finset.mem_Ico] at hk
        rw [Nat.cast_mul, map_mul]
        have hpow : X ^ i * X ^ (k - i) = (X : (ZMod q)[X]) ^ k := by
          rw [← pow_add, show i + (k - i) = k by omega]
        calc C ((lane80 A i : ℕ) : ZMod q) * C ((lane80 B (k - i) : ℕ) : ZMod q) * X ^ k
            = C ((lane80 A i : ℕ) : ZMod q) * C ((lane80 B (k - i) : ℕ) : ZMod q) * (X ^ i * X ^ (k - i)) := by rw [hpow]
          _ = C ((lane80 A i : ℕ) : ZMod q) * X ^ i * (C ((lane80 B (k - i) : ℕ) : ZMod q) * X ^ (k - i)) := by ring
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Nat.cast_sum, map_sum, Finset.sum_mul]
  rw [hrhs]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [h k (Finset.mem_range.mp hk)]

private lemma valid_shiftRight {B m s V : ℕ} (hB : B ≤ 2 ^ 80) (hV : Valid B (m + s) V) :
    Valid B m (V >>> (80 * s)) ∧ ∀ i < m, lane80 (V >>> (80 * s)) i = lane80 V (i + s) := by
  have h1 : V >>> (80 * s) < 2 ^ (80 * m) := by
    rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (by positivity : 0 < 2 ^ (80 * s)),
      ← pow_add, show 80 * m + 80 * s = 80 * (m + s) by ring]
    exact hV.1
  have hlane : ∀ i < m, lane80 (V >>> (80 * s)) i = lane80 V (i + s) := fun i _ => by
    rw [lane80_eq_div, lane80_eq_div, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul,
      ← pow_add, show 80 * s + 80 * i = 80 * (i + s) by ring]
  exact ⟨⟨h1, fun i hi => by rw [hlane i hi]; exact hV.2 (i + s) (by omega)⟩, hlane⟩

private lemma valid_land_low {m V : ℕ} (hV : V < 2 ^ (80 * m)) :
    Valid (2 ^ 39) m (Nat.land V (((2 ^ (80 * m) - 1) / (2 ^ 80 - 1)) * (2 ^ 39 - 1))) := by
  have hPV := (valid_packed (le_refl (2 ^ 80)) ⟨hV, fun i _ => lane80_lt V i⟩).1
  set mask := ((2 ^ (80 * m) - 1) / (2 ^ 80 - 1)) * (2 ^ 39 - 1)
  have hmask : mask = ∑ i ∈ Finset.range m, (2 ^ 39 - 1) * 2 ^ (80 * i) :=
    ones_mul_eq_sum m (2 ^ 39 - 1)
  have heq : Nat.land V mask = ∑ i ∈ Finset.range m, (lane80 V i % 2 ^ 39) * 2 ^ (80 * i) := by
    apply Nat.eq_of_testBit_eq
    intro k
    change (V &&& mask).testBit k = (∑ i ∈ Finset.range m, (lane80 V i % 2 ^ 39) * 2 ^ (80 * i)).testBit k
    have h1 := testBit_packed m (lane80 V) (fun i _ => lane80_lt V i) k
    have h2 := testBit_packed m (fun _ => 2 ^ 39 - 1) (fun _ _ => Nat.lt_of_lt_of_le (by decide : 2 ^ 39 - 1 < 2 ^ 39) (Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 39 ≤ 80))) k
    have h3 := testBit_packed m (fun i => lane80 V i % 2 ^ 39)
      (fun i _ => lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 39 ≤ 80))) k
    have hVbit : V.testBit k = if k / 80 < m then (lane80 V (k / 80)).testBit (k % 80) else false := by
      rw [← h1]; exact congrArg (·.testBit k) hPV
    have hMbit : mask.testBit k = if k / 80 < m then (2 ^ 39 - 1).testBit (k % 80) else false := by
      rw [← h2]; exact congrArg (·.testBit k) hmask
    have hlhs : (V &&& mask).testBit k =
        (if k / 80 < m then (lane80 V (k / 80) % 2 ^ 39).testBit (k % 80) else false) := by
      rw [Nat.testBit_and, hVbit, hMbit]
      split_ifs with hkm
      · rw [Nat.testBit_two_pow_sub_one, Nat.testBit_mod_two_pow]
        by_cases hb : k % 80 < 39 <;> simp [hb]
      · simp
    exact hlhs.trans h3.symm
  rw [heq]
  exact (valid_of_sum (by decide) (fun i => lane80 V i % 2 ^ 39)
    (fun i _ => Nat.mod_lt _ (by decide))).1

/-! ### Part 3: SWAR-GMP Modulo Reduction Soundness -/

private def swarStep2 (q signMask bias R1 : ℕ) : ℕ :=
  R1 - ((Nat.land (R1 + bias) signMask) >>> 79) * q

private def swarMod (q mu mask40 signMask bias V : ℕ) : ℕ :=
  swarStep2 q signMask bias (V - (Nat.land ((V * mu) >>> 40) mask40) * q)

private lemma barrett_lane_bounds {q v : ℕ} (hq2 : 2 ≤ q) (hv : v < 2 ^ 39) :
    let mu := 2 ^ 40 / q
    let q0 := (v * mu) / 2 ^ 40
    q0 * q ≤ v ∧ v - q0 * q < 2 * q := by
  intro mu q0
  have hq0 : 0 < q := by omega
  have hmu_le : mu * q ≤ 2 ^ 40 := Nat.div_mul_le_self (2 ^ 40) q
  have hmu_ge : 2 ^ 40 < mu * q + q := by
    have hdm : q * mu + 2 ^ 40 % q = 2 ^ 40 := Nat.div_add_mod (2 ^ 40) q
    have hm : 2 ^ 40 % q < q := Nat.mod_lt (2 ^ 40) hq0
    have hcomm : q * mu = mu * q := mul_comm q mu
    omega
  have h1 : q0 * q ≤ v := by
    have hq0_le : q0 * 2 ^ 40 ≤ v * mu := Nat.div_mul_le_self (v * mu) (2 ^ 40)
    have hmul : q0 * q * 2 ^ 40 ≤ v * 2 ^ 40 := by
      calc q0 * q * 2 ^ 40 = q0 * 2 ^ 40 * q := by ring
        _ ≤ v * mu * q := Nat.mul_le_mul_right q hq0_le
        _ = v * (mu * q) := by ring
        _ ≤ v * 2 ^ 40 := Nat.mul_le_mul_left v hmu_le
    exact Nat.le_of_mul_le_mul_right hmul (by decide)
  have h2 : v - q0 * q < 2 * q := by
    have hq0_gt : v * mu < q0 * 2 ^ 40 + 2 ^ 40 := by
      have hdm : 2 ^ 40 * q0 + (v * mu) % 2 ^ 40 = v * mu := Nat.div_add_mod (v * mu) (2 ^ 40)
      have hm : (v * mu) % 2 ^ 40 < 2 ^ 40 := Nat.mod_lt (v * mu) (by decide)
      have hcomm : 2 ^ 40 * q0 = q0 * 2 ^ 40 := mul_comm _ _
      omega
    have hmul : v * 2 ^ 40 < (q0 * q + 2 * q) * 2 ^ 40 := by
      have h1' : v * 2 ^ 40 ≤ v * (mu * q + q) := Nat.mul_le_mul_left v (by omega)
      have h2' : v * mu * q < (q0 * 2 ^ 40 + 2 ^ 40) * q := Nat.mul_lt_mul_of_pos_right hq0_gt hq0
      have h3' : v * q < 2 ^ 40 * q := Nat.mul_lt_mul_of_pos_right (lt_trans hv (by decide)) hq0
      have h4' : v * (mu * q + q) = v * mu * q + v * q := by ring
      have h5' : (q0 * 2 ^ 40 + 2 ^ 40) * q + 2 ^ 40 * q = (q0 * q + 2 * q) * 2 ^ 40 := by ring
      omega
    have hlt : v < q0 * q + 2 * q := Nat.lt_of_mul_lt_mul_right hmul
    omega
  exact ⟨h1, h2⟩

private lemma swarMod_sound {q m B V : ℕ}
    (hq2 : 2 ≤ q) (hq15 : q < 2 ^ 15) (hB : B ≤ 2 ^ 39) (hV : Valid B m V) :
    let ones := (2 ^ (80 * m) - 1) / (2 ^ 80 - 1)
    let mu := 2 ^ 40 / q
    let R := swarMod q mu (ones * (2 ^ 40 - 1)) (ones * 2 ^ 79) (ones * (2 ^ 79 - q)) V
    Valid q m R ∧ ∀ i < m, (lane80 R i : ZMod q) = (lane80 V i : ZMod q) := by
  intro ones mu R
  have hPV := (valid_packed (by omega) hV).1
  have hmu_le : mu ≤ 2 ^ 39 := by
    have : 2 ^ 40 / q ≤ 2 ^ 40 / 2 := Nat.div_le_div_left hq2 (by decide)
    exact le_trans this (by decide)
  have hv_lt : ∀ i < m, lane80 V i < 2 ^ 39 := fun i hi => lt_of_lt_of_le (hV.2 i hi) hB
  -- Step 1: V * mu is lane-wise (lane80 V i * mu)
  have hVmu_lane : ∀ i < m, lane80 V i * mu < 2 ^ 80 := fun i hi => by
    have h1 := hv_lt i hi
    calc lane80 V i * mu < 2 ^ 39 * 2 ^ 40 := by
          have : mu < 2 ^ 40 := lt_of_le_of_lt hmu_le (by decide)
          exact Nat.mul_lt_mul'' h1 this
      _ = 2 ^ 79 := by rw [← pow_add]
      _ < 2 ^ 80 := by decide
  have hVmu : V * mu = ∑ i ∈ Finset.range m, (lane80 V i * mu) * 2 ^ (80 * i) := by
    conv_lhs => rw [hPV, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => by ring
  -- Step 2: Q = Nat.land ((V * mu) >>> 40) (ones * (2^40 - 1))
  set q0 : ℕ → ℕ := fun i => (lane80 V i * mu) / 2 ^ 40
  have hq0_lt40 : ∀ i < m, q0 i < 2 ^ 40 := fun i hi => by
    rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 2 ^ 40)]
    have : 2 ^ 40 * 2 ^ 40 = 2 ^ 80 := by decide
    rw [this]; exact hVmu_lane i hi
  set Q := Nat.land ((V * mu) >>> 40) (ones * (2 ^ 40 - 1))
  have hQ_eq : Q = ∑ i ∈ Finset.range m, q0 i * 2 ^ (80 * i) := by
    apply Nat.eq_of_testBit_eq
    intro k
    change (((V * mu) >>> 40) &&& (ones * (2 ^ 40 - 1))).testBit k = _
    rw [Nat.testBit_and, Nat.testBit_shiftRight, hVmu, ones_mul_eq_sum]
    rw [testBit_packed m (fun i => lane80 V i * mu) hVmu_lane (40 + k)]
    rw [testBit_packed m (fun _ => 2 ^ 40 - 1) (fun _ _ => by decide) k]
    rw [testBit_packed m q0 (fun i hi => lt_trans (hq0_lt40 i hi) (by decide)) k]
    by_cases hkm : k / 80 < m
    · rw [if_pos hkm, if_pos hkm, Nat.testBit_two_pow_sub_one]
      by_cases hb : k % 80 < 40
      · have hdiv40 : (40 + k) / 80 = k / 80 := by omega
        have hmod40 : (40 + k) % 80 = k % 80 + 40 := by omega
        rw [hdiv40, if_pos hkm, hmod40]
        simp only [hb, decide_true, Bool.and_true]
        dsimp only [q0]
        rw [Nat.testBit_div_two_pow]
      · simp only [hb, decide_false, Bool.and_false]
        symm
        apply Nat.testBit_lt_two_pow
        exact lt_of_lt_of_le (hq0_lt40 (k / 80) hkm) (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
    · simp [hkm]
  -- Step 3: R1 = V - Q * q = sum (v_i - q0_i * q) * 2^(80 * i)
  set r1 : ℕ → ℕ := fun i => lane80 V i - q0 i * q
  have hr1_b : ∀ i < m, q0 i * q ≤ lane80 V i ∧ r1 i < 2 * q :=
    fun i hi => barrett_lane_bounds hq2 (hv_lt i hi)
  set R1 := V - Q * q
  have hR1_eq : R1 = ∑ i ∈ Finset.range m, r1 i * 2 ^ (80 * i) := by
    apply Nat.sub_eq_of_eq_add
    rw [hQ_eq, Finset.sum_mul, ← Finset.sum_add_distrib, hPV]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hle := (hr1_b i (Finset.mem_range.mp hi)).1
    have hsub : r1 i + q0 i * q = lane80 V i := Nat.sub_add_cancel hle
    calc lane80 V i * 2 ^ (80 * i) = (r1 i + q0 i * q) * 2 ^ (80 * i) := by rw [hsub]
      _ = r1 i * 2 ^ (80 * i) + q0 i * 2 ^ (80 * i) * q := by ring
  -- Step 4: R1 + bias = sum (r1 i + (2^79 - q)) * 2^(80 * i)
  set bi : ℕ → ℕ := fun i => r1 i + (2 ^ 79 - q)
  have h79 : (2 : ℕ) ^ 79 + 2 ^ 79 = 2 ^ 80 := by decide
  have h15_79 : (2 : ℕ) ^ 15 < 2 ^ 79 := by decide
  have hbi_lt : ∀ i < m, bi i < 2 ^ 80 := fun i hi => by
    have := (hr1_b i hi).2; dsimp only [bi]; omega
  have hR1bi : R1 + ones * (2 ^ 79 - q) = ∑ i ∈ Finset.range m, bi i * 2 ^ (80 * i) := by
    rw [hR1_eq, ones_mul_eq_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by dsimp only [bi]; ring
  -- Step 5: C = (Nat.land (R1 + bias) (ones * 2^79)) >>> 79
  set c0 : ℕ → ℕ := fun i => if q ≤ r1 i then 1 else 0
  set C := (Nat.land (R1 + ones * (2 ^ 79 - q)) (ones * 2 ^ 79)) >>> 79
  have hC_eq : C = ∑ i ∈ Finset.range m, c0 i * 2 ^ (80 * i) := by
    apply Nat.eq_of_testBit_eq
    intro k
    change (((R1 + ones * (2 ^ 79 - q)) &&& (ones * 2 ^ 79)) >>> 79).testBit k = _
    rw [Nat.testBit_shiftRight, Nat.testBit_and, hR1bi, ones_mul_eq_sum]
    rw [testBit_packed m bi hbi_lt (79 + k)]
    rw [testBit_packed m (fun _ => 2 ^ 79) (fun _ _ => by decide) (79 + k)]
    rw [testBit_packed m c0 (fun i _ => by dsimp only [c0]; split_ifs <;> decide) k]
    by_cases hmod0 : k % 80 = 0
    · have hdiv79 : (79 + k) / 80 = k / 80 := by omega
      have hmod79 : (79 + k) % 80 = 79 := by omega
      rw [hdiv79, hmod79]
      by_cases hkm : k / 80 < m
      · rw [if_pos hkm, if_pos hkm, if_pos hkm, Nat.testBit_two_pow_self, Bool.and_true, hmod0]
        dsimp only [bi, c0]
        have hr1_lt := (hr1_b (k / 80) hkm).2
        have hq79 : q ≤ 2 ^ 79 := le_of_lt (lt_trans hq15 h15_79)
        by_cases hqr : q ≤ r1 (k / 80)
        · rw [if_pos hqr]
          have hge79 : 2 ^ 79 ≤ r1 (k / 80) + (2 ^ 79 - q) := by omega
          have hlt80 : r1 (k / 80) + (2 ^ 79 - q) < 2 ^ 80 := by omega
          have hbit : (r1 (k / 80) + (2 ^ 79 - q)).testBit 79 = true := by
            rw [Nat.testBit_eq_decide_div_mod_eq]
            have hdiv1 : (r1 (k / 80) + (2 ^ 79 - q)) / 2 ^ 79 = 1 := by
              apply Nat.div_eq_of_lt_le
              · simpa [one_mul] using hge79
              · rw [show (1 + 1) * 2 ^ 79 = 2 ^ 79 + 2 ^ 79 by ring, h79]
                exact hlt80
            rw [hdiv1]; decide
          rw [hbit]; rfl
        · rw [if_neg hqr]
          have hlt79 : r1 (k / 80) + (2 ^ 79 - q) < 2 ^ 79 := by omega
          rw [Nat.testBit_lt_two_pow hlt79]
          simp
      · simp [hkm]
    · have hmod79 : (79 + k) % 80 ≠ 79 := by omega
      have hleft : (if (79 + k) / 80 < m then (2 ^ 79).testBit ((79 + k) % 80) else false) = false := by
        split_ifs
        · exact Nat.testBit_two_pow_of_ne hmod79.symm
        · rfl
      rw [hleft, Bool.and_false]
      symm
      split_ifs
      · dsimp only [c0]
        split_ifs
        · exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : 1 < 2 ^ 1)
            (Nat.pow_le_pow_right (by decide) (by omega)))
        · simp
      · rfl
  -- Step 6: R = R1 - C * q = sum (r1 i - c0 i * q) * 2^(80 * i)
  set r2 : ℕ → ℕ := fun i => r1 i - c0 i * q
  have hR_eq : R = ∑ i ∈ Finset.range m, r2 i * 2 ^ (80 * i) := by
    change R1 - C * q = _
    apply Nat.sub_eq_of_eq_add
    rw [hC_eq, Finset.sum_mul, ← Finset.sum_add_distrib, hR1_eq]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hle : c0 i * q ≤ r1 i := by dsimp only [c0]; split_ifs <;> omega
    have hsub : r2 i + c0 i * q = r1 i := Nat.sub_add_cancel hle
    calc r1 i * 2 ^ (80 * i) = (r2 i + c0 i * q) * 2 ^ (80 * i) := by rw [hsub]
      _ = r2 i * 2 ^ (80 * i) + c0 i * 2 ^ (80 * i) * q := by ring
  have hr2_lt : ∀ i < m, r2 i < q := fun i hi => by
    have := (hr1_b i hi).2
    dsimp only [r2, c0]
    split_ifs <;> omega
  have hval := valid_of_sum (le_of_lt (lt_trans hq15 (Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide : 15 < 80)))) r2 hr2_lt
  rw [← hR_eq] at hval
  refine ⟨hval.1, fun i hi => ?_⟩
  rw [hval.2 i hi]
  have hle1 := (hr1_b i hi).1
  have hle2 : c0 i * q ≤ r1 i := by dsimp only [c0]; split_ifs <;> omega
  have heq_nat : r2 i + (q0 i + c0 i) * q = lane80 V i := by
    have h1 : r2 i + c0 i * q = r1 i := Nat.sub_add_cancel hle2
    have h2 : r1 i + q0 i * q = lane80 V i := Nat.sub_add_cancel hle1
    linarith
  have hcast := congrArg (fun x : ℕ => (x : ZMod q)) heq_nat
  push_cast at hcast
  simp only [ZMod.natCast_self, mul_zero, add_zero] at hcast
  exact hcast

private lemma decode_swarMod {q m B V : ℕ}
    (hq2 : 2 ≤ q) (hq15 : q < 2 ^ 15) (hB : B ≤ 2 ^ 39) (hV : Valid B m V) :
    let ones := (2 ^ (80 * m) - 1) / (2 ^ 80 - 1)
    let mu := 2 ^ 40 / q
    decode q m (swarMod q mu (ones * (2 ^ 40 - 1)) (ones * 2 ^ 79) (ones * (2 ^ 79 - q)) V) =
      decode q m V := by
  have h := (swarMod_sound hq2 hq15 hB hV).2
  unfold decode
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [h i (Finset.mem_range.mp hi)]

/-! ### Part 4: Frobenius Composition & Polynomial Algebra Lemmas -/

private lemma comp_mod_congr {R : Type*} [CommRing R] {f g h1 h2 : R[X]}
    (h : f ∣ h1 - h2) : f ∣ g.comp h1 - g.comp h2 := by
  induction g using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.add_comp, Polynomial.add_comp,
      show p.comp h1 + q.comp h1 - (p.comp h2 + q.comp h2) =
        (p.comp h1 - p.comp h2) + (q.comp h1 - q.comp h2) by ring]
    exact dvd_add hp hq
  | monomial n a =>
    rw [Polynomial.monomial_comp, Polynomial.monomial_comp, ← mul_sub]
    exact dvd_mul_of_dvd_right (h.trans (sub_dvd_pow_sub_pow h1 h2 n)) _

private lemma comp_X_pow_prime {q : ℕ} [Fact q.Prime] (f : (ZMod q)[X]) :
    f.comp (X ^ q) = f ^ q := by
  induction f using Polynomial.induction_on' with
  | add g h hg hh =>
    rw [Polynomial.add_comp, hg, hh, add_pow_char]
  | monomial n a =>
    rw [Polynomial.monomial_comp, ← Polynomial.C_mul_X_pow_eq_monomial, mul_pow, ← map_pow,
      ZMod.pow_card, ← pow_mul, ← pow_mul, mul_comm q n]

private lemma comp_X_pow_prime_pow {q : ℕ} [Fact q.Prime] (f : (ZMod q)[X]) :
    ∀ k : ℕ, f.comp (X ^ (q ^ k)) = f ^ (q ^ k)
  | 0 => by simp
  | k + 1 => by
    rw [pow_succ, show (X : (ZMod q)[X]) ^ (q ^ k * q) = ((X : (ZMod q)[X]) ^ (q ^ k)).comp (X ^ q) by
      rw [Polynomial.X_pow_comp, ← pow_mul, mul_comm]]
    rw [← Polynomial.comp_assoc, comp_X_pow_prime_pow f k, Polynomial.pow_comp, comp_X_pow_prime, ← pow_mul, mul_comm]

private lemma frob_comp_mod {q : ℕ} [Fact q.Prime] {f g h : (ZMod q)[X]} {a b : ℕ}
    (hg : f ∣ g - X ^ (q ^ a)) (hh : f ∣ h - X ^ (q ^ b)) :
    f ∣ g.comp h - X ^ (q ^ (a + b)) := by
  have h1 : f ∣ g.comp h - g.comp (X ^ (q ^ b)) := comp_mod_congr hh
  have h2 : g.comp (X ^ (q ^ b)) - X ^ (q ^ (a + b)) = (g - X ^ (q ^ a)).comp (X ^ (q ^ b)) := by
    rw [Polynomial.sub_comp, Polynomial.X_pow_comp, ← pow_mul, ← pow_add, add_comm]
  have h3 : f ∣ (g - X ^ (q ^ a)).comp (X ^ (q ^ b)) := by
    rcases hg with ⟨u, hu⟩
    rw [hu, Polynomial.mul_comp, comp_X_pow_prime_pow f b]
    have hpos : 1 ≤ q ^ b := Nat.one_le_pow b q (Fact.out : q.Prime).pos
    exact dvd_mul_of_dvd_left (dvd_pow_self f (by omega)) _
  have hcomb : g.comp h - X ^ (q ^ (a + b)) =
      (g.comp h - g.comp (X ^ (q ^ b))) + (g.comp (X ^ (q ^ b)) - X ^ (q ^ (a + b))) := by ring
  rw [hcomb]
  exact dvd_add h1 (h2 ▸ h3)

private lemma dvd_sub_trans {R : Type*} [CommRing R] {f a b c : R}
    (h1 : f ∣ a - b) (h2 : f ∣ b - c) : f ∣ a - c := by
  have : a - c = (a - b) + (b - c) := by ring
  rw [this]; exact dvd_add h1 h2

private lemma dvd_mul_sub_mul {R : Type*} [CommRing R] {f a1 a2 b1 b2 : R}
    (ha : f ∣ a1 - a2) (hb : f ∣ b1 - b2) : f ∣ a1 * b1 - a2 * b2 := by
  have : a1 * b1 - a2 * b2 = (a1 - a2) * b1 + a2 * (b1 - b2) := by ring
  rw [this]; exact dvd_add (dvd_mul_of_dvd_left ha _) (dvd_mul_of_dvd_right hb _)

/-! ### Part 5: Packing `f` and `negF` from `P400`, SWAR Context, & Checker -/

private def packPolyGo (q mask403 : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, _, accF, accNeg => (accF, accNeg)
  | j + 1, pCur, accF, accNeg =>
    let c := (Nat.land pCur mask403) % q
    let nc := (q - c) % q
    packPolyGo q mask403 j (pCur >>> 403) ((accF <<< 80) + c) ((accNeg <<< 80) + nc)

private def packPoly (n q : ℕ) : ℕ × ℕ :=
  packPolyGo q (pow2 403 - 1) (n + 1) P400_LIT 0 0

private lemma packPolyGo_sound (q : ℕ) (hq2 : 2 ≤ q) (hq15 : q < 2 ^ 15) :
    ∀ j k accF accNeg : ℕ,
      j + k ≤ 401 →
      Valid q k accF → Valid q k accNeg →
      (∀ i < k, lane80 accF i = OMA.S_oeis_a224418.p (k - 1 - i) % q) →
      (∀ i < k, lane80 accNeg i = (q - OMA.S_oeis_a224418.p (k - 1 - i) % q) % q) →
      let res := packPolyGo q (2 ^ 403 - 1) j (P400 >>> (403 * k)) accF accNeg
      Valid q (k + j) res.1 ∧ Valid q (k + j) res.2 ∧
      (∀ i < k + j, lane80 res.1 i = OMA.S_oeis_a224418.p (k + j - 1 - i) % q) ∧
      (∀ i < k + j, lane80 res.2 i = (q - OMA.S_oeis_a224418.p (k + j - 1 - i) % q) % q)
  | 0, k, accF, accNeg, _, hVF, hVN, hF, hN => by
    simpa [packPolyGo] using ⟨hVF, hVN, hF, hN⟩
  | j + 1, k, accF, accNeg, hjk, hVF, hVN, hF, hN => by
    unfold packPolyGo
    dsimp only
    have hq0 : 0 < q := by omega
    have hlaneP : Nat.land (P400 >>> (403 * k)) (2 ^ 403 - 1) = OMA.S_oeis_a224418.p k := by
      rw [land_two_pow_sub_one, Nat.shiftRight_eq_div_pow]
      exact packed_lane_div 403 401 OMA.S_oeis_a224418.p P400 P400_packed k (by omega)
    set c := OMA.S_oeis_a224418.p k % q
    set nc := (q - c) % q
    have hc_lt : c < q := Nat.mod_lt _ hq0
    have hnc_lt : nc < q := Nat.mod_lt _ hq0
    have hshF := valid_shiftLeft (s := 1) (le_of_lt (lt_trans hq15 (Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide : 15 < 80)))) hq0 hVF
    have hshN := valid_shiftLeft (s := 1) (le_of_lt (lt_trans hq15 (Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide : 15 < 80)))) hq0 hVN
    have hF' : Valid q (k + 1) ((accF <<< 80) + c) ∧
        ∀ i < k + 1, lane80 ((accF <<< 80) + c) i = OMA.S_oeis_a224418.p (k - i) % q := by
      have hPF := (valid_packed (le_of_lt (lt_trans hq15 (Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide : 15 < 80)))) hshF.1).1
      have hsum : (accF <<< 80) + c =
          ∑ i ∈ Finset.range (k + 1), (if i = 0 then c else lane80 accF (i - 1)) * 2 ^ (80 * i) := by
        have h1 : accF <<< 80 = ∑ i ∈ Finset.range k, lane80 accF i * 2 ^ (80 * (i + 1)) := by
          have hz : lane80 (accF <<< (80 * 1)) 0 = 0 := by rw [hshF.2 0 (by omega)]; simp
          calc accF <<< 80 = accF <<< (80 * 1) := by rw [show (80 : ℕ) = 80 * 1 by decide]
            _ = ∑ i ∈ Finset.range (k + 1), lane80 (accF <<< (80 * 1)) i * 2 ^ (80 * i) := hPF
            _ = (∑ i ∈ Finset.range k, lane80 (accF <<< (80 * 1)) (i + 1) * 2 ^ (80 * (i + 1))) +
                lane80 (accF <<< (80 * 1)) 0 * 2 ^ (80 * 0) :=
                Finset.sum_range_succ' (fun i => lane80 (accF <<< (80 * 1)) i * 2 ^ (80 * i)) k
            _ = ∑ i ∈ Finset.range k, lane80 accF i * 2 ^ (80 * (i + 1)) := by
                rw [hz, zero_mul, add_zero]
                refine Finset.sum_congr rfl fun i hi => ?_
                rw [hshF.2 (i + 1) (by simp only [Finset.mem_range] at hi; omega)]
                simp only [Nat.le_add_left, if_true, Nat.add_sub_cancel]
        calc (accF <<< 80) + c =
              (∑ i ∈ Finset.range k, (if i + 1 = 0 then c else lane80 accF (i + 1 - 1)) * 2 ^ (80 * (i + 1))) +
              (if 0 = 0 then c else lane80 accF (0 - 1)) * 2 ^ (80 * 0) := by
                rw [h1]; simp only [Nat.succ_ne_zero, if_false, Nat.add_sub_cancel, if_true, mul_zero, pow_zero, mul_one]
          _ = ∑ i ∈ Finset.range (k + 1), (if i = 0 then c else lane80 accF (i - 1)) * 2 ^ (80 * i) :=
              (Finset.sum_range_succ' (fun i => (if i = 0 then c else lane80 accF (i - 1)) * 2 ^ (80 * i)) k).symm
      rw [hsum]
      have hv := valid_of_sum (m := k + 1) (le_of_lt (lt_trans hq15 (Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide : 15 < 80))))
        (fun i => if i = 0 then c else lane80 accF (i - 1))
        (fun i hi => by split_ifs with h0; exact hc_lt; exact hVF.2 (i - 1) (by omega))
      refine ⟨hv.1, fun i hi => ?_⟩
      rw [hv.2 i hi]
      split_ifs with h0
      · subst h0; simp only [Nat.sub_zero, c]
      · rw [hF (i - 1) (by omega), show k - 1 - (i - 1) = k - i by omega]
    have hN' : Valid q (k + 1) ((accNeg <<< 80) + nc) ∧
        ∀ i < k + 1, lane80 ((accNeg <<< 80) + nc) i = (q - OMA.S_oeis_a224418.p (k - i) % q) % q := by
      have hPN := (valid_packed (le_of_lt (lt_trans hq15 (Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide : 15 < 80)))) hshN.1).1
      have hsum : (accNeg <<< 80) + nc =
          ∑ i ∈ Finset.range (k + 1), (if i = 0 then nc else lane80 accNeg (i - 1)) * 2 ^ (80 * i) := by
        have h1 : accNeg <<< 80 = ∑ i ∈ Finset.range k, lane80 accNeg i * 2 ^ (80 * (i + 1)) := by
          have hz : lane80 (accNeg <<< (80 * 1)) 0 = 0 := by rw [hshN.2 0 (by omega)]; simp
          calc accNeg <<< 80 = accNeg <<< (80 * 1) := by rw [show (80 : ℕ) = 80 * 1 by decide]
            _ = ∑ i ∈ Finset.range (k + 1), lane80 (accNeg <<< (80 * 1)) i * 2 ^ (80 * i) := hPN
            _ = (∑ i ∈ Finset.range k, lane80 (accNeg <<< (80 * 1)) (i + 1) * 2 ^ (80 * (i + 1))) +
                lane80 (accNeg <<< (80 * 1)) 0 * 2 ^ (80 * 0) :=
                Finset.sum_range_succ' (fun i => lane80 (accNeg <<< (80 * 1)) i * 2 ^ (80 * i)) k
            _ = ∑ i ∈ Finset.range k, lane80 accNeg i * 2 ^ (80 * (i + 1)) := by
                rw [hz, zero_mul, add_zero]
                refine Finset.sum_congr rfl fun i hi => ?_
                rw [hshN.2 (i + 1) (by simp only [Finset.mem_range] at hi; omega)]
                simp only [Nat.le_add_left, if_true, Nat.add_sub_cancel]
        calc (accNeg <<< 80) + nc =
              (∑ i ∈ Finset.range k, (if i + 1 = 0 then nc else lane80 accNeg (i + 1 - 1)) * 2 ^ (80 * (i + 1))) +
              (if 0 = 0 then nc else lane80 accNeg (0 - 1)) * 2 ^ (80 * 0) := by
                rw [h1]; simp only [Nat.succ_ne_zero, if_false, Nat.add_sub_cancel, if_true, mul_zero, pow_zero, mul_one]
          _ = ∑ i ∈ Finset.range (k + 1), (if i = 0 then nc else lane80 accNeg (i - 1)) * 2 ^ (80 * i) :=
              (Finset.sum_range_succ' (fun i => (if i = 0 then nc else lane80 accNeg (i - 1)) * 2 ^ (80 * i)) k).symm
      rw [hsum]
      have hv := valid_of_sum (m := k + 1) (le_of_lt (lt_trans hq15 (Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide : 15 < 80))))
        (fun i => if i = 0 then nc else lane80 accNeg (i - 1))
        (fun i hi => by split_ifs with h0; exact hnc_lt; exact hVN.2 (i - 1) (by omega))
      refine ⟨hv.1, fun i hi => ?_⟩
      rw [hv.2 i hi]
      split_ifs with h0
      · subst h0; simp only [Nat.sub_zero, nc, c]
      · rw [hN (i - 1) (by omega), show k - 1 - (i - 1) = k - i by omega]
    have hshr : (P400 >>> (403 * k)) >>> 403 = P400 >>> (403 * (k + 1)) := by
      rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
        Nat.div_div_eq_div_mul, ← pow_add, show 403 * k + 403 = 403 * (k + 1) by ring]
    rw [hlaneP, hshr]
    have hrec := packPolyGo_sound q hq2 hq15 j (k + 1) ((accF <<< 80) + c) ((accNeg <<< 80) + nc)
      (by omega) hF'.1 hN'.1 (by simpa using hF'.2) (by simpa using hN'.2)
    simpa only [show k + 1 + j = k + (j + 1) by omega] using hrec

private lemma packPoly_sound {n q : ℕ} (hn : n ≤ 400) (hq2 : 2 ≤ q) (hq15 : q < 2 ^ 15) :
    let res := packPoly n q
    let f : (ZMod q)[X] := ∑ k ∈ Finset.range (n + 1), C (OMA.S_oeis_a224418.p k : ZMod q) * X ^ (n - k)
    Valid q (n + 1) res.1 ∧ Valid q (n + 1) res.2 ∧
    decode q (n + 1) res.1 = f ∧ decode q (n + 1) res.2 = -f ∧
    f.Monic ∧ f.natDegree = n := by
  intro res f
  have h0 : Valid q 0 0 := ⟨by simp, fun _ hi => by omega⟩
  have hrec := packPolyGo_sound q hq2 hq15 (n + 1) 0 0 0 (by omega) h0 h0
    (fun _ hi => by omega) (fun _ hi => by omega)
  have hpow403 : pow2 403 - 1 = 2 ^ 403 - 1 := by rw [pow2_eq 403 (by decide)]
  have hres_eq : res = packPolyGo q (2 ^ 403 - 1) (n + 1) (P400 >>> (403 * 0)) 0 0 := by
    simp [res, packPoly, hpow403, P400_eq_lit.down]
  rw [← hres_eq, zero_add] at hrec
  rcases hrec with ⟨hVF, hVN, hF, hN⟩
  have hdecF : decode q (n + 1) res.1 = f := by
    unfold decode
    dsimp only [f]
    refine Finset.sum_nbij' (fun i => n - i) (fun k => n - k) ?_ ?_ ?_ ?_ ?_
    · intro i hi; simp only [Finset.mem_range] at hi ⊢; omega
    · intro k hk; simp only [Finset.mem_range] at hk ⊢; omega
    · intro i hi; simp only [Finset.mem_range] at hi; omega
    · intro k hk; simp only [Finset.mem_range] at hk; omega
    · intro i hi; simp only [Finset.mem_range] at hi
      rw [hF i hi, show n + 1 - 1 - i = n - i by omega, show n - (n - i) = i by omega]
      simp [ZMod.natCast_mod]
  have hdecN : decode q (n + 1) res.2 = -f := by
    rw [← hdecF]
    unfold decode
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    simp only [Finset.mem_range] at hi
    rw [hF i hi, hN i hi]
    have hsub_cast : (((q - OMA.S_oeis_a224418.p (n + 1 - 1 - i) % q) % q : ℕ) : ZMod q) =
        -((OMA.S_oeis_a224418.p (n + 1 - 1 - i) % q : ℕ) : ZMod q) := by
      have hle : OMA.S_oeis_a224418.p (n + 1 - 1 - i) % q ≤ q := le_of_lt (Nat.mod_lt _ (by omega))
      rw [ZMod.natCast_mod, Nat.cast_sub hle, ZMod.natCast_self, zero_sub]
    rw [hsub_cast, map_neg, neg_mul]
  have hf_split : f = X ^ n + ∑ k ∈ Finset.Ico 1 (n + 1), C (OMA.S_oeis_a224418.p k : ZMod q) * X ^ (n - k) := by
    dsimp only [f]
    rw [Finset.sum_range_succ']
    have h0' : OMA.S_oeis_a224418.p 0 = 1 := by
      rw [← pSet_eq_univ 0 0 (le_refl 0), pSet_zero]; simp
    rw [h0', Nat.cast_one, map_one, Nat.sub_zero, one_mul, add_comm]
    congr 1
    refine Finset.sum_nbij' (fun k => k + 1) (fun k => k - 1) ?_ ?_ ?_ ?_ ?_
    · intro k hk; simp only [Finset.mem_range, Finset.mem_Ico] at hk ⊢; omega
    · intro k hk; simp only [Finset.mem_Ico, Finset.mem_range] at hk ⊢; omega
    · intro k _; omega
    · intro k hk; simp only [Finset.mem_Ico] at hk; omega
    · intro k _; rfl
  have hdeg_tail : (∑ k ∈ Finset.Ico 1 (n + 1), C (OMA.S_oeis_a224418.p k : ZMod q) * X ^ (n - k)).degree < (n : WithBot ℕ) := by
    refine (Polynomial.degree_sum_le _ _).trans_lt ?_
    refine (Finset.sup_lt_iff (WithBot.bot_lt_coe n)).mpr fun k hk => ?_
    simp only [Finset.mem_Ico] at hk
    calc (C (OMA.S_oeis_a224418.p k : ZMod q) * X ^ (n - k)).degree
        ≤ (C (OMA.S_oeis_a224418.p k : ZMod q)).degree + (X ^ (n - k)).degree := Polynomial.degree_mul_le _ _
      _ ≤ (0 : WithBot ℕ) + ((n - k : ℕ) : WithBot ℕ) := add_le_add Polynomial.degree_C_le (Polynomial.degree_X_pow_le (n - k))
      _ < (n : WithBot ℕ) := by
        rw [zero_add]
        have hk1 : 1 ≤ k := hk.1
        have hk2 : k < n + 1 := hk.2
        have hsub : n - k < n := by omega
        exact WithBot.coe_lt_coe.mpr hsub
  haveI : Nontrivial (ZMod q) := ZMod.nontrivial_iff.mpr (by omega)
  have hdeg_tail' : (∑ k ∈ Finset.Ico 1 (n + 1), C (OMA.S_oeis_a224418.p k : ZMod q) * X ^ (n - k)).degree <
      ((X : (ZMod q)[X]) ^ n).degree := by
    rw [Polynomial.degree_X_pow]; exact hdeg_tail
  have hmonic : f.Monic := by
    rw [hf_split]
    exact (Polynomial.monic_X_pow n).add_of_left hdeg_tail'
  have hdeg : f.natDegree = n := by
    rw [hf_split]
    have h1 := Polynomial.natDegree_add_eq_left_of_degree_lt hdeg_tail'
    rw [h1, Polynomial.natDegree_X_pow]
  exact ⟨hVF, hVN, hdecF, hdecN, hmonic, hdeg⟩

private def revPolyGo (mask80 : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, acc => acc
  | j + 1, cur, acc => revPolyGo mask80 j (cur >>> 80) ((acc <<< 80) + Nat.land cur mask80)

private def computeFinv (f n q : ℕ) : ℕ :=
  let mask80 := pow2 80 - 1
  let revF := revPolyGo mask80 (n + 1) f 0
  let pow80 := pow2 80
  let pow40 := pow2 40
  let signBit := pow2 79
  let mu := pow40 / q
  let rec newton : ℕ → ℕ → ℕ → ℕ
    | 0, _, g => g
    | k + 1, len, g =>
      if Nat.ble n len then g
      else
        let len2 := Nat.min n (2 * len)
        let ones := (pow2 (80 * len2) - 1) / (pow80 - 1)
        let m40 := ones * (pow40 - 1)
        let sm := ones * signBit
        let bi := ones * (signBit - q)
        let maskLen2 := pow2 (80 * len2) - 1
        let rf := Nat.land revF maskLen2
        let t := swarMod q mu m40 sm bi (Nat.land (rf * g) maskLen2)
        let negT := swarMod q mu m40 sm bi (ones * q - t + 2)
        let g' := swarMod q mu m40 sm bi (Nat.land (g * negT) maskLen2)
        newton k len2 g'
  revPolyGo mask80 n (newton 10 1 1) 0

private structure MulCtx where
  n : ℕ
  n80 : ℕ
  nm1_80 : ℕ
  q : ℕ
  mu : ℕ
  m40N : ℕ
  smN : ℕ
  biN : ℕ
  m40_2N : ℕ
  sm2N : ℕ
  bi2N : ℕ
  m40_N1 : ℕ
  smN1 : ℕ
  biN1 : ℕ
  negF : ℕ
  finv : ℕ
  boundN : ℕ
  mask80 : ℕ
  mask39N : ℕ

private def swarN (c : MulCtx) (V : ℕ) : ℕ := swarMod c.q c.mu c.m40N c.smN c.biN V
private def swar2N (c : MulCtx) (V : ℕ) : ℕ := swarMod c.q c.mu c.m40_2N c.sm2N c.bi2N V
private def swarN1 (c : MulCtx) (V : ℕ) : ℕ := swarMod c.q c.mu c.m40_N1 c.smN1 c.biN1 V

private structure CtxValid (c : MulCtx) (f : (ZMod c.q)[X]) : Prop where
  hn2 : 2 ≤ c.n
  hn400 : c.n ≤ 400
  hq2 : 2 ≤ c.q
  hq14 : c.q < 2 ^ 14
  hn80 : c.n80 = 80 * c.n
  hnm1 : c.nm1_80 = 80 * (c.n - 1)
  hmu : c.mu = 2 ^ 40 / c.q
  hm40N : c.m40N = ((2 ^ (80 * c.n) - 1) / (2 ^ 80 - 1)) * (2 ^ 40 - 1)
  hsmN : c.smN = ((2 ^ (80 * c.n) - 1) / (2 ^ 80 - 1)) * 2 ^ 79
  hbiN : c.biN = ((2 ^ (80 * c.n) - 1) / (2 ^ 80 - 1)) * (2 ^ 79 - c.q)
  hm40_2N : c.m40_2N = ((2 ^ (80 * (2 * c.n)) - 1) / (2 ^ 80 - 1)) * (2 ^ 40 - 1)
  hsm2N : c.sm2N = ((2 ^ (80 * (2 * c.n)) - 1) / (2 ^ 80 - 1)) * 2 ^ 79
  hbi2N : c.bi2N = ((2 ^ (80 * (2 * c.n)) - 1) / (2 ^ 80 - 1)) * (2 ^ 79 - c.q)
  hm40_N1 : c.m40_N1 = ((2 ^ (80 * (c.n + 1)) - 1) / (2 ^ 80 - 1)) * (2 ^ 40 - 1)
  hsmN1 : c.smN1 = ((2 ^ (80 * (c.n + 1)) - 1) / (2 ^ 80 - 1)) * 2 ^ 79
  hbiN1 : c.biN1 = ((2 ^ (80 * (c.n + 1)) - 1) / (2 ^ 80 - 1)) * (2 ^ 79 - c.q)
  hnegV : Valid c.q (c.n + 1) c.negF
  hnegD : decode c.q (c.n + 1) c.negF = -f
  hfinvV : Valid c.q c.n c.finv
  hboundN : c.boundN = 2 ^ (80 * c.n)
  hmask80 : c.mask80 = 2 ^ 80 - 1
  hmask39N : c.mask39N = ((2 ^ (80 * c.n) - 1) / (2 ^ 80 - 1)) * (2 ^ 39 - 1)

private def mulModStep (c : MulCtx) (P : ℕ) : Option ℕ :=
  let Q := swarN c (Nat.land (((P >>> c.n80) * c.finv) >>> c.nm1_80) c.mask39N)
  let R := swar2N c (P + Q * c.negF)
  if Nat.blt R c.boundN then some R else none

private def mulMod (c : MulCtx) (A B : ℕ) : Option ℕ :=
  mulModStep c (swar2N c (A * B))

private lemma mulMod_sound {c : MulCtx} {f : (ZMod c.q)[X]} (hc : CtxValid c f)
    {A B R : ℕ} (hA : Valid c.q c.n A) (hB : Valid c.q c.n B)
    (hres : mulMod c A B = some R) :
    Valid c.q c.n R ∧ f ∣ decode c.q c.n R - decode c.q c.n A * decode c.q c.n B := by
  have hnq2 : c.n * c.q * c.q ≤ 2 ^ 38 := by
    calc c.n * c.q * c.q ≤ 400 * 2 ^ 14 * 2 ^ 14 :=
          Nat.mul_le_mul (Nat.mul_le_mul hc.hn400 (le_of_lt hc.hq14)) (le_of_lt hc.hq14)
      _ ≤ 2 ^ 38 := by decide
  have hABv := valid_mul_poly (by have := hc.hn2; omega) (by have := hc.hn2; omega)
    (by have := hc.hq2; omega) (by have := hc.hq2; omega)
    (le_trans hnq2 (Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 38 ≤ 80))) hA hB
  have hABv2 : Valid (c.n * c.q * c.q) (2 * c.n) (A * B) :=
    valid_weaken_len (by have := hc.hn2; omega) (by have := hc.hn2; have := hc.hq2; positivity) hABv.1
  have hABd : decode c.q (2 * c.n) (A * B) = decode c.q c.n A * decode c.q c.n B := by
    rw [decode_weaken_len (by have := hc.hn2; omega) hABv.1.1]
    exact decode_mul_poly (q := c.q) (by have := hc.hn2; omega) (by have := hc.hn2; omega)
      (by have := hc.hq2; omega) (by have := hc.hq2; omega) (le_trans hnq2 (Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 38 ≤ 80))) hA hB
  set P := swar2N c (A * B)
  have hPs := swarMod_sound hc.hq2 (lt_trans hc.hq14 (by decide : 2 ^ 14 < 2 ^ 15)) (le_trans hnq2 (by decide : 2 ^ 38 ≤ 2 ^ 39)) hABv2
  have hPv : Valid c.q (2 * c.n) P := by
    simpa [P, swar2N, hc.hmu, hc.hm40_2N, hc.hsm2N, hc.hbi2N] using hPs.1
  have hPd : decode c.q (2 * c.n) P = decode c.q c.n A * decode c.q c.n B := by
    rw [← hABd]
    simpa [P, swar2N, hc.hmu, hc.hm40_2N, hc.hsm2N, hc.hbi2N] using
      decode_swarMod hc.hq2 (lt_trans hc.hq14 (by decide : 2 ^ 14 < 2 ^ 15)) (le_trans hnq2 (by decide : 2 ^ 38 ≤ 2 ^ 39)) hABv2
  -- Q is bounded by mask39N, so swarN gives Valid q n Q unconditionally!
  set Qraw := ((P >>> c.n80) * c.finv) >>> c.nm1_80
  have hPhi : Valid c.q c.n (P >>> c.n80) := by
    rw [hc.hn80]
    have hP' : Valid c.q (c.n + c.n) P := by rwa [show c.n + c.n = 2 * c.n by omega]
    exact (valid_shiftRight (by have := hc.hq14; omega) hP').1
  have hPF := (valid_mul_poly (by have := hc.hn2; omega) (by have := hc.hn2; omega)
    (by have := hc.hq2; omega) (by have := hc.hq2; omega)
    (le_trans hnq2 (Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 38 ≤ 80))) hPhi hc.hfinvV).1
  have hQraw_lt : Qraw < 2 ^ (80 * c.n) := by
    dsimp only [Qraw]
    rw [hc.hnm1, Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (by positivity : 0 < 2 ^ (80 * (c.n - 1))),
      ← pow_add, show 80 * c.n + 80 * (c.n - 1) = 80 * (c.n + c.n - 1) by have := hc.hn2; omega]
    exact hPF.1
  have hQmask : Valid (2 ^ 39) c.n (Nat.land Qraw c.mask39N) := by
    rw [hc.hmask39N]; exact valid_land_low hQraw_lt
  set Q := swarN c (Nat.land Qraw c.mask39N)
  have hQv : Valid c.q c.n Q := by
    simpa [Q, swarN, hc.hmu, hc.hm40N, hc.hsmN, hc.hbiN] using
      (swarMod_sound hc.hq2 (lt_trans hc.hq14 (by decide : 2 ^ 14 < 2 ^ 15)) (le_refl (2 ^ 39)) hQmask).1
  -- Q * negF has length n + (n + 1) - 1 = 2 * n
  have hQNv : Valid (c.n * c.q * c.q) (2 * c.n) (Q * c.negF) := by
    have h := (valid_mul_poly (by have := hc.hn2; omega) (by omega)
      (by have := hc.hq2; omega) (by have := hc.hq2; omega)
      (le_trans hnq2 (Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 38 ≤ 80))) hQv hc.hnegV).1
    simpa only [show c.n + (c.n + 1) - 1 = 2 * c.n by omega] using h
  have hQNd : decode c.q (2 * c.n) (Q * c.negF) = decode c.q c.n Q * (-f) := by
    have h := decode_mul_poly (q := c.q) (by have := hc.hn2; omega) (by omega)
      (by have := hc.hq2; omega) (by have := hc.hq2; omega)
      (le_trans hnq2 (Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 38 ≤ 80))) hQv hc.hnegV
    rw [show c.n + (c.n + 1) - 1 = 2 * c.n by omega, hc.hnegD] at h
    exact h
  have hsum_b : c.q + c.n * c.q * c.q ≤ 2 ^ 39 := by
    have := hc.hq14; omega
  have hPQNv := (valid_add (le_trans hsum_b (Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 39 ≤ 80))) hPv hQNv).1
  have hPQNd := decode_add (q := c.q) (le_trans hsum_b (Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 39 ≤ 80))) hPv hQNv
  set R0 := swar2N c (P + Q * c.negF)
  have hR0v : Valid c.q (2 * c.n) R0 := by
    simpa [R0, swar2N, hc.hmu, hc.hm40_2N, hc.hsm2N, hc.hbi2N] using
      (swarMod_sound hc.hq2 (lt_trans hc.hq14 (by decide : 2 ^ 14 < 2 ^ 15)) hsum_b hPQNv).1
  have hR0d : decode c.q (2 * c.n) R0 = decode c.q c.n A * decode c.q c.n B - decode c.q c.n Q * f := by
    have h := decode_swarMod hc.hq2 (lt_trans hc.hq14 (by decide : 2 ^ 14 < 2 ^ 15)) hsum_b hPQNv
    have h' : decode c.q (2 * c.n) R0 = decode c.q (2 * c.n) (P + Q * c.negF) := by
      simpa [R0, swar2N, hc.hmu, hc.hm40_2N, hc.hsm2N, hc.hbi2N] using h
    rw [h', hPQNd, hPd, hQNd]
    ring
  unfold mulMod mulModStep at hres
  change (if Nat.blt R0 c.boundN then some R0 else none) = some R at hres
  by_cases hlt : Nat.blt R0 c.boundN = true
  · rw [if_pos hlt] at hres
    injection hres with hEq
    subst hEq
    have hRlt : R0 < 2 ^ (80 * c.n) := by rw [← hc.hboundN]; exact Nat.blt_eq.mp hlt
    have hRv : Valid c.q c.n R0 := ⟨hRlt, fun i hi => hR0v.2 i (by omega)⟩
    have hRd : decode c.q c.n R0 = decode c.q (2 * c.n) R0 :=
      (decode_weaken_len (by omega : c.n ≤ 2 * c.n) hRlt).symm
    refine ⟨hRv, ?_⟩
    rw [hRd, hR0d]
    refine ⟨-decode c.q c.n Q, ?_⟩
    ring
  · rw [if_neg hlt] at hres; cases hres

private def powModGo (c : MulCtx) : ℕ → ℕ → ℕ → ℕ → Option ℕ
  | 0, _, _, res => some res
  | fuel + 1, b, e, res =>
    match Nat.beq e 0 with
    | true => some res
    | false =>
      match (match Nat.beq (e % 2) 1 with | true => mulMod c res b | false => some res) with
      | none => none
      | some res' =>
        let e' := e / 2
        match Nat.beq e' 0 with
        | true => some res'
        | false =>
          match mulMod c b b with
          | none => none
          | some b' => powModGo c fuel b' e' res'

private lemma powModGo_sound {c : MulCtx} {f base : (ZMod c.q)[X]} (hc : CtxValid c f) :
    ∀ fuel b e res k step R : ℕ,
      e < 2 ^ fuel →
      Valid c.q c.n b → Valid c.q c.n res →
      f ∣ decode c.q c.n res - base ^ k →
      f ∣ decode c.q c.n b - base ^ step →
      powModGo c fuel b e res = some R →
      Valid c.q c.n R ∧ f ∣ decode c.q c.n R - base ^ (k + e * step)
  | 0, b, e, res, k, step, R, he, _, hresV, hresD, _, hEq => by
    have he0 : e = 0 := by omega
    subst he0
    simp only [powModGo, Option.some.injEq] at hEq
    subst hEq
    simpa using ⟨hresV, hresD⟩
  | fuel + 1, b, e, res, k, step, R, he, hbV, hresV, hresD, hbD, hEq => by
    unfold powModGo at hEq
    cases h0 : Nat.beq e 0
    · rw [h0] at hEq
      dsimp only at hEq
      have hr : e % 2 = 0 ∨ e % 2 = 1 := by omega
      have hstep1 : ∃ res', (match Nat.beq (e % 2) 1 with | true => mulMod c res b | false => some res) = some res' ∧
          Valid c.q c.n res' ∧ f ∣ decode c.q c.n res' - base ^ (k + (e % 2) * step) := by
        rcases hr with h | h
        · simp only [h]
          exact ⟨res, rfl, hresV, by simpa using hresD⟩
        · simp only [h]
          cases hm : mulMod c res b with
          | none => simp [h, hm] at hEq
          | some res' =>
            have hms := mulMod_sound hc hresV hbV hm
            refine ⟨res', rfl, hms.1, ?_⟩
            have hd := dvd_mul_sub_mul hresD hbD
            rw [← pow_add] at hd
            simpa [one_mul] using dvd_sub_trans hms.2 hd
      obtain ⟨res', hres'_eq, hres'V, hres'D⟩ := hstep1
      rw [hres'_eq] at hEq
      dsimp only at hEq
      cases h0' : Nat.beq (e / 2) 0
      · rw [h0'] at hEq
        dsimp only at hEq
        cases hbb : mulMod c b b with
        | none => rw [hbb] at hEq; cases hEq
        | some b' =>
          rw [hbb] at hEq
          dsimp only at hEq
          have hbbs := mulMod_sound hc hbV hbV hbb
          have hb'D : f ∣ decode c.q c.n b' - base ^ (2 * step) := by
            have hd := dvd_mul_sub_mul hbD hbD
            rw [← pow_add, show step + step = 2 * step by ring] at hd
            exact dvd_sub_trans hbbs.2 hd
          have he2 : e / 2 < 2 ^ fuel := by
            have : 2 ^ (fuel + 1) = 2 ^ fuel * 2 := pow_succ 2 fuel
            omega
          have hrec := powModGo_sound hc fuel b' (e / 2) res' (k + (e % 2) * step) (2 * step) R
            he2 hbbs.1 hres'V hres'D hb'D hEq
          have hexp : k + (e % 2) * step + (e / 2) * (2 * step) = k + e * step := by
            have hdm := Nat.div_add_mod e 2
            nlinarith
          rwa [hexp] at hrec
      · rw [h0'] at hEq
        simp only [Option.some.injEq] at hEq
        subst hEq
        have he2 : e / 2 = 0 := Nat.beq_eq.mp h0'
        have he_eq : e = e % 2 := by omega
        rw [← he_eq] at hres'D
        exact ⟨hres'V, hres'D⟩
    · rw [h0] at hEq
      simp only [Option.some.injEq] at hEq
      subst hEq
      have he0 : e = 0 := Nat.beq_eq.mp h0
      subst he0
      simpa using ⟨hresV, hresD⟩

private def babyStepsGo (c : MulCtx) (g : ℕ) : ℕ → ℕ → List ℕ → Option (List ℕ)
  | 0, _, acc => some acc.reverse
  | k + 1, cur, acc =>
    match mulMod c cur g with
    | none => none
    | some nxt => babyStepsGo c g k nxt (cur :: acc)

private lemma babyStepsGo_sound {c : MulCtx} {f : (ZMod c.q)[X]} (hc : CtxValid c f)
    {g : ℕ} (hgV : Valid c.q c.n g) :
    ∀ k cur acc res,
      Valid c.q c.n cur →
      f ∣ decode c.q c.n cur - (decode c.q c.n g) ^ acc.length →
      (∀ i (hi : i < acc.length),
        Valid c.q c.n (acc.reverse[i]'(by simpa using hi)) ∧
        f ∣ decode c.q c.n (acc.reverse[i]'(by simpa using hi)) - (decode c.q c.n g) ^ i) →
      babyStepsGo c g k cur acc = some res →
      res.length = acc.length + k ∧
      ∀ i (hi : i < res.length),
        Valid c.q c.n (res[i]'hi) ∧
        f ∣ decode c.q c.n (res[i]'hi) - (decode c.q c.n g) ^ i
  | 0, cur, acc, res, _, _, hacc, hEq => by
    simp only [babyStepsGo, Option.some.injEq] at hEq
    subst hEq
    refine ⟨by simp, fun i hi => hacc i (by simpa using hi)⟩
  | k + 1, cur, acc, res, hcurV, hcurD, hacc, hEq => by
    unfold babyStepsGo at hEq
    cases hm : mulMod c cur g with
    | none => rw [hm] at hEq; cases hEq
    | some nxt =>
      rw [hm] at hEq
      have hms := mulMod_sound hc hcurV hgV hm
      have hnxtD : f ∣ decode c.q c.n nxt - (decode c.q c.n g) ^ (cur :: acc).length := by
        have hd := dvd_mul_sub_mul hcurD (by simp : f ∣ decode c.q c.n g - decode c.q c.n g)
        simp only [List.length_cons, pow_succ]
        exact dvd_sub_trans hms.2 hd
      have hacc' : ∀ i (hi : i < (cur :: acc).length),
          Valid c.q c.n ((cur :: acc).reverse[i]'(by simpa using hi)) ∧
          f ∣ decode c.q c.n ((cur :: acc).reverse[i]'(by simpa using hi)) - (decode c.q c.n g) ^ i := by
        intro i hi
        simp only [List.reverse_cons]
        by_cases hlt : i < acc.length
        · have hget : (acc.reverse ++ [cur])[i]'(by simp; simp at hi; omega) =
              acc.reverse[i]'(by simpa using hlt) :=
            List.getElem_append_left (by simpa using hlt)
          rw [hget]
          exact hacc i hlt
        · have heqi : i = acc.length := by simp at hi; omega
          subst heqi
          have hget : (acc.reverse ++ [cur])[acc.length]'(by simp) = cur := by
            simp [List.getElem_append_right]
          rw [hget]
          exact ⟨hcurV, hcurD⟩
      have hrec := babyStepsGo_sound hc hgV k nxt (cur :: acc) res hms.1 hnxtD hacc' hEq
      simpa only [List.length_cons, show acc.length + 1 + k = acc.length + (k + 1) by omega] using hrec

private def linCombGo (c : MulCtx) : ℕ → List ℕ → ℕ → ℕ
  | _, [], acc => swarN c acc
  | curH, b :: rest, acc =>
    let coeff := Nat.land curH c.mask80
    let acc' := match Nat.beq coeff 0 with | true => acc | false => acc + coeff * b
    linCombGo c (curH >>> 80) rest acc'

private lemma linCombGo_sound {c : MulCtx} {f : (ZMod c.q)[X]} (hc : CtxValid c f)
    {g : ℕ} (hgV : Valid c.q c.n g) :
    ∀ (bs : List ℕ) (h s0 acc k : ℕ),
      bs.length + k ≤ 25 →
      Valid c.q c.n h →
      Valid (k * c.q * c.q + 1) c.n acc →
      (∀ i (hi : i < bs.length),
        Valid c.q c.n (bs[i]'hi) ∧
        f ∣ decode c.q c.n (bs[i]'hi) - (decode c.q c.n g) ^ (i + k)) →
      let R := linCombGo c (h >>> (80 * (s0 + k))) bs acc
      Valid c.q c.n R ∧
      f ∣ decode c.q c.n R - (decode c.q c.n acc +
        ∑ i ∈ Finset.range bs.length,
          C ((lane80 h (s0 + k + i) : ℕ) : ZMod c.q) * (decode c.q c.n g) ^ (i + k))
  | [], h, s0, acc, k, hlen, _, haccV, _ => by
    dsimp only [linCombGo, List.length_nil, Finset.range_zero, Finset.sum_empty, add_zero]
    have hb : k * c.q * c.q + 1 ≤ 2 ^ 39 := by
      have hk : k ≤ 25 := by omega
      calc k * c.q * c.q + 1 ≤ 25 * 2 ^ 14 * 2 ^ 14 + 1 :=
            Nat.add_le_add_right (Nat.mul_le_mul (Nat.mul_le_mul hk (le_of_lt hc.hq14)) (le_of_lt hc.hq14)) 1
        _ ≤ 2 ^ 39 := by decide
    have hs := swarMod_sound hc.hq2 (lt_trans hc.hq14 (by decide : 2 ^ 14 < 2 ^ 15)) hb haccV
    have hd := decode_swarMod hc.hq2 (lt_trans hc.hq14 (by decide : 2 ^ 14 < 2 ^ 15)) hb haccV
    refine ⟨?_, ?_⟩
    · simpa [swarN, hc.hmu, hc.hm40N, hc.hsmN, hc.hbiN] using hs.1
    · have hdeq : decode c.q c.n (swarN c acc) = decode c.q c.n acc := by
        simpa [swarN, hc.hmu, hc.hm40N, hc.hsmN, hc.hbiN] using hd
      rw [hdeq, add_zero, sub_self]
      exact dvd_zero f
  | b :: rest, h, s0, acc, k, hlen, hhV, haccV, hbs => by
    unfold linCombGo
    dsimp only
    have hb0 := hbs 0 (by simp)
    have hcoeff_eq : Nat.land (h >>> (80 * (s0 + k))) c.mask80 = lane80 h (s0 + k) := by
      rw [hc.hmask80, land_two_pow_sub_one, lane80]
    have hcoeff_lt : lane80 h (s0 + k) < c.q := by
      by_cases hlt : s0 + k < c.n
      · exact hhV.2 (s0 + k) hlt
      · have hge : 2 ^ (80 * c.n) ≤ 2 ^ (80 * (s0 + k)) := Nat.pow_le_pow_right (by decide) (by omega)
        rw [lane80_eq_div, Nat.div_eq_of_lt (lt_of_lt_of_le hhV.1 hge)]
        have := hc.hq2; omega
    have hshr : (h >>> (80 * (s0 + k))) >>> 80 = h >>> (80 * (s0 + (k + 1))) := by
      rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
        Nat.div_div_eq_div_mul, ← pow_add, show 80 * (s0 + k) + 80 = 80 * (s0 + (k + 1)) by ring]
    set coeff := lane80 h (s0 + k)
    set acc' := match Nat.beq coeff 0 with | true => acc | false => acc + coeff * b
    have hacc'B : Valid ((k + 1) * c.q * c.q + 1) c.n acc' ∧
        decode c.q c.n acc' = decode c.q c.n acc + C ((coeff : ℕ) : ZMod c.q) * decode c.q c.n b := by
      dsimp only [acc']
      cases h0 : Nat.beq coeff 0
      · have hpos : 0 < coeff := by
          have : coeff ≠ 0 := fun hz => by simp [hz] at h0
          omega
        have hcb_le : coeff * c.q ≤ 2 ^ 80 := by
          calc coeff * c.q ≤ 2 ^ 14 * 2 ^ 14 :=
                Nat.mul_le_mul (le_of_lt (lt_trans hcoeff_lt hc.hq14)) (le_of_lt hc.hq14)
            _ ≤ 2 ^ 80 := by decide
        have hmulV := (valid_mul_scalar hcb_le hpos hb0.1).1
        have hmulD := decode_mul_scalar (q := c.q) hcb_le hpos hb0.1
        have hadd_le : (k * c.q * c.q + 1) + coeff * c.q ≤ (k + 1) * c.q * c.q + 1 := by
          have : coeff * c.q ≤ c.q * c.q := Nat.mul_le_mul_right c.q (le_of_lt hcoeff_lt)
          nlinarith
        have hadd_80 : (k * c.q * c.q + 1) + coeff * c.q ≤ 2 ^ 80 := by
          have hk : k + 1 ≤ 25 := by simp only [List.length_cons] at hlen; omega
          calc (k * c.q * c.q + 1) + coeff * c.q ≤ (k + 1) * c.q * c.q + 1 := hadd_le
            _ ≤ 25 * 2 ^ 14 * 2 ^ 14 + 1 :=
                Nat.add_le_add_right (Nat.mul_le_mul (Nat.mul_le_mul hk (le_of_lt hc.hq14)) (le_of_lt hc.hq14)) 1
            _ ≤ 2 ^ 80 := by decide
        have hv := valid_mono hadd_le (valid_add hadd_80 haccV hmulV).1
        have hd := decode_add (q := c.q) hadd_80 haccV hmulV
        rw [hmulD] at hd
        exact ⟨hv, hd⟩
      · have hz : coeff = 0 := Nat.beq_eq.mp h0
        refine ⟨valid_mono (by nlinarith) haccV, ?_⟩
        simp [hz]
    have hbs' : ∀ i (hi : i < rest.length),
        Valid c.q c.n (rest[i]'hi) ∧
        f ∣ decode c.q c.n (rest[i]'hi) - (decode c.q c.n g) ^ (i + (k + 1)) := by
      intro i hi
      have h := hbs (i + 1) (by simp; omega)
      simpa only [List.getElem_cons_succ, show i + 1 + k = i + (k + 1) by omega] using h
    have hrec := linCombGo_sound hc hgV rest h s0 acc' (k + 1)
      (by simp only [List.length_cons] at hlen; omega) hhV hacc'B.1 hbs'
    rw [hcoeff_eq, hshr]
    refine ⟨hrec.1, ?_⟩
    have hsum_split : ∑ i ∈ Finset.range (b :: rest).length,
        C ((lane80 h (s0 + k + i) : ℕ) : ZMod c.q) * (decode c.q c.n g) ^ (i + k) =
        C ((coeff : ℕ) : ZMod c.q) * (decode c.q c.n g) ^ k +
        ∑ i ∈ Finset.range rest.length,
          C ((lane80 h (s0 + (k + 1) + i) : ℕ) : ZMod c.q) * (decode c.q c.n g) ^ (i + (k + 1)) := by
      rw [List.length_cons, Finset.sum_range_succ', add_comm]
      simp only [add_zero, zero_add]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [show s0 + k + (i + 1) = s0 + (k + 1) + i by omega,
        show i + 1 + k = i + (k + 1) by omega]
    rw [hsum_split]
    have hdiff : decode c.q c.n acc' - (decode c.q c.n acc + C ((coeff : ℕ) : ZMod c.q) * (decode c.q c.n g) ^ k) =
        C ((coeff : ℕ) : ZMod c.q) * (decode c.q c.n b - (decode c.q c.n g) ^ k) := by
      rw [hacc'B.2]; ring
    have hd1 : f ∣ decode c.q c.n acc' - (decode c.q c.n acc + C ((coeff : ℕ) : ZMod c.q) * (decode c.q c.n g) ^ k) := by
      rw [hdiff]; exact dvd_mul_of_dvd_right (by simpa using hb0.2) _
    have htotal := dvd_add hrec.2 hd1
    convert htotal using 1
    ring

private def giantGo (c : MulCtx) (h G : ℕ) (bs : List ℕ) (s numBlocks : ℕ) : ℕ → ℕ → Option ℕ
  | 0, acc => some acc
  | j + 1, acc =>
    let L := linCombGo c (h >>> (80 * (j * s))) bs 0
    match (match Nat.beq (j + 1) numBlocks with
      | true => some L
      | false =>
        match mulMod c acc G with
        | none => none
        | some prod => some (swarN c (prod + L))) with
    | none => none
    | some acc' => giantGo c h G bs s numBlocks j acc'

private lemma giantGo_sound {c : MulCtx} {f : (ZMod c.q)[X]} (hc : CtxValid c f)
    {h g G : ℕ} {bs : List ℕ} {s numBlocks : ℕ}
    (hs_len : bs.length = s) (hs_le : s ≤ 25) (hnb_pos : 0 < numBlocks)
    (hhV : Valid c.q c.n h) (hgV : Valid c.q c.n g) (hGV : Valid c.q c.n G)
    (hGD : f ∣ decode c.q c.n G - (decode c.q c.n g) ^ s)
    (hbs : ∀ i (hi : i < bs.length),
      Valid c.q c.n (bs[i]'hi) ∧
      f ∣ decode c.q c.n (bs[i]'hi) - (decode c.q c.n g) ^ i) :
    ∀ j acc R : ℕ,
      j ≤ numBlocks →
      Valid c.q c.n acc →
      (j < numBlocks →
        f ∣ decode c.q c.n acc -
          ∑ k ∈ Finset.Ico (j * s) (numBlocks * s),
            C ((lane80 h k : ℕ) : ZMod c.q) * (decode c.q c.n g) ^ (k - j * s)) →
      giantGo c h G bs s numBlocks j acc = some R →
      Valid c.q c.n R ∧
      f ∣ decode c.q c.n R -
        ∑ k ∈ Finset.range (numBlocks * s),
          C ((lane80 h k : ℕ) : ZMod c.q) * (decode c.q c.n g) ^ k
  | 0, acc, R, _, haccV, haccD, hEq => by
    simp only [giantGo, Option.some.injEq] at hEq
    subst hEq
    have h0 := haccD hnb_pos
    simp only [zero_mul, Nat.sub_zero, Nat.Ico_zero_eq_range] at h0
    exact ⟨haccV, h0⟩
  | j + 1, acc, R, hjle, haccV, haccD, hEq => by
    unfold giantGo at hEq
    dsimp only at hEq
    have h0V : Valid (0 * c.q * c.q + 1) c.n 0 := ⟨by positivity, fun _ _ => by simp [lane80_eq_div]⟩
    have hL := linCombGo_sound hc hgV bs h (j * s) 0 0 (by omega) hhV h0V (by simpa using hbs)
    set L := linCombGo c (h >>> (80 * (j * s))) bs 0
    have hL_sum : f ∣ decode c.q c.n L -
        ∑ k ∈ Finset.Ico (j * s) ((j + 1) * s),
          C ((lane80 h k : ℕ) : ZMod c.q) * (decode c.q c.n g) ^ (k - j * s) := by
      have h0dec : decode c.q c.n 0 = 0 := by simp [decode, lane80_eq_div]
      have hL2 := hL.2
      simp only [add_zero, h0dec, zero_add] at hL2
      convert hL2 using 2
      symm
      rw [hs_len]
      refine Finset.sum_nbij' (fun i => j * s + i) (fun k => k - j * s) ?_ ?_ ?_ ?_ ?_
      · intro i hi; simp only [Finset.mem_range, Finset.mem_Ico] at hi ⊢
        have : (j + 1) * s = j * s + s := by ring
        omega
      · intro k hk; simp only [Finset.mem_Ico, Finset.mem_range] at hk ⊢
        have : (j + 1) * s = j * s + s := by ring
        omega
      · intro i _; omega
      · intro k hk; simp only [Finset.mem_Ico] at hk; omega
      · intro i _; simp
    cases htop : Nat.beq (j + 1) numBlocks
    · rw [htop] at hEq
      dsimp only at hEq
      have hlt : j + 1 < numBlocks := by
        have hne : j + 1 ≠ numBlocks := fun he => by simp [he] at htop
        omega
      cases hmul : mulMod c acc G with
      | none => rw [hmul] at hEq; cases hEq
      | some prod =>
        rw [hmul] at hEq
        dsimp only at hEq
        have hms := mulMod_sound hc haccV hGV hmul
        have hL_eq : L = linCombGo c (h >>> (80 * (j * s + 0))) bs 0 := by simp [L]
        have hL1 : Valid c.q c.n L := hL_eq.symm ▸ hL.1
        have hq2_39 : c.q + c.q ≤ 2 ^ 39 := by have := hc.hq14; omega
        have hq2_80 : c.q + c.q ≤ 2 ^ 80 := le_trans hq2_39 (Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 39 ≤ 80))
        have haddV := (valid_add hq2_80 hms.1 hL1).1
        have haddD := decode_add (q := c.q) hq2_80 hms.1 hL1
        have hswV : Valid c.q c.n (swarN c (prod + L)) := by
          simpa [swarN, hc.hmu, hc.hm40N, hc.hsmN, hc.hbiN] using
            (swarMod_sound hc.hq2 (lt_trans hc.hq14 (by decide : 2 ^ 14 < 2 ^ 15)) hq2_39 haddV).1
        have hswD : decode c.q c.n (swarN c (prod + L)) = decode c.q c.n prod + decode c.q c.n L := by
          rw [← haddD]
          simpa [swarN, hc.hmu, hc.hm40N, hc.hsmN, hc.hbiN] using
            decode_swarMod hc.hq2 (lt_trans hc.hq14 (by decide : 2 ^ 14 < 2 ^ 15)) hq2_39 haddV
        have hacc'D : f ∣ decode c.q c.n (swarN c (prod + L)) -
            ∑ k ∈ Finset.Ico (j * s) (numBlocks * s),
              C ((lane80 h k : ℕ) : ZMod c.q) * (decode c.q c.n g) ^ (k - j * s) := by
          have hIco_split : Finset.Ico (j * s) (numBlocks * s) =
              Finset.Ico (j * s) ((j + 1) * s) ∪ Finset.Ico ((j + 1) * s) (numBlocks * s) := by
            have h1 : j * s ≤ (j + 1) * s := Nat.mul_le_mul_right s (by omega)
            have h2 : (j + 1) * s ≤ numBlocks * s := Nat.mul_le_mul_right s (by omega)
            ext k; simp only [Finset.mem_Ico, Finset.mem_union]; omega
          have hdisj : Disjoint (Finset.Ico (j * s) ((j + 1) * s))
              (Finset.Ico ((j + 1) * s) (numBlocks * s)) := by
            rw [Finset.disjoint_left]; intro k hk1 hk2
            simp only [Finset.mem_Ico] at hk1 hk2; omega
          rw [hIco_split, Finset.sum_union hdisj, hswD]
          have hprodD : f ∣ decode c.q c.n prod -
              ∑ k ∈ Finset.Ico ((j + 1) * s) (numBlocks * s),
                C ((lane80 h k : ℕ) : ZMod c.q) * (decode c.q c.n g) ^ (k - j * s) := by
            have hd := dvd_sub_trans hms.2 (dvd_mul_sub_mul (haccD hlt) hGD)
            convert hd using 2
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun k hk => ?_
            simp only [Finset.mem_Ico] at hk
            rw [mul_assoc, ← pow_add, show k - (j + 1) * s + s = k - j * s by
              have : (j + 1) * s = j * s + s := by ring
              omega]
          have htot := dvd_add hL_sum hprodD
          convert htot using 1; ring
        exact giantGo_sound hc hs_len hs_le hnb_pos hhV hgV hGV hGD hbs j (swarN c (prod + L)) R
          (by omega) hswV (fun _ => hacc'D) hEq
    · rw [htop] at hEq
      dsimp only at hEq
      have heqnb : j + 1 = numBlocks := Nat.beq_eq.mp htop
      have hL_sum' : f ∣ decode c.q c.n L -
          ∑ k ∈ Finset.Ico (j * s) (numBlocks * s),
            C ((lane80 h k : ℕ) : ZMod c.q) * (decode c.q c.n g) ^ (k - j * s) := by
        rwa [← heqnb]
      exact giantGo_sound hc hs_len hs_le hnb_pos hhV hgV hGV hGD hbs j L R
        (by omega) hL.1 (fun _ => hL_sum') hEq

private def compMod (c : MulCtx) (s : ℕ) (h g : ℕ) : Option ℕ :=
  match babyStepsGo c g (s + 1) 1 [] with
  | none => none
  | some bsFull =>
    let G := bsFull.getLastD 1
    let bs := bsFull.take s
    let numBlocks := (c.n + s - 1) / s
    giantGo c h G bs s numBlocks numBlocks 0

private lemma compMod_sound {c : MulCtx} {f : (ZMod c.q)[X]} (hc : CtxValid c f)
    {s h g R : ℕ} (hs1 : 1 ≤ s) (hs25 : s ≤ 25)
    (hhV : Valid c.q c.n h) (hgV : Valid c.q c.n g)
    (hres : compMod c s h g = some R) :
    Valid c.q c.n R ∧ f ∣ decode c.q c.n R - (decode c.q c.n h).comp (decode c.q c.n g) := by
  unfold compMod at hres
  cases hbsFull : babyStepsGo c g (s + 1) 1 [] with
  | none => rw [hbsFull] at hres; cases hres
  | some bsFull =>
    rw [hbsFull] at hres
    dsimp only at hres
    have h1V : Valid c.q c.n 1 := by
      refine ⟨lt_of_lt_of_le (by decide : 1 < 2 ^ 80) (Nat.pow_le_pow_right (by decide) (by have := hc.hn2; omega)),
        fun i _ => ?_⟩
      cases i with
      | zero => rw [lane80_eq_div]; simp; exact hc.hq2
      | succ i =>
        rw [lane80_eq_div, Nat.div_eq_of_lt (lt_of_lt_of_le (by decide : 1 < 2 ^ 80)
          (Nat.pow_le_pow_right (by decide) (by omega)))]
        simp; have := hc.hq2; omega
    have h1D : decode c.q c.n 1 = 1 := by
      unfold decode
      rw [Finset.sum_eq_single 0]
      · rw [lane80_eq_div]; simp
      · intro i _ hi
        rw [lane80_eq_div, Nat.div_eq_of_lt (lt_of_lt_of_le (by decide : 1 < 2 ^ 80)
          (Nat.pow_le_pow_right (by decide) (by omega)))]
        simp
      · intro h0; simp only [Finset.mem_range] at h0; have := hc.hn2; omega
    have hbs := babyStepsGo_sound hc hgV (s + 1) 1 [] bsFull h1V
      (by simp [h1D]) (fun _ hi => by simp at hi) hbsFull
    have hlen : bsFull.length = s + 1 := by simpa using hbs.1
    set G := bsFull.getLastD 1
    have hgetLastD : ∀ (l : List ℕ) (d : ℕ) (h : l ≠ []), l.getLastD d = l.getLast h := by
      intro l
      induction l with
      | nil => intro _ h; exact (h rfl).elim
      | cons a t ih =>
        intro d _
        cases t with
        | nil => rfl
        | cons b t' =>
          change (b :: t').getLastD a = (a :: b :: t').getLast (List.cons_ne_nil a (b :: t'))
          rw [List.getLast_cons (List.cons_ne_nil b t')]
          exact ih a (List.cons_ne_nil b t')
    have hGeq : G = bsFull[s]'(by omega) := by
      dsimp only [G]
      have hne : bsFull ≠ [] := fun h => by simp [h] at hlen
      rw [hgetLastD bsFull 1 hne, List.getLast_eq_getElem]
      congr 1; omega
    have hGs := hbs.2 s (by omega)
    rw [← hGeq] at hGs
    set bs := bsFull.take s
    have hbs_len : bs.length = s := by simp [bs, hlen]
    have hbs_s : ∀ i (hi : i < bs.length),
        Valid c.q c.n (bs[i]'hi) ∧ f ∣ decode c.q c.n (bs[i]'hi) - (decode c.q c.n g) ^ i := by
      intro i hi
      have hlt : i < s := by omega
      have hget : bs[i]'hi = bsFull[i]'(by omega) := List.getElem_take
      rw [hget]
      exact hbs.2 i (by omega)
    set numBlocks := (c.n + s - 1) / s
    have hnb_pos : 0 < numBlocks := by
      dsimp only [numBlocks]
      exact Nat.div_pos (by have := hc.hn2; omega) hs1
    have hnb_ge : c.n ≤ numBlocks * s := by
      dsimp only [numBlocks]
      have hdm : s * ((c.n + s - 1) / s) + (c.n + s - 1) % s = c.n + s - 1 := Nat.div_add_mod (c.n + s - 1) s
      have hm : (c.n + s - 1) % s < s := Nat.mod_lt (c.n + s - 1) hs1
      have hcomm : s * ((c.n + s - 1) / s) = ((c.n + s - 1) / s) * s := mul_comm _ _
      omega
    have h0V : Valid c.q c.n 0 := ⟨by positivity, fun _ _ => by simp [lane80_eq_div]; have := hc.hq2; omega⟩
    have hgiant := giantGo_sound hc hbs_len hs25 hnb_pos hhV hgV hGs.1 hGs.2 hbs_s numBlocks 0 R
      (le_refl numBlocks) h0V (fun hlt => by omega) hres
    refine ⟨hgiant.1, ?_⟩
    have hcomp_eq : (decode c.q c.n h).comp (decode c.q c.n g) =
        ∑ k ∈ Finset.range (numBlocks * s),
          C ((lane80 h k : ℕ) : ZMod c.q) * (decode c.q c.n g) ^ k := by
      unfold decode
      rw [Polynomial.sum_comp]
      have hsub : Finset.range c.n ⊆ Finset.range (numBlocks * s) := Finset.range_mono hnb_ge
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun k _ => by simp [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_pow_comp]
      · intro k hk1 hk2
        simp only [Finset.mem_range] at hk1 hk2
        have hge : 2 ^ (80 * c.n) ≤ 2 ^ (80 * k) := Nat.pow_le_pow_right (by decide) (by omega)
        rw [lane80_eq_div, Nat.div_eq_of_lt (lt_of_lt_of_le hhV.1 hge)]
        simp
    rw [hcomp_eq]
    exact hgiant.2

private def findDegGo (mask80 : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | d + 1, v =>
    match Nat.beq (Nat.land (v >>> (80 * (d + 1))) mask80) 0 with
    | true => findDegGo mask80 d v
    | false => d + 1

private def gcdGo (c : MulCtx) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => false
  | fuel + 1, a, da, b, db =>
    match Nat.beq b 0 with
    | true => Nat.blt 0 a && Nat.blt a c.q
    | false =>
      match Nat.blt da db with
      | true => gcdGo c fuel b db a da
      | false =>
        if Nat.ble da c.n && Nat.beq (b >>> (80 * (db + 1))) 0 then
          let la := Nat.land (a >>> (80 * da)) c.mask80
          let lb := Nat.land (b >>> (80 * db)) c.mask80
          let a' := swarN1 c (lb * a + (((c.q - la) * b) <<< (80 * (da - db))))
          match Nat.beq a' 0 with
          | true => Nat.blt 0 b && Nat.blt b c.q
          | false =>
            let da' := findDegGo c.mask80 (da - 1) a'
            gcdGo c fuel a' da' b db
        else false

private lemma isUnit_decode_const {c : MulCtx} {f : (ZMod c.q)[X]} (hc : CtxValid c f)
    [Fact c.q.Prime] {a : ℕ} (ha0 : 0 < a) (haq : a < c.q) :
    IsUnit (decode c.q (c.n + 1) a) := by
  have hdec : decode c.q (c.n + 1) a = C (a : ZMod c.q) := by
    unfold decode
    rw [Finset.sum_eq_single 0]
    · rw [lane80_eq_div, mul_zero, pow_zero, Nat.div_one]
      have ha80 : a < 2 ^ 80 := lt_trans haq (lt_trans hc.hq14 (Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide : 14 < 80)))
      rw [Nat.mod_eq_of_lt ha80, pow_zero, mul_one]
    · intro i _ hi
      rw [lane80_eq_div]
      have h14_80 : 2 ^ 14 < 2 ^ 80 := Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide : 14 < 80)
      have ha80 : a < 2 ^ (80 * i) := lt_of_lt_of_le (lt_trans haq (lt_trans hc.hq14 h14_80))
        (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 80 ≤ 80 * i))
      rw [Nat.div_eq_of_lt ha80]; simp
    · intro h0; simp only [Finset.mem_range] at h0; omega
  rw [hdec]
  have hne : (a : ZMod c.q) ≠ 0 := by
    intro hz
    have hd := (ZMod.natCast_eq_zero_iff a c.q).mp hz
    have hle := Nat.le_of_dvd ha0 hd
    omega
  exact (isUnit_iff_ne_zero.mpr hne).map C

private lemma gcdGo_sound {c : MulCtx} {f : (ZMod c.q)[X]} (hc : CtxValid c f)
    [Fact c.q.Prime] :
    ∀ fuel a da b db : ℕ,
      Valid c.q (c.n + 1) a → Valid c.q (c.n + 1) b →
      gcdGo c fuel a da b db = true →
      IsCoprime (decode c.q (c.n + 1) a) (decode c.q (c.n + 1) b)
  | 0, _, _, _, _, _, _, h => by simp [gcdGo] at h
  | fuel + 1, a, da, b, db, haV, hbV, h => by
    unfold gcdGo at h
    cases hb0 : Nat.beq b 0
    · rw [hb0] at h; dsimp only at h
      cases hlt : Nat.blt da db
      · rw [hlt] at h; dsimp only at h
        by_cases hchk : (Nat.ble da c.n && Nat.beq (b >>> (80 * (db + 1))) 0) = true
        · rw [if_pos hchk] at h
          simp only [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at hchk
          rcases hchk with ⟨hda_le, hb_hi⟩
          have hdb_le : db ≤ da := by
            have hnot : ¬ da < db := fun hc' => by simp [Nat.blt_eq.mpr hc'] at hlt
            omega
          have hq0 : 0 < c.q := by have := hc.hq2; omega
          set la := Nat.land (a >>> (80 * da)) c.mask80
          set lb := Nat.land (b >>> (80 * db)) c.mask80
          have hla_eq : la = lane80 a da := by dsimp only [la]; rw [hc.hmask80, land_two_pow_sub_one, lane80]
          have hlb_eq : lb = lane80 b db := by dsimp only [lb]; rw [hc.hmask80, land_two_pow_sub_one, lane80]
          have hla_lt : la < c.q := by rw [hla_eq]; exact haV.2 da (by omega)
          have hlb_lt : lb < c.q := by rw [hlb_eq]; exact hbV.2 db (by omega)
          -- b < 2^(80 * (db + 1)), so b is Valid q (db + 1)
          have hb_lt : b < 2 ^ (80 * (db + 1)) := by
            rw [Nat.shiftRight_eq_div_pow] at hb_hi
            exact (Nat.div_eq_zero_iff_lt (by positivity : 0 < 2 ^ (80 * (db + 1)))).mp hb_hi
          have hbV_small : Valid c.q (db + 1) b := ⟨hb_lt, fun i hi => hbV.2 i (by omega)⟩
          have hq_sub_pos : 0 < c.q - la := by omega
          have hq_sub_le : (c.q - la) * c.q ≤ 2 ^ 38 := by
            calc (c.q - la) * c.q ≤ 2 ^ 14 * 2 ^ 14 :=
                  Nat.mul_le_mul (by have := hc.hq14; omega) (le_of_lt hc.hq14)
              _ ≤ 2 ^ 38 := by decide
          have hqbV := (valid_mul_scalar (le_trans hq_sub_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 38 ≤ 80))) hq_sub_pos hbV_small).1
          have hqbD := decode_mul_scalar (q := c.q) (le_trans hq_sub_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 38 ≤ 80))) hq_sub_pos hbV_small
          have hshV := (valid_shiftLeft (s := da - db) (le_trans hq_sub_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 38 ≤ 80))) (Nat.mul_pos hq_sub_pos hq0) hqbV).1
          have hshD := decode_shiftLeft (q := c.q) (s := da - db) (le_trans hq_sub_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 38 ≤ 80))) (Nat.mul_pos hq_sub_pos hq0) hqbV
          have hlen_eq : db + 1 + (da - db) = da + 1 := by omega
          have hshV' : Valid ((c.q - la) * c.q) (c.n + 1) (((c.q - la) * b) <<< (80 * (da - db))) :=
            valid_weaken_len (by omega) (Nat.mul_pos hq_sub_pos hq0) hshV
          have hshD' : decode c.q (c.n + 1) (((c.q - la) * b) <<< (80 * (da - db))) =
              C (((c.q - la : ℕ) : ZMod c.q)) * decode c.q (c.n + 1) b * X ^ (da - db) := by
            rw [decode_weaken_len (by omega : db + 1 + (da - db) ≤ c.n + 1) hshV.1, hshD, hqbD,
              decode_weaken_len (by omega : db + 1 ≤ c.n + 1) hb_lt]
          -- lb * a (handle lb = 0 or lb > 0 cleanly!)
          have hlba : Valid (c.q * c.q) (c.n + 1) (lb * a) ∧
              decode c.q (c.n + 1) (lb * a) = C (lb : ZMod c.q) * decode c.q (c.n + 1) a := by
            by_cases hlb0 : lb = 0
            · rw [hlb0, zero_mul, Nat.cast_zero, map_zero, zero_mul]
              refine ⟨⟨by positivity, fun _ _ => by simp [lane80_eq_div]; positivity⟩, ?_⟩
              simp [decode, lane80_eq_div]
            · have hle : lb * c.q ≤ c.q * c.q := Nat.mul_le_mul_right c.q (le_of_lt hlb_lt)
              have h80 : lb * c.q ≤ 2 ^ 80 := by
                calc lb * c.q ≤ 2 ^ 14 * 2 ^ 14 :=
                      Nat.mul_le_mul (le_of_lt (lt_trans hlb_lt hc.hq14)) (le_of_lt hc.hq14)
                  _ ≤ 2 ^ 80 := by decide
              exact ⟨valid_mono hle (valid_mul_scalar h80 (by omega) haV).1,
                decode_mul_scalar (q := c.q) h80 (by omega) haV⟩
          have hsum_le : c.q * c.q + (c.q - la) * c.q ≤ 2 ^ 39 := by
            calc c.q * c.q + (c.q - la) * c.q ≤ 2 ^ 14 * 2 ^ 14 + 2 ^ 14 * 2 ^ 14 :=
                  Nat.add_le_add (Nat.mul_le_mul (le_of_lt hc.hq14) (le_of_lt hc.hq14))
                    (Nat.mul_le_mul (by have := hc.hq14; omega) (le_of_lt hc.hq14))
              _ ≤ 2 ^ 39 := by decide
          have hsumV := (valid_add (le_trans hsum_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 39 ≤ 80))) hlba.1 hshV').1
          have hsumD := decode_add (q := c.q) (le_trans hsum_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 39 ≤ 80))) hlba.1 hshV'
          set a' := swarN1 c (lb * a + (((c.q - la) * b) <<< (80 * (da - db))))
          have ha'V : Valid c.q (c.n + 1) a' := by
            simpa [a', swarN1, hc.hmu, hc.hm40_N1, hc.hsmN1, hc.hbiN1] using
              (swarMod_sound hc.hq2 (lt_trans hc.hq14 (by decide : 2 ^ 14 < 2 ^ 15)) hsum_le hsumV).1
          have ha'D : decode c.q (c.n + 1) a' =
              C (lb : ZMod c.q) * decode c.q (c.n + 1) a +
              C ((c.q - la : ℕ) : ZMod c.q) * decode c.q (c.n + 1) b * X ^ (da - db) := by
            have hd := decode_swarMod hc.hq2 (lt_trans hc.hq14 (by decide : 2 ^ 14 < 2 ^ 15)) hsum_le hsumV
            have hd' : decode c.q (c.n + 1) a' = decode c.q (c.n + 1) (lb * a + (((c.q - la) * b) <<< (80 * (da - db)))) := by
              simpa [a', swarN1, hc.hmu, hc.hm40_N1, hc.hsmN1, hc.hbiN1] using hd
            rw [hd', hsumD, hlba.2, hshD']
          cases ha'0 : Nat.beq a' 0
          · rw [ha'0] at h; dsimp only at h
            have hcop := gcdGo_sound hc fuel a' (findDegGo c.mask80 (da - 1) a') b db ha'V hbV h
            rcases hcop with ⟨u, v, huv⟩
            refine ⟨u * C (lb : ZMod c.q),
              v + u * C ((c.q - la : ℕ) : ZMod c.q) * X ^ (da - db), ?_⟩
            rw [ha'D] at huv
            linear_combination huv
          · rw [ha'0] at h
            simp only [Bool.and_eq_true, Nat.blt_eq] at h
            obtain ⟨u, hu⟩ := isUnit_decode_const hc h.1 h.2; exact ⟨0, ↑u⁻¹, by rw [← hu]; simp⟩
        · rw [if_neg hchk] at h; cases h
      · rw [hlt] at h; dsimp only at h
        exact (gcdGo_sound hc fuel b db a da hbV haV h).symm
    · rw [hb0] at h
      simp only [Bool.and_eq_true, Nat.blt_eq] at h
      obtain ⟨u, hu⟩ := isUnit_decode_const hc h.1 h.2; exact ⟨↑u⁻¹, 0, by rw [← hu]; simp⟩

/-! ### Part 6: Small Primality & Prime-Factor Completeness -/

private def isPrimeSmallGo (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, d =>
    if Nat.blt n (d * d) then true
    else if Nat.beq (n % d) 0 then false
    else isPrimeSmallGo n fuel (d + 2)

private def isPrimeSmall (n : ℕ) : Bool :=
  if Nat.blt n 2 then false
  else if Nat.beq n 2 then true
  else if Nat.beq (n % 2) 0 then false
  else isPrimeSmallGo n 100 3

private lemma isPrimeSmallGo_sound (n : ℕ) (hodd : n % 2 = 1) :
    ∀ fuel d : ℕ, d % 2 = 1 → 3 ≤ d →
      isPrimeSmallGo n fuel d = true →
      ∀ k : ℕ, d ≤ k → k * k ≤ n → ¬ k ∣ n
  | 0, _, _, _, h => by simp [isPrimeSmallGo] at h
  | fuel + 1, d, hd_odd, hd3, h => by
    unfold isPrimeSmallGo at h
    by_cases hlt : Nat.blt n (d * d) = true
    · intro k hk1 hk2 _
      have hlt' : n < d * d := Nat.blt_eq.mp hlt
      have : d * d ≤ k * k := Nat.mul_le_mul hk1 hk1
      omega
    · rw [if_neg hlt] at h
      by_cases hdiv : Nat.beq (n % d) 0 = true
      · rw [if_pos hdiv] at h; cases h
      · rw [if_neg hdiv] at h
        intro k hk1 hk2 hdvd
        by_cases hk_eq : k = d
        · subst hk_eq
          have hmod : n % k = 0 := Nat.mod_eq_zero_of_dvd hdvd
          exact hdiv (Nat.beq_eq.mpr hmod)
        · by_cases hk_even : k % 2 = 0
          · have h2 : 2 ∣ k := Nat.dvd_of_mod_eq_zero hk_even
            have h2n : 2 ∣ n := h2.trans hdvd
            omega
          · exact isPrimeSmallGo_sound n hodd fuel (d + 2) (by omega) (by omega) h k (by omega) hk2 hdvd

private lemma isPrimeSmall_sound {n : ℕ} (h : isPrimeSmall n = true) : n.Prime := by
  unfold isPrimeSmall at h
  by_cases hlt : Nat.blt n 2 = true
  · rw [if_pos hlt] at h; cases h
  · rw [if_neg hlt] at h
    by_cases h2 : Nat.beq n 2 = true
    · have : n = 2 := Nat.beq_eq.mp h2
      subst this; exact Nat.prime_two
    · rw [if_neg h2] at h
      by_cases hev : Nat.beq (n % 2) 0 = true
      · rw [if_pos hev] at h; cases h
      · rw [if_neg hev] at h
        have hn3 : 3 ≤ n := by
          have : ¬ n < 2 := fun hc => hlt (Nat.blt_eq.mpr hc)
          have : n ≠ 2 := fun hc => h2 (Nat.beq_eq.mpr hc)
          omega
        have hodd : n % 2 = 1 := by
          have : n % 2 ≠ 0 := fun hc => hev (Nat.beq_eq.mpr hc)
          omega
        rw [Nat.prime_def]
        refine ⟨by omega, fun d hd => ?_⟩
        by_contra hne
        push Not at hne
        rcases hne with ⟨hd1, hdn⟩
        have hd2 : 2 ≤ d := by
          have hd0 : d ≠ 0 := fun hz => by subst hz; simp at hd; omega
          omega
        obtain ⟨m, hm⟩ := hd
        have hm2 : 2 ≤ m := by
          by_contra hm1
          have : m = 0 ∨ m = 1 := by omega
          rcases this with rfl | rfl <;> omega
        set k := min d m
        have hk2 : 2 ≤ k := le_min hd2 hm2
        have hkdvd : k ∣ n := by
          rcases min_cases d m with ⟨heq, _⟩ | ⟨heq, _⟩
          · dsimp only [k]; rw [heq]; exact ⟨m, hm⟩
          · dsimp only [k]; rw [heq]; exact ⟨d, by linarith⟩
        have hksq : k * k ≤ n := by
          have : k * k ≤ d * m := Nat.mul_le_mul (min_le_left d m) (min_le_right d m)
          omega
        have hkodd : k % 2 = 1 := by
          by_contra hk_ev
          have h2k : 2 ∣ k := Nat.dvd_of_mod_eq_zero (by omega)
          have h2n : 2 ∣ n := h2k.trans hkdvd
          omega
        exact isPrimeSmallGo_sound n hodd 100 3 (by decide) (by decide) h k (by omega) hksq hkdvd

private def stripFactor (r : ℕ) : ℕ → ℕ → ℕ
  | 0, n => n
  | fuel + 1, n =>
    if Nat.beq (n % r) 0 then stripFactor r fuel (n / r) else n

private def stripAll : List ℕ → ℕ → ℕ
  | [], n => n
  | r :: rest, n => stripAll rest (stripFactor r 10 n)

private def allPrimeSmall : List ℕ → Bool
  | [] => true
  | r :: rest => isPrimeSmall r && allPrimeSmall rest

private lemma stripFactor_dvd (r : ℕ) (hr : 1 ≤ r) :
    ∀ fuel n : ℕ, n ∣ r ^ fuel * stripFactor r fuel n
  | 0, n => by simp [stripFactor]
  | fuel + 1, n => by
    unfold stripFactor
    split_ifs with h0
    · have hdiv : r ∣ n := Nat.dvd_of_mod_eq_zero (Nat.beq_eq.mp h0)
      have ih := stripFactor_dvd r hr fuel (n / r)
      have hmul : r * (n / r) = n := Nat.mul_div_cancel' hdiv
      calc n = r * (n / r) := hmul.symm
        _ ∣ r * (r ^ fuel * stripFactor r fuel (n / r)) := Nat.mul_dvd_mul_left r ih
        _ = r ^ (fuel + 1) * stripFactor r fuel (n / r) := by rw [pow_succ', mul_assoc]
    · exact dvd_mul_of_dvd_right (dvd_refl n) _

private lemma prime_dvd_of_stripAll_eq_one :
    ∀ (pfs : List ℕ) (n r : ℕ), (∀ p ∈ pfs, Nat.Prime p) →
      r.Prime → r ∣ n → stripAll pfs n = 1 → r ∈ pfs := by
  intro pfs
  induction pfs with
  | nil =>
    intro n r _ hr hdvd h1
    simp only [stripAll] at h1
    subst h1
    exact (hr.not_dvd_one hdvd).elim
  | cons p rest ih =>
    intro n r hp hr hdvd h1
    simp only [stripAll] at h1
    have hp_prime : p.Prime := hp p (by simp)
    have hsf := stripFactor_dvd p hp_prime.one_le 10 n
    have hr_mul : r ∣ p ^ 10 * stripFactor p 10 n := hdvd.trans hsf
    rcases hr.dvd_mul.mp hr_mul with hpow | hrem
    · have hrp : r ∣ p := hr.dvd_of_dvd_pow hpow
      have heq : r = p := ((hp_prime.dvd_iff_eq hr.ne_one).mp hrp).symm
      subst heq; simp
    · exact List.mem_cons_of_mem p (ih (stripFactor p 10 n) r (fun x hx => hp x (by simp [hx])) hr hrem h1)

/-! ### Part 7: Frobenius Power Chain & Complete Per-`n` Verifier -/

private def isqrtGo (n : ℕ) : ℕ → ℕ → ℕ
  | 0, k => k
  | f + 1, k => if Nat.ble n (k * k) then k else isqrtGo n f (k + 1)

private def buildFrobGo (c : MulCtx) (s lim : ℕ) : ℕ → ℕ → ℕ → List ℕ → Option (List ℕ)
  | 0, _, _, acc => some acc.reverse
  | k + 1, m, cur, acc =>
    if Nat.blt lim (2 * m) then some (cur :: acc).reverse
    else
      match compMod c s cur cur with
      | none => none
      | some nxt => buildFrobGo c s lim k (2 * m) nxt (cur :: acc)

private lemma buildFrobGo_sound {c : MulCtx} {f : (ZMod c.q)[X]} (hc : CtxValid c f)
    [Fact c.q.Prime] {s lim : ℕ} (hs1 : 1 ≤ s) (hs25 : s ≤ 25) :
    ∀ k cur acc res,
      Valid c.q c.n cur →
      f ∣ decode c.q c.n cur - X ^ (c.q ^ (2 ^ acc.length)) →
      (∀ i (hi : i < acc.length),
        Valid c.q c.n (acc.reverse[i]'(by simpa using hi)) ∧
        f ∣ decode c.q c.n (acc.reverse[i]'(by simpa using hi)) - X ^ (c.q ^ (2 ^ i))) →
      buildFrobGo c s lim k (2 ^ acc.length) cur acc = some res →
      (lim < 2 ^ (acc.length + k) → lim < 2 ^ res.length) ∧
      ∀ i (hi : i < res.length),
        Valid c.q c.n (res[i]'hi) ∧
        f ∣ decode c.q c.n (res[i]'hi) - X ^ (c.q ^ (2 ^ i))
  | 0, cur, acc, res, _, _, hacc, hEq => by
    simp only [buildFrobGo, Option.some.injEq] at hEq
    subst hEq
    refine ⟨by simp, fun i hi => hacc i (by simpa using hi)⟩
  | k + 1, cur, acc, res, hcurV, hcurD, hacc, hEq => by
    unfold buildFrobGo at hEq
    split_ifs at hEq with hstop
    · simp only [Option.some.injEq] at hEq
      subst hEq
      have hlt : lim < 2 * 2 ^ acc.length := Nat.blt_eq.mp hstop
      refine ⟨fun _ => by
        simp only [List.length_reverse, List.length_cons, pow_succ']
        exact hlt, fun i hi => ?_⟩
      simp only [List.reverse_cons]
      by_cases hlti : i < acc.length
      · have hget : (acc.reverse ++ [cur])[i]'(by simp; simp at hi; omega) =
            acc.reverse[i]'(by simpa using hlti) := List.getElem_append_left (by simpa using hlti)
        rw [hget]; exact hacc i hlti
      · have heqi : i = acc.length := by simp at hi; omega
        subst heqi
        have hget : (acc.reverse ++ [cur])[acc.length]'(by simp) = cur := by
          simp [List.getElem_append_right]
        rw [hget]; exact ⟨hcurV, hcurD⟩
    · cases hcm : compMod c s cur cur with
      | none => rw [hcm] at hEq; cases hEq
      | some nxt =>
        rw [hcm] at hEq
        have hcms := compMod_sound hc hs1 hs25 hcurV hcurV hcm
        have hnxtD : f ∣ decode c.q c.n nxt - X ^ (c.q ^ (2 ^ (cur :: acc).length)) := by
          have hfrob := frob_comp_mod hcurD hcurD
          have hexp : 2 ^ acc.length + 2 ^ acc.length = 2 ^ (cur :: acc).length := by
            simp [pow_succ]; ring
          rw [hexp] at hfrob
          exact dvd_sub_trans hcms.2 hfrob
        have hacc' : ∀ i (hi : i < (cur :: acc).length),
            Valid c.q c.n ((cur :: acc).reverse[i]'(by simpa using hi)) ∧
            f ∣ decode c.q c.n ((cur :: acc).reverse[i]'(by simpa using hi)) - X ^ (c.q ^ (2 ^ i)) := by
          intro i hi
          simp only [List.reverse_cons]
          by_cases hlti : i < acc.length
          · have hget : (acc.reverse ++ [cur])[i]'(by simp; simp at hi; omega) =
                acc.reverse[i]'(by simpa using hlti) := List.getElem_append_left (by simpa using hlti)
            rw [hget]; exact hacc i hlti
          · have heqi : i = acc.length := by simp at hi; omega
            subst heqi
            have hget : (acc.reverse ++ [cur])[acc.length]'(by simp) = cur := by
              simp [List.getElem_append_right]
            rw [hget]; exact ⟨hcurV, hcurD⟩
        have hpow2 : 2 * 2 ^ acc.length = 2 ^ (cur :: acc).length := by
          simp [pow_succ']
        rw [hpow2] at hEq
        have hrec := buildFrobGo_sound hc hs1 hs25 k nxt (cur :: acc) res hcms.1 hnxtD hacc' hEq
        simpa only [List.length_cons, show acc.length + 1 + k = acc.length + (k + 1) by omega] using hrec

private def frobPowGo (c : MulCtx) (s : ℕ) : ℕ → List ℕ → ℕ → Bool → Option ℕ
  | _, [], res, _ => some res
  | e, fk :: rest, res, first =>
    if Nat.beq e 0 then some res
    else if Nat.beq (e % 2) 1 then
      match (if first then some fk else compMod c s res fk) with
      | none => none
      | some res' => frobPowGo c s (e / 2) rest res' false
    else frobPowGo c s (e / 2) rest res first

private lemma frobPowGo_sound {c : MulCtx} {f : (ZMod c.q)[X]} (hc : CtxValid c f)
    [Fact c.q.Prime] {s : ℕ} (hs1 : 1 ≤ s) (hs25 : s ≤ 25) :
    ∀ fs e res first k accExp R,
      e < 2 ^ fs.length →
      (first = true → accExp = 0) →
      Valid c.q c.n res →
      f ∣ decode c.q c.n res - X ^ (c.q ^ accExp) →
      (∀ i (hi : i < fs.length),
        Valid c.q c.n (fs[i]'hi) ∧
        f ∣ decode c.q c.n (fs[i]'hi) - X ^ (c.q ^ (2 ^ (i + k)))) →
      frobPowGo c s e fs res first = some R →
      Valid c.q c.n R ∧ f ∣ decode c.q c.n R - X ^ (c.q ^ (accExp + e * 2 ^ k))
  | [], e, res, _, k, accExp, R, he, _, hresV, hresD, _, hEq => by
    have he0 : e = 0 := by simp at he; omega
    subst he0
    simp only [frobPowGo, Option.some.injEq] at hEq
    subst hEq
    simpa using ⟨hresV, hresD⟩
  | fk :: rest, e, res, first, k, accExp, R, he, hfirst, hresV, hresD, hfs, hEq => by
    unfold frobPowGo at hEq
    by_cases h0 : Nat.beq e 0 = true
    · rw [if_pos h0] at hEq
      simp only [Option.some.injEq] at hEq
      subst hEq
      have he0 : e = 0 := Nat.beq_eq.mp h0
      subst he0
      simpa using ⟨hresV, hresD⟩
    · rw [if_neg h0] at hEq
      have he2 : e / 2 < 2 ^ rest.length := by
        simp only [List.length_cons, pow_succ] at he; omega
      have hfs' : ∀ i (hi : i < rest.length),
          Valid c.q c.n (rest[i]'hi) ∧
          f ∣ decode c.q c.n (rest[i]'hi) - X ^ (c.q ^ (2 ^ (i + (k + 1)))) := by
        intro i hi
        have h := hfs (i + 1) (by simp; omega)
        simpa only [List.getElem_cons_succ, show i + 1 + k = i + (k + 1) by omega] using h
      by_cases hodd : Nat.beq (e % 2) 1 = true
      · rw [if_pos hodd] at hEq
        have hfk := hfs 0 (by simp)
        simp only [zero_add] at hfk
        have hstep : ∃ res', (if first = true then some fk else compMod c s res fk) = some res' ∧
            Valid c.q c.n res' ∧ f ∣ decode c.q c.n res' - X ^ (c.q ^ (accExp + 2 ^ k)) := by
          cases first
          · simp only [Bool.false_eq_true, ↓reduceIte] at hEq ⊢
            cases hcm : compMod c s res fk with
            | none => rw [hcm] at hEq; cases hEq
            | some res' =>
              have hcms := compMod_sound hc hs1 hs25 hresV hfk.1 hcm
              exact ⟨res', rfl, hcms.1, dvd_sub_trans hcms.2 (frob_comp_mod hresD hfk.2)⟩
          · simp only [↓reduceIte]
            have ha0 := hfirst rfl
            subst ha0
            exact ⟨fk, rfl, hfk.1, by simpa using hfk.2⟩
        obtain ⟨res', hres'_eq, hres'V, hres'D⟩ := hstep
        rw [hres'_eq] at hEq
        dsimp only at hEq
        have hrec := frobPowGo_sound hc hs1 hs25 rest (e / 2) res' false (k + 1)
          (accExp + 2 ^ k) R he2 (fun h => by cases h) hres'V hres'D hfs' hEq
        have he1 : e % 2 = 1 := Nat.beq_eq.mp hodd
        have hexp : accExp + 2 ^ k + (e / 2) * 2 ^ (k + 1) = accExp + e * 2 ^ k := by
          have hdm : 2 * (e / 2) + e % 2 = e := Nat.div_add_mod e 2
          rw [pow_succ']
          calc accExp + 2 ^ k + (e / 2) * (2 * 2 ^ k) = accExp + (2 * (e / 2) + 1) * 2 ^ k := by ring
            _ = accExp + e * 2 ^ k := by rw [← he1, hdm]
        rwa [hexp] at hrec
      · rw [if_neg hodd] at hEq
        have hrec := frobPowGo_sound hc hs1 hs25 rest (e / 2) res first (k + 1)
          accExp R he2 hfirst hresV hresD hfs' hEq
        have he0' : e % 2 = 0 := by
          have : e % 2 ≠ 1 := fun h1 => hodd (Nat.beq_eq.mpr h1)
          omega
        have hexp : accExp + (e / 2) * 2 ^ (k + 1) = accExp + e * 2 ^ k := by
          have hdm : 2 * (e / 2) + e % 2 = e := Nat.div_add_mod e 2
          rw [pow_succ']
          calc accExp + (e / 2) * (2 * 2 ^ k) = accExp + (2 * (e / 2) + 0) * 2 ^ k := by ring
            _ = accExp + e * 2 ^ k := by rw [← he0', hdm]
        rwa [hexp] at hrec

private def checkCoprimeDiff (c : MulCtx) (fP hr : ℕ) : Bool :=
  let diff := swarN c (hr + ((c.q - 1) <<< 80))
  if Nat.beq diff 0 then false
  else
    let dd := findDegGo c.mask80 (c.n - 1) diff
    gcdGo c (3 * c.n) fP c.n diff dd

private lemma checkCoprimeDiff_sound {c : MulCtx} {f : (ZMod c.q)[X]} (hc : CtxValid c f)
    [Fact c.q.Prime] {fP hr e : ℕ}
    (hfP_V : Valid c.q (c.n + 1) fP) (hfP_D : decode c.q (c.n + 1) fP = f)
    (hhr_V : Valid c.q c.n hr) (hhr_D : f ∣ decode c.q c.n hr - X ^ (c.q ^ e))
    (hres : checkCoprimeDiff c fP hr = true) :
    IsCoprime f (X ^ (c.q ^ e) - X) := by
  unfold checkCoprimeDiff at hres
  dsimp only at hres
  have hq0 : 0 < c.q := by have := hc.hq2; omega
  have hq80 : c.q ≤ 2 ^ 80 := le_of_lt (lt_trans hc.hq14 (Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide : 14 < 80)))
  have hqm1_lt80 : c.q - 1 < 2 ^ 80 := lt_of_lt_of_le (by omega) hq80
  have h1V : Valid c.q 1 (c.q - 1) := by
    refine ⟨by simpa using hqm1_lt80, fun i hi => ?_⟩
    have hi0 : i = 0 := by omega
    subst hi0
    rw [lane80_eq_div]; simp [Nat.mod_eq_of_lt hqm1_lt80]; omega
  have hqm1_V : Valid c.q c.n ((c.q - 1) <<< 80) := by
    have hsh := (valid_shiftLeft (s := 1) hq80 hq0 h1V).1
    exact valid_weaken_len (by have := hc.hn2; omega) hq0 hsh
  have hqm1_D : decode c.q c.n ((c.q - 1) <<< 80) = -X := by
    have hsh := (valid_shiftLeft (s := 1) hq80 hq0 h1V).1
    have hsd := decode_shiftLeft (q := c.q) (s := 1) hq80 hq0 h1V
    rw [decode_weaken_len (by have := hc.hn2; omega) hsh.1, hsd]
    have hd1 : decode c.q 1 (c.q - 1) = C ((c.q - 1 : ℕ) : ZMod c.q) := by
      unfold decode
      rw [Finset.sum_range_one, lane80_eq_div, mul_zero, pow_zero, Nat.div_one, Nat.mod_eq_of_lt hqm1_lt80, pow_zero, mul_one]
    rw [hd1, pow_one, Nat.cast_sub (by omega : 1 ≤ c.q), ZMod.natCast_self, Nat.cast_one, zero_sub, map_neg, map_one]
    ring
  have hq2_39 : c.q + c.q ≤ 2 ^ 39 := by have := hc.hq14; omega
  have hq2_80 : c.q + c.q ≤ 2 ^ 80 := le_trans hq2_39 (Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 39 ≤ 80))
  have hadd_V := (valid_add hq2_80 hhr_V hqm1_V).1
  have hadd_D := decode_add (q := c.q) hq2_80 hhr_V hqm1_V
  set diff := swarN c (hr + ((c.q - 1) <<< 80))
  have hdiff_V : Valid c.q c.n diff := by
    simpa [diff, swarN, hc.hmu, hc.hm40N, hc.hsmN, hc.hbiN] using
      (swarMod_sound hc.hq2 (lt_trans hc.hq14 (by decide : 2 ^ 14 < 2 ^ 15)) hq2_39 hadd_V).1
  have hdiff_D : decode c.q c.n diff = decode c.q c.n hr - X := by
    have hd := decode_swarMod hc.hq2 (lt_trans hc.hq14 (by decide : 2 ^ 14 < 2 ^ 15)) hq2_39 hadd_V
    have hd' : decode c.q c.n diff = decode c.q c.n (hr + ((c.q - 1) <<< 80)) := by
      simpa [diff, swarN, hc.hmu, hc.hm40N, hc.hsmN, hc.hbiN] using hd
    rw [hd', hadd_D, hqm1_D]; ring
  by_cases h0 : Nat.beq diff 0 = true
  · rw [if_pos h0] at hres; cases hres
  · rw [if_neg h0] at hres
    have hdiff_V1 : Valid c.q (c.n + 1) diff := valid_weaken_len (by omega) hq0 hdiff_V
    have hcop := gcdGo_sound hc (3 * c.n) fP c.n diff (findDegGo c.mask80 (c.n - 1) diff)
      hfP_V hdiff_V1 hres
    rw [hfP_D, decode_weaken_len (by omega : c.n ≤ c.n + 1) hdiff_V.1, hdiff_D] at hcop
    rcases hhr_D with ⟨w, hw⟩
    rcases hcop with ⟨u, v, huv⟩
    refine ⟨u + v * w, v, ?_⟩
    have hsub : decode c.q c.n hr - X = (X ^ (c.q ^ e) - X) + f * w := by linear_combination hw
    rw [hsub] at huv
    linear_combination huv

private def checkAllR (c : MulCtx) (s fP X xq : ℕ) (frobs : List ℕ) : List ℕ → Bool
  | [] => true
  | r :: rest =>
    if Nat.beq r c.n then
      if checkCoprimeDiff c fP xq then checkAllR c s fP X xq frobs rest else false
    else
      match frobPowGo c s (c.n / r) frobs X true with
      | none => false
      | some hr =>
        if checkCoprimeDiff c fP hr then checkAllR c s fP X xq frobs rest else false

private lemma checkAllR_sound {c : MulCtx} {f : (ZMod c.q)[X]} (hc : CtxValid c f)
    [Fact c.q.Prime] {s fP xq : ℕ} {frobs : List ℕ}
    (hs1 : 1 ≤ s) (hs25 : s ≤ 25)
    (hfP_V : Valid c.q (c.n + 1) fP) (hfP_D : decode c.q (c.n + 1) fP = f)
    (hxq_V : Valid c.q c.n xq) (hxq_D : f ∣ decode c.q c.n xq - X ^ c.q)
    (hX_V : Valid c.q c.n (2 ^ 80)) (hX_D : decode c.q c.n (2 ^ 80) = X)
    (hfrobs : ∀ i (hi : i < frobs.length),
      Valid c.q c.n (frobs[i]'hi) ∧ f ∣ decode c.q c.n (frobs[i]'hi) - X ^ (c.q ^ (2 ^ i))) :
    ∀ rs : List ℕ,
      (∀ r ∈ rs, r ≠ c.n → c.n / r < 2 ^ frobs.length) →
      checkAllR c s fP (2 ^ 80) xq frobs rs = true →
      ∀ r ∈ rs, IsCoprime f (X ^ (c.q ^ (c.n / r)) - X)
  | [], _, _, _, hr => by simp at hr
  | r :: rest, hlim, hres, r', hr' => by
    unfold checkAllR at hres
    simp only [List.mem_cons] at hr'
    by_cases hrn : Nat.beq r c.n = true
    · rw [if_pos hrn] at hres
      by_cases hcop1 : checkCoprimeDiff c fP xq = true
      · rw [if_pos hcop1] at hres
        rcases hr' with hrr | hr_rest
        · subst hrr
          have heq : r' = c.n := Nat.beq_eq.mp hrn
          rw [heq, Nat.div_self (by have := hc.hn2; omega)]
          exact checkCoprimeDiff_sound hc hfP_V hfP_D hxq_V (by simpa using hxq_D) hcop1
        · exact checkAllR_sound hc hs1 hs25 hfP_V hfP_D hxq_V hxq_D hX_V hX_D hfrobs rest
            (fun x hx => hlim x (by simp [hx])) hres r' hr_rest
      · rw [if_neg hcop1] at hres; cases hres
    · rw [if_neg hrn] at hres
      cases hfp : frobPowGo c s (c.n / r) frobs (2 ^ 80) true with
      | none => rw [hfp] at hres; cases hres
      | some hr =>
        rw [hfp] at hres; dsimp only at hres
        by_cases hcop2 : checkCoprimeDiff c fP hr = true
        · rw [if_pos hcop2] at hres
          rcases hr' with hrr | hr_rest
          · subst hrr
            have hne : r' ≠ c.n := fun he => hrn (Nat.beq_eq.mpr he)
            have hfps := frobPowGo_sound hc hs1 hs25 frobs (c.n / r') (2 ^ 80) true 0 0 hr
              (hlim r' (by simp) hne) (fun _ => rfl) hX_V (by rw [hX_D]; simp)
              (by simpa using hfrobs) hfp
            simp only [zero_add, pow_zero, mul_one] at hfps
            exact checkCoprimeDiff_sound hc hfP_V hfP_D hfps.1 hfps.2 hcop2
          · exact checkAllR_sound hc hs1 hs25 hfP_V hfP_D hxq_V hxq_D hX_V hX_D hfrobs rest
              (fun x hx => hlim x (by simp [hx])) hres r' hr_rest
        · rw [if_neg hcop2] at hres; cases hres

private def checkOne (n q : ℕ) (pfs : List ℕ) : Bool :=
  if !(Nat.ble 2 n && Nat.ble n 400 && Nat.ble 2 q && Nat.blt q (pow2 14) &&
      Nat.blt q (n * n) && isPrimeSmall q && allPrimeSmall pfs &&
      Nat.beq (stripAll pfs n) 1) then false
  else
    let (fP, negFP) := packPoly n q
    let finvRaw := computeFinv fP n q
    let pow80 := pow2 80
    let pow40 := pow2 40
    let signBit := pow2 79
    let mu := pow40 / q
    let onesN := (pow2 (80 * n) - 1) / (pow80 - 1)
    let ones2N := (pow2 (80 * (2 * n)) - 1) / (pow80 - 1)
    let onesN1 := (pow2 (80 * (n + 1)) - 1) / (pow80 - 1)
    let mask39N := onesN * (pow2 39 - 1)
    let finv := swarMod q mu (onesN * (pow40 - 1)) (onesN * signBit) (onesN * (signBit - q))
      (Nat.land finvRaw mask39N)
    let c : MulCtx := ⟨n, 80 * n, 80 * (n - 1), q, mu,
      onesN * (pow40 - 1), onesN * signBit, onesN * (signBit - q),
      ones2N * (pow40 - 1), ones2N * signBit, ones2N * (signBit - q),
      onesN1 * (pow40 - 1), onesN1 * signBit, onesN1 * (signBit - q),
      negFP, finv, pow2 (80 * n), pow80 - 1, mask39N⟩
    let s := isqrtGo n 25 1
    if !(Nat.ble 1 s && Nat.ble s 25) then false
    else
      let X := pow80
      match powModGo c 20 X q 1 with
      | none => false
      | some xq =>
        match pfs with
        | 2 :: rest =>
          let half := n / 2
          if !(Nat.beq (2 * half) n) then false
          else
            match buildFrobGo c s half 10 1 xq [] with
            | none => false
            | some frobs =>
              match frobPowGo c s half frobs X true with
              | none => false
              | some hHalf =>
                if !checkCoprimeDiff c fP hHalf then false
                else
                  match compMod c s hHalf hHalf with
                  | none => false
                  | some hn =>
                    if Nat.beq hn X then checkAllR c s fP X xq frobs rest else false
        | _ =>
          match buildFrobGo c s n 10 1 xq [] with
          | none => false
          | some frobs =>
            match frobPowGo c s n frobs X true with
            | none => false
            | some hn =>
              if Nat.beq hn X then checkAllR c s fP X xq frobs pfs else false

private lemma allPrimeSmall_sound : ∀ pfs : List ℕ, allPrimeSmall pfs = true → ∀ r ∈ pfs, r.Prime
  | [], _, _, hr => by simp at hr
  | p :: rest, h, r, hr => by
    simp only [allPrimeSmall, Bool.and_eq_true] at h
    simp only [List.mem_cons] at hr
    rcases hr with rfl | hrest
    · exact isPrimeSmall_sound h.1
    · exact allPrimeSmall_sound rest h.2 r hrest

private lemma checkOne_sound {n q : ℕ} {pfs : List ℕ} (h : checkOne n q pfs = true) :
    q.Prime ∧ q < n ^ 2 ∧
    Irreducible (∑ k ∈ Finset.range (n + 1), C (OMA.S_oeis_a224418.p k : ZMod q) * X ^ (n - k)) := by
  unfold checkOne at h
  by_cases hpre : (!(Nat.ble 2 n && Nat.ble n 400 && Nat.ble 2 q && Nat.blt q (pow2 14) &&
      Nat.blt q (n * n) && isPrimeSmall q && allPrimeSmall pfs &&
      Nat.beq (stripAll pfs n) 1)) = true
  · rw [if_pos hpre] at h; cases h
  · rw [if_neg hpre] at h
    simp only [Bool.not_eq_true', Bool.and_eq_false_iff, not_or, Bool.not_eq_false,
      Nat.ble_eq, Nat.blt_eq, Nat.beq_eq] at hpre
    -- Extract all preconditions cleanly
    have hpre' : 2 ≤ n ∧ n ≤ 400 ∧ 2 ≤ q ∧ q < 2 ^ 14 ∧ q < n * n ∧
        isPrimeSmall q = true ∧ allPrimeSmall pfs = true ∧ stripAll pfs n = 1 := by
      have hp14 : pow2 14 = 2 ^ 14 := pow2_eq 14 (by decide)
      rw [hp14] at hpre
      rcases hpre with ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩
      exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    rcases hpre' with ⟨hn2, hn400, hq2, hq14, hqn2, hqPrimeB, hpfsPrimeB, hstrip⟩
    have hqPrime : q.Prime := isPrimeSmall_sound hqPrimeB
    haveI : Fact q.Prime := ⟨hqPrime⟩
    have hpfsPrime : ∀ r ∈ pfs, r.Prime := allPrimeSmall_sound pfs hpfsPrimeB
    have hpack := packPoly_sound hn400 hq2 (lt_trans hq14 (by decide))
    set f : (ZMod q)[X] := ∑ k ∈ Finset.range (n + 1), C (OMA.S_oeis_a224418.p k : ZMod q) * X ^ (n - k)
    dsimp only at h
    set fP := (packPoly n q).1
    set negFP := (packPoly n q).2
    have hpow80 : pow2 80 = 2 ^ 80 := pow2_eq 80 (by decide)
    have hpow40 : pow2 40 = 2 ^ 40 := pow2_eq 40 (by decide)
    have hpow79 : pow2 79 = 2 ^ 79 := pow2_eq 79 (by decide)
    have hpow39 : pow2 39 = 2 ^ 39 := pow2_eq 39 (by decide)
    have hpowN : pow2 (80 * n) = 2 ^ (80 * n) := pow2_eq _ (by omega)
    have hpow2N : pow2 (80 * (2 * n)) = 2 ^ (80 * (2 * n)) := pow2_eq _ (by omega)
    have hpowN1 : pow2 (80 * (n + 1)) = 2 ^ (80 * (n + 1)) := pow2_eq _ (by omega)
    -- Prove finv is Valid q n
    set onesN := (pow2 (80 * n) - 1) / (pow2 80 - 1)
    set mask39N := onesN * (pow2 39 - 1)
    have hmask39N_eq : mask39N = ((2 ^ (80 * n) - 1) / (2 ^ 80 - 1)) * (2 ^ 39 - 1) := by
      simp [mask39N, onesN, hpowN, hpow80, hpow39]
    have hfinvMask : Valid (2 ^ 39) n (Nat.land (computeFinv fP n q) mask39N) := by
      rw [hmask39N_eq]
      -- Masking with mask39N clears all bits >= 80*n too!
      have hmask_lt : ((2 ^ (80 * n) - 1) / (2 ^ 80 - 1)) * (2 ^ 39 - 1) < 2 ^ (80 * n) := by
        rw [ones_mul_eq_sum]
        exact sum_lt_pow_of_lt 80 (fun _ => 2 ^ 39 - 1) n (fun _ _ => by decide)
      set m39 := ((2 ^ (80 * n) - 1) / (2 ^ 80 - 1)) * (2 ^ 39 - 1)
      have heq : Nat.land (computeFinv fP n q) m39 =
          Nat.land (computeFinv fP n q % 2 ^ (80 * n)) m39 := by
        apply Nat.eq_of_testBit_eq
        intro k
        change (computeFinv fP n q &&& m39).testBit k = ((computeFinv fP n q % 2 ^ (80 * n)) &&& m39).testBit k
        rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_mod_two_pow]
        by_cases hk : k < 80 * n
        · simp [hk]
        · have hfalse : m39.testBit k = false :=
            Nat.testBit_lt_two_pow (lt_of_lt_of_le hmask_lt (Nat.pow_le_pow_right (by decide) (by omega)))
          simp [hfalse]
      rw [heq]
      exact valid_land_low (Nat.mod_lt _ (by positivity))
    set finv := swarMod q (pow2 40 / q) (onesN * (pow2 40 - 1)) (onesN * pow2 79)
      (onesN * (pow2 79 - q)) (Nat.land (computeFinv fP n q) mask39N)
    have hfinvV : Valid q n finv := by
      simpa [finv, onesN, hpowN, hpow80, hpow40, hpow79] using
        (swarMod_sound hq2 (lt_trans hq14 (by decide)) (le_refl (2 ^ 39)) hfinvMask).1
    set c : MulCtx := ⟨n, 80 * n, 80 * (n - 1), q, pow2 40 / q,
      onesN * (pow2 40 - 1), onesN * pow2 79, onesN * (pow2 79 - q),
      ((pow2 (80 * (2 * n)) - 1) / (pow2 80 - 1)) * (pow2 40 - 1),
      ((pow2 (80 * (2 * n)) - 1) / (pow2 80 - 1)) * pow2 79,
      ((pow2 (80 * (2 * n)) - 1) / (pow2 80 - 1)) * (pow2 79 - q),
      ((pow2 (80 * (n + 1)) - 1) / (pow2 80 - 1)) * (pow2 40 - 1),
      ((pow2 (80 * (n + 1)) - 1) / (pow2 80 - 1)) * pow2 79,
      ((pow2 (80 * (n + 1)) - 1) / (pow2 80 - 1)) * (pow2 79 - q),
      negFP, finv, pow2 (80 * n), pow2 80 - 1, mask39N⟩
    have hc : CtxValid c f :=
      ⟨hn2, hn400, hq2, hq14, rfl, rfl, by simp [c, hpow40],
        by simp [c, onesN, hpowN, hpow80, hpow40], by simp [c, onesN, hpowN, hpow80, hpow79],
        by simp [c, onesN, hpowN, hpow80, hpow79],
        by simp [c, hpow2N, hpow80, hpow40], by simp [c, hpow2N, hpow80, hpow79],
        by simp [c, hpow2N, hpow80, hpow79],
        by simp [c, hpowN1, hpow80, hpow40], by simp [c, hpowN1, hpow80, hpow79],
        by simp [c, hpowN1, hpow80, hpow79],
        hpack.2.1, hpack.2.2.2.1, hfinvV, hpowN, by simp [c, hpow80], hmask39N_eq⟩
    set s := isqrtGo n 25 1
    by_cases hsbad : (!(Nat.ble 1 s && Nat.ble s 25)) = true
    · rw [if_pos hsbad] at h; cases h
    · rw [if_neg hsbad] at h
      simp only [Bool.not_eq_true', Bool.and_eq_false_iff, not_or, Bool.not_eq_false, Nat.ble_eq] at hsbad
      rcases hsbad with ⟨hs1, hs25⟩
      have hX_V : Valid q n (2 ^ 80) := by
        refine ⟨Nat.pow_lt_pow_right (by decide) (by omega), fun i _ => ?_⟩
        rcases i with _ | _ | i
        · rw [lane80_eq_div]; simp; omega
        · rw [lane80_eq_div]; simp; exact hq2
        · rw [lane80_eq_div, Nat.div_eq_of_lt (Nat.pow_lt_pow_right (by decide) (by omega))]
          simp; omega
      have hX_D : decode q n (2 ^ 80) = X := by
        unfold decode
        rw [Finset.sum_eq_single 1]
        · rw [lane80_eq_div]; simp
        · intro i _ hi
          rcases i with _ | _ | i
          · rw [lane80_eq_div]; simp
          · exact (hi rfl).elim
          · rw [lane80_eq_div, Nat.div_eq_of_lt (Nat.pow_lt_pow_right (by decide) (by omega))]; simp
        · intro h1; simp only [Finset.mem_range] at h1; omega
      have h1V : Valid q n 1 := by
        refine ⟨lt_of_lt_of_le (by decide : 1 < 2 ^ 80) (Nat.pow_le_pow_right (by decide) (by omega)),
          fun i _ => ?_⟩
        cases i with
        | zero => rw [lane80_eq_div]; simp; exact hq2
        | succ i =>
          rw [lane80_eq_div, Nat.div_eq_of_lt (lt_of_lt_of_le (by decide : 1 < 2 ^ 80)
            (Nat.pow_le_pow_right (by decide) (by omega)))]
          simp; omega
      have h1D : decode q n 1 = 1 := by
        unfold decode
        rw [Finset.sum_eq_single 0]
        · rw [lane80_eq_div]; simp
        · intro i _ hi
          rw [lane80_eq_div, Nat.div_eq_of_lt (lt_of_lt_of_le (by decide : 1 < 2 ^ 80)
            (Nat.pow_le_pow_right (by decide) (by omega)))]
          simp
        · intro h0; simp only [Finset.mem_range] at h0; omega
      have hmain_goals : f ∣ X ^ (q ^ n) - X ∧ ∀ r ∈ pfs, IsCoprime f (X ^ (q ^ (n / r)) - X) := by
        change (match powModGo c 20 (pow2 80) q 1 with | none => false | some xq => _) = true at h
        rw [hpow80] at h
        cases hxq : powModGo c 20 (2 ^ 80) q 1 with
        | none => rw [hxq] at h; cases h
        | some xq =>
          rw [hxq] at h
          dsimp only at h
          have hxqs := powModGo_sound (base := (X : (ZMod q)[X])) hc 20 (2 ^ 80) q 1 0 1 xq
            (lt_trans hq14 (by decide)) hX_V h1V (by change f ∣ decode q n 1 - X ^ 0; rw [h1D]; simp) (by change f ∣ decode q n (2 ^ 80) - X ^ 1; rw [hX_D]; simp) hxq
          simp only [zero_add, mul_one] at hxqs
          cases hpfs_eq : pfs with
          | nil =>
            rw [hpfs_eq] at hstrip; simp [stripAll] at hstrip; omega
          | cons r0 rest =>
            rw [hpfs_eq] at h
            by_cases hr0 : r0 = 2
            · subst hr0
              change (if (!(Nat.beq (2 * (n / 2)) n)) = true then false else _) = true at h
              by_cases heven : (!(Nat.beq (2 * (n / 2)) n)) = true
              · rw [if_pos heven] at h; cases h
              · rw [if_neg heven] at h
                have heven' : 2 * (n / 2) = n := by
                  simp only [Bool.not_eq_true', Bool.not_eq_false, Nat.beq_eq] at heven; exact heven
                cases hbf : buildFrobGo c s (n / 2) 10 1 xq [] with
                | none => rw [hbf] at h; cases h
                | some frobs =>
                  rw [hbf] at h; dsimp only at h
                  have hbfs := buildFrobGo_sound hc hs1 hs25 10 xq [] frobs hxqs.1
                    (by simpa using hxqs.2) (fun _ hi => by simp at hi) hbf
                  have hlim_half : n / 2 < 2 ^ frobs.length := hbfs.1 (by simp; omega)
                  cases hfp : frobPowGo c s (n / 2) frobs (2 ^ 80) true with
                  | none => rw [hfp] at h; cases h
                  | some hHalf =>
                    rw [hfp] at h; dsimp only at h
                    have hfps := frobPowGo_sound hc hs1 hs25 frobs (n / 2) (2 ^ 80) true 0 0 hHalf
                      hlim_half (fun _ => rfl) hX_V (by change f ∣ decode q n (2 ^ 80) - X ^ (q ^ 0); rw [hX_D]; simp) (by simpa using hbfs.2) hfp
                    simp only [zero_add, pow_zero, mul_one] at hfps
                    by_cases hcop2 : (!checkCoprimeDiff c fP hHalf) = true
                    · rw [if_pos hcop2] at h; cases h
                    · rw [if_neg hcop2] at h
                      have hcop2' : checkCoprimeDiff c fP hHalf = true := by
                        simp only [Bool.not_eq_true', Bool.not_eq_false] at hcop2; exact hcop2
                      have hcop_two := checkCoprimeDiff_sound hc hpack.1 hpack.2.2.1 hfps.1 hfps.2 hcop2'
                      cases hcm : compMod c s hHalf hHalf with
                      | none => rw [hcm] at h; cases h
                      | some hn =>
                        rw [hcm] at h; dsimp only at h
                        have hcms := compMod_sound hc hs1 hs25 hfps.1 hfps.1 hcm
                        by_cases hhnX : Nat.beq hn (2 ^ 80) = true
                        · rw [if_pos hhnX] at h
                          have hhnX' : hn = 2 ^ 80 := Nat.beq_eq.mp hhnX
                          have hfull : f ∣ X ^ (q ^ n) - X := by
                            have hfrob := frob_comp_mod hfps.2 hfps.2
                            have hexp : n / 2 + n / 2 = n := by omega
                            rw [hexp] at hfrob
                            have hsub := dvd_sub_trans hcms.2 hfrob
                            rw [hhnX', hX_D] at hsub
                            simpa [neg_sub] using dvd_neg.mpr hsub
                          have hrest := checkAllR_sound hc hs1 hs25 hpack.1 hpack.2.2.1 hxqs.1 hxqs.2
                            hX_V hX_D hbfs.2 rest (fun r hr _ => by
                              have hrp : r.Prime := hpfsPrime r (by rw [hpfs_eq]; simp [hr])
                              have : n / r ≤ n / 2 := Nat.div_le_div_left hrp.two_le (by decide)
                              change n / r < 2 ^ frobs.length
                              omega) h
                          refine ⟨hfull, fun r hr => ?_⟩
                          simp only [List.mem_cons] at hr
                          rcases hr with rfl | hrm
                          · exact hcop_two
                          · exact hrest r hrm
                        · rw [if_neg hhnX] at h; cases h
            · -- r0 != 2: falls into wildcard branch!
              have hwild : (match buildFrobGo c s n 10 1 xq [] with
                | none => false
                | some frobs =>
                  match frobPowGo c s n frobs (2 ^ 80) true with
                  | none => false
                  | some hn =>
                    if Nat.beq hn (2 ^ 80) then checkAllR c s fP (2 ^ 80) xq frobs (r0 :: rest) else false) = true := by
                cases r0 with
                | zero => exact h
                | succ r1 =>
                  cases r1 with
                  | zero => exact h
                  | succ r2 =>
                    cases r2 with
                    | zero => exact (hr0 rfl).elim
                    | succ r3 => exact h
              cases hbf : buildFrobGo c s n 10 1 xq [] with
              | none => rw [hbf] at hwild; cases hwild
              | some frobs =>
                rw [hbf] at hwild; dsimp only at hwild
                have hbfs := buildFrobGo_sound hc hs1 hs25 10 xq [] frobs hxqs.1
                  (by simpa using hxqs.2) (fun _ hi => by simp at hi) hbf
                have hlim_n : n < 2 ^ frobs.length := hbfs.1 (by simp; omega)
                cases hfp : frobPowGo c s n frobs (2 ^ 80) true with
                | none => rw [hfp] at hwild; cases hwild
                | some hn =>
                  rw [hfp] at hwild; dsimp only at hwild
                  have hfps := frobPowGo_sound hc hs1 hs25 frobs n (2 ^ 80) true 0 0 hn
                    hlim_n (fun _ => rfl) hX_V (by change f ∣ decode q n (2 ^ 80) - X ^ (q ^ 0); rw [hX_D]; simp) (by simpa using hbfs.2) hfp
                  simp only [zero_add, pow_zero, mul_one] at hfps
                  by_cases hhnX : Nat.beq hn (2 ^ 80) = true
                  · rw [if_pos hhnX] at hwild
                    have hhnX' : hn = 2 ^ 80 := Nat.beq_eq.mp hhnX
                    have hfull : f ∣ X ^ (q ^ n) - X := by
                      have hsub := hfps.2
                      rw [hhnX', hX_D] at hsub
                      simpa [neg_sub] using dvd_neg.mpr hsub
                    have hall := checkAllR_sound hc hs1 hs25 hpack.1 hpack.2.2.1 hxqs.1 hxqs.2
                      hX_V hX_D hbfs.2 (r0 :: rest) (fun r hr _ => by
                        have hrp : r.Prime := hpfsPrime r (by rw [hpfs_eq]; exact hr)
                        exact lt_of_le_of_lt (Nat.div_le_self n r) hlim_n) hwild
                    exact ⟨hfull, hall⟩
                  · rw [if_neg hhnX] at hwild; cases hwild
      refine ⟨hqPrime, by rwa [sq], ?_⟩
      exact OMA.R_oeis_a224418_R2.irreducible_of_frobenius_tests hqPrime hpack.2.2.2.2.1
        hpack.2.2.2.2.2 (by omega) hmain_goals.1 fun r hr hdvd =>
          hmain_goals.2 r (prime_dvd_of_stripAll_eq_one pfs n r hpfsPrime hr hdvd hstrip)

private def checkRange : ℕ → List (ℕ × ℕ × List ℕ) → Bool
  | _, [] => true
  | k, (n, q, pfs) :: rest =>
    if Nat.beq n k && checkOne n q pfs then checkRange (k + 1) rest else false

private lemma checkRange_sound : ∀ (k : ℕ) (xs : List (ℕ × ℕ × List ℕ)),
    checkRange k xs = true →
    ∀ n : ℕ, k ≤ n → n < k + xs.length →
      ∃ q : ℕ, q.Prime ∧ q < n ^ 2 ∧
        Irreducible (∑ j ∈ Finset.range (n + 1), C (OMA.S_oeis_a224418.p j : ZMod q) * X ^ (n - j))
  | _, [], _, _, h1, h2 => by simp at h2; omega
  | k, (m, q, pfs) :: rest, h, n, h1, h2 => by
    unfold checkRange at h
    by_cases hhead : (Nat.beq m k && checkOne m q pfs) = true
    · rw [if_pos hhead] at h
      simp only [Bool.and_eq_true, Nat.beq_eq] at hhead
      rcases hhead with ⟨hm_eq, hone⟩
      subst hm_eq
      by_cases hnk : n = m
      · subst hnk
        exact ⟨q, checkOne_sound hone⟩
      · exact checkRange_sound (m + 1) rest h n (by omega) (by simp at h2; omega)
    · rw [if_neg hhead] at h; cases h

/- Shorter witnesses. Everything above is the earlier proof by @pankajarm, except that `P400_LIT`
is now packed from the list of partition numbers p(0..400) instead of written out as one numeral.
The 149 witness chunks and the case split are replaced by the list `qq` of the 399 primes and one
`interval_cases`; the prime factors of `n` are recomputed by `pf`. -/

private def qq (n : ℕ) : ℕ := [3, 2, 11, 2, 13, 19, 19, 13, 29, 73, 47, 19, 43, 7, 59, 13, 29, 3, 13, 179, 29, 173, 19, 3, 163, 23, 3, 101, 71, 131, 977, 5, 157, 43, 13, 73, 2, 89, 197, 151, 151, 313, 3, 13, 31, 23, 97, 173, 241, 181, 109, 487, 157, 17, 29, 89, 109, 257, 317, 61, 131, 461, 53, 13, 3, 313, 2, 1009, 43, 409, 281, 29, 541, 239, 857, 5, 179, 61, 199, 853, 23, 919, 1091, 863, 677, 239, 43, 1571, 853, 547, 509, 179, 271, 733, 1303, 283, 1091, 383, 151, 227, 17, 293, 1093, 877, 557, 1627, 487, 1217, 2803, 2377, 397, 5, 157, 109, 463, 461, 29, 521, 167, 2851, 661, 277, 131, 2003, 1087, 3833, 1097, 199, 1429, 743, 3833, 557, 97, 23, 977, 643, 757, 43, 23, 1759, 541, 499, 127, 367, 307, 751, 797, 71, 1429, 353, 1283, 1993, 683, 251, 167, 1201, 349, 1451, 101, 881, 503, 191, 29, 131, 2, 3329, 1879, 97, 397, 1543, 487, 1999, 41, 1619, 1061, 1249, 733, 67, 1223, 1657, 17, 23, 1303, 2, 1523, 2593, 1951, 857, 1559, 1669, 641, 3889, 421, 19, 1021, 4133, 229, 967, 1993, 4733, 1021, 1051, 811, 487, 569, 2297, 859, 541, 367, 2969, 2749, 83, 3203, 227, 4229, 157, 739, 269, 1427, 883, 911, 2293, 709, 2689, 29, 1021, 43, 2029, 941, 877, 643, 139, 947, 3833, 101, 1879, 3853, 1609, 2797, 1823, 1607, 463, 7451, 463, 1013, 3361, 2357, 1171, 1291, 509, 113, 1087, 223, 499, 1033, 2797, 41, 5783, 23, 797, 547, 181, 751, 3221, 383, 293, 1151, 479, 197, 739, 827, 2239, 829, 2293, 1979, 1949, 929, 4903, 883, 13, 2441, 6703, 983, 14503, 11, 2239, 1123, 1237, 773, 3407, 2791, 821, 6131, 8389, 1597, 6719, 1151, 1493, 983, 31, 5351, 839, 331, 1487, 347, 397, 3697, 4373, 2441, 3881, 661, 853, 3923, 4723, 1549, 1163, 449, 709, 733, 3557, 3593, 541, 1381, 131, 1231, 1949, 6619, 37, 2, 3121, 1237, 5209, 10651, 877, 3671, 257, 1297, 241, 881, 4409, 1093, 389, 3803, 337, 1087, 257, 397, 1901, 107, 2657, 3527, 1489, 647, 109, 2423, 1453, 1151, 6421, 827, 89, 2417, 967, 719, 541, 7213, 337, 281, 2243, 229, 5297, 337, 2161, 757, 2297, 2081, 5879, 5147, 631, 2719, 2179, 2741, 149, 619, 2381, 17, 3671, 4259, 719, 677, 2081, 521, 1217, 2729, 383, 67, 2357, 607, 9677, 1097].getD (n - 2) 0

private def pf (n : ℕ) : List ℕ := (List.range' 2 (n - 1)).filter fun r => isPrimeSmall r && n % r == 0

end OMA_oeis_a224418_R2_H1

open OMA_oeis_a224418_R2_H1 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_oeis_a224418_R2.H1 := by
  intro n hn1 hn400
  have : checkOne n (qq n) (pf n) = true := by interval_cases n <;> decide +kernel
  exact ⟨_, checkOne_sound this⟩
