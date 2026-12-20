import OMAReductions.R_oeis_a270469_R1
-- Credit: lane lemmas from the a264025 Kronecker proof (oeis-a264025.R1.H1)

/-! Kronecker substitution: with `19`-bit lanes, lane `n` of
`G = (∑ x < 22, B ^ x ^ 3) * ((∑ y < 100, B ^ (y * (y + 1))) * ∑ z ∈ [-58, 58] \ {0}, B ^ (z * (3 * z + 2)))`
counts the triples with `x ^ 3 + y * (y + 1) + z * (3 * z + 2) = n` (all `255200` together stay below
`B`), and for `n ≤ 10000` these are all the triples counted by `a n`. -/

namespace A270469s

open OMA.S_oeis_a270469 Finset

def B : ℕ := 2 ^ 19

def Zl : List ℤ := (List.range 58).map (fun k : ℕ => (k : ℤ) + 1) ++ (List.range 58).map fun k : ℕ => -((k : ℤ) + 1)

def Z : Finset ℤ := ⟨Zl, by rw [Multiset.coe_nodup]; decide +kernel⟩

theorem mem_Z (z : ℤ) : z ∈ Z ↔ z ≠ 0 ∧ -58 ≤ z ∧ z ≤ 58 := by
  simp only [Z, Finset.mem_mk, Multiset.mem_coe, Zl, List.mem_append, List.mem_map]
  constructor
  · rintro (⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩) <;> have := List.mem_range.1 hk <;> omega
  · rintro ⟨h0, h1, h2⟩
    rcases lt_or_gt_of_ne h0 with h | h
    · exact Or.inr ⟨(-z).toNat - 1, List.mem_range.2 (by omega), by omega⟩
    · exact Or.inl ⟨z.toNat - 1, List.mem_range.2 (by omega), by omega⟩

def T : Finset (ℕ × ℕ × ℤ) := range 22 ×ˢ range 100 ×ˢ Z

def e (t : ℕ × ℕ × ℤ) : ℕ := t.1 ^ 3 + t.2.1 * (t.2.1 + 1) + (t.2.2 * (3 * t.2.2 + 2)).toNat

def G : ℕ := (∑ x ∈ range 22, B ^ x ^ 3) *
  ((∑ y ∈ range 100, B ^ (y * (y + 1))) * ∑ z ∈ Z, B ^ (z * (3 * z + 2)).toNat)

theorem G_eq : G = ∑ t ∈ T, (fun _ => 1) t * B ^ e t := by
  rw [G, sum_mul_sum, sum_mul_sum]
  simp only [T, sum_product, mul_sum, one_mul, e, pow_add]
  exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun z _ => by ring

theorem bnd {ι : Type*} (u : Finset ι) (e w : ι → ℕ) (b k : ℕ) (hb : ∑ t ∈ u, w t < b)
    (he : ∀ t ∈ u, e t < k) : ∑ t ∈ u, w t * b ^ e t < b ^ k := by
  have h1 : b * ∑ t ∈ u, w t * b ^ e t ≤ (∑ t ∈ u, w t) * b ^ k := by
    rw [mul_sum, sum_mul]
    exact sum_le_sum fun t ht => by
      rw [mul_left_comm, ← pow_succ']
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (he t ht))
  exact Nat.lt_of_mul_lt_mul_left (h1.trans_lt (Nat.mul_lt_mul_of_pos_right hb (pow_pos (by omega) k)))

theorem lane {ι : Type*} (s : Finset ι) (e w : ι → ℕ) (b n : ℕ) (hb : ∑ t ∈ s, w t < b) :
    (∑ t ∈ s, w t * b ^ e t) / b ^ n % b = ∑ t ∈ s with e t = n, w t := by
  have hs : ∀ u ⊆ s, ∑ t ∈ u, w t < b := fun u hu => (sum_le_sum_of_subset hu).trans_lt hb
  rw [← sum_filter_add_sum_filter_not s (fun t => e t < n),
    ← sum_filter_add_sum_filter_not (s.filter fun t => ¬ e t < n) (fun t => e t = n), filter_filter, filter_filter]
  have hM : ∑ t ∈ s with ¬ e t < n ∧ e t = n, w t * b ^ e t = b ^ n * ∑ t ∈ s with e t = n, w t := by
    rw [mul_sum]
    exact sum_congr (filter_congr fun t _ => by omega) fun t ht => by rw [(mem_filter.1 ht).2, mul_comm]
  have hH : ∑ t ∈ s with ¬ e t < n ∧ ¬ e t = n, w t * b ^ e t =
      b ^ n * (b * ∑ t ∈ s with ¬ e t < n ∧ ¬ e t = n, w t * b ^ (e t - (n + 1))) := by
    rw [mul_sum, mul_sum]
    exact sum_congr rfl fun t ht => by
      obtain ⟨k, hk⟩ : ∃ k, e t = n + 1 + k := ⟨e t - (n + 1), by have := (mem_filter.1 ht).2; omega⟩
      rw [hk, show n + 1 + k - (n + 1) = k by omega, pow_add, pow_succ]
      ring
  have hL := bnd _ e w b n (hs _ (filter_subset _ _)) fun t ht => (mem_filter.1 ht).2
  rw [hM, hH, ← mul_add, Nat.add_mul_div_left _ _ (pow_pos (by omega) n), Nat.div_eq_of_lt hL, zero_add,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hs _ (filter_subset _ _))]

theorem hs : ∑ t ∈ T, (fun _ => 1) t < B := by
  simp only [sum_const, smul_eq_mul, mul_one, T, card_product, card_range, Z, Finset.card_mk,
    Multiset.coe_card, Zl, List.length_append, List.length_map, List.length_range, B]
  decide

theorem z0 (z : ℤ) : 0 ≤ z * (3 * z + 2) := by
  rcases le_or_gt 0 z with h | h <;> nlinarith

theorem cnt {n : ℕ} (hn : n ≤ 10000) : a n = G / B ^ n % B := by
  rw [G_eq, lane _ _ _ _ _ hs, sum_const, smul_eq_mul, mul_one, a, ← Set.ncard_coe_finset]
  refine congrArg Set.ncard ?_
  ext ⟨x, y, z⟩
  rw [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter]
  simp only [T, mem_product, mem_range, mem_Z, e]
  have h0 := z0 z
  have e1 : ((x ^ 3 + y * (y + 1) + (z * (3 * z + 2)).toNat : ℕ) : ℤ) =
      (x : ℤ) ^ 3 + y * (y + 1) + z * (3 * z + 2) := by
    simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_mul, Nat.cast_one, Int.toNat_of_nonneg h0]
  rw [← e1, Nat.cast_inj]
  refine ⟨fun ⟨hz, h⟩ => ⟨⟨?_, ?_, hz, ?_, ?_⟩, h⟩, fun ⟨⟨_, _, hz, _⟩, h⟩ => ⟨hz, h⟩⟩
  · by_contra hc
    have := Nat.pow_le_pow_left (not_lt.1 hc) 3
    omega
  · by_contra hc
    have := Nat.mul_le_mul (not_lt.1 hc) (by omega : 101 ≤ y + 1)
    omega
  all_goals
    have h1 : z * (3 * z + 2) ≤ 10000 := by
      rw [← Int.toNat_of_nonneg h0]; exact_mod_cast (by omega : (z * (3 * z + 2)).toNat ≤ 10000)
    nlinarith

def L (n : ℕ) : ℕ := G / B ^ n % B

set_option maxRecDepth 100000 in
theorem hc : (List.range' 1 10000).all (fun n => decide (0 < L n) &&
    (L n != 1 || [1, 2, 3, 4, 5, 6, 10, 12, 20, 27, 56, 101].contains n)) = true := by
  decide +kernel

end A270469s

theorem OMA.solution : OMA.R_oeis_a270469_R1.H1 := by
  intro n h1 h2
  have h := List.all_eq_true.1 A270469s.hc n (List.mem_range'_1.2 ⟨h1, by omega⟩)
  simp only [A270469s.L, ← A270469s.cnt h2, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true,
    bne_iff_ne, ne_eq] at h
  refine ⟨h.1, fun h1 => ?_⟩
  have h' := h.2.resolve_left (not_not.2 h1)
  simp only [List.contains_iff_mem, List.mem_cons, List.mem_nil_iff, or_false] at h'
  simp only [Finset.mem_insert, Finset.mem_singleton]
  exact h'
