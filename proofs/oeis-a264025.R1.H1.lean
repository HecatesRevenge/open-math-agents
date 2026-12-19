import OMAReductions.R_oeis_a264025_R1

/-! Kronecker substitution: with lanes of `19` bits, `D = (∑ B ^ f x) * ((∑ B ^ g y) * ∑ q z * B ^ h z)` over
`x, y, z < 64` has in lane `n` the number of triples with `f x + g y + h z = n` and `z` or `z + 1` prime (`lane`;
all `64 ^ 3` triples together stay below `B = 2 ^ 19`, so no lane overflows). The kernel reads the lanes `n ≤ 2000`
of four such products: `a n` itself and the three other representations. -/

namespace A264025

open OMA.S_oeis_a264025 Finset

/-- Trial-division primality test (`isPB` of the existing certificate). -/
def pb (z : ℕ) : Bool := decide (2 ≤ z) && (List.range' 2 (z - 2)).all (fun d => z % d != 0)

theorem pb_iff (z : ℕ) : pb z = true ↔ z.Prime := by
  rw [Nat.prime_def_lt']
  simp only [pb, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range'_1, bne_iff_ne, ne_eq]
  constructor
  · rintro ⟨h2, h⟩
    exact ⟨h2, fun m hm hmz hd => h m ⟨hm, by omega⟩ (Nat.mod_eq_zero_of_dvd hd)⟩
  · rintro ⟨h2, h⟩
    exact ⟨h2, fun m hm hmod => h m hm.1 (by omega) (Nat.dvd_of_mod_eq_zero hmod)⟩

def q (z : ℕ) : ℕ := if pb z || pb (z + 1) then 1 else 0

theorem q_eq (z : ℕ) : q z = if PP z then 1 else 0 := by
  simp only [q, PP, ← pb_iff, Bool.or_eq_true]

def B : ℕ := 2 ^ 19

def G (f g h : ℕ → ℕ) : ℕ := (∑ x ∈ range 64, B ^ f x) * ((∑ y ∈ range 64, B ^ g y) * ∑ z ∈ range 64, q z * B ^ h z)

theorem G_eq (f g h : ℕ → ℕ) :
    G f g h = ∑ t ∈ range 64 ×ˢ range 64 ×ˢ range 64, q t.2.2 * B ^ (f t.1 + g t.2.1 + h t.2.2) := by
  rw [G, sum_mul_sum, sum_mul_sum]
  simp only [sum_product, mul_sum, pow_add]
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

theorem hs : ∑ t ∈ range 64 ×ˢ range 64 ×ˢ range 64, q t.2.2 < B :=
  (sum_le_card_nsmul _ _ 1 fun t _ => by rw [q]; split <;> omega).trans_lt (by simp [B])

set_option maxRecDepth 100000 in
theorem ex (f g h : ℕ → ℕ) (n : ℕ) (hp : 0 < G f g h / B ^ n % B) : ∃ x y z, PP z ∧ f x + g y + h z = n := by
  rw [G_eq, lane _ _ _ _ _ hs] at hp
  obtain ⟨t, ht, hq⟩ := exists_ne_zero_of_sum_ne_zero hp.ne'
  rw [q_eq] at hq
  exact ⟨t.1, t.2.1, t.2.2, by_contra fun h => hq (if_neg h), (mem_filter.1 ht).2⟩

theorem bd {x y z n : ℕ} (hn : n ≤ 2000) (h : x ^ 2 + y * (2 * y + 1) + z * (z + 1) / 2 = n) :
    (x < 64 ∧ y < 64 ∧ z < 64) ∧ x < n + 1 ∧ y < n + 1 ∧ z < n + 1 := by
  have h1 := Nat.le_self_pow two_ne_zero x
  have h2 : y ≤ y * (2 * y + 1) := Nat.le_mul_of_pos_right y (by omega)
  have h3 : 2 * z ≤ z * (z + 1) := by
    rcases z with _ | z
    · simp
    · rw [mul_comm 2]; exact Nat.mul_le_mul_left _ (by omega)
  refine ⟨⟨?_, ?_, ?_⟩, by omega, by omega, by omega⟩ <;> by_contra hc <;> push Not at hc
  · have := Nat.pow_le_pow_left hc 2; omega
  · have := Nat.mul_le_mul hc (by omega : 2 * 64 + 1 ≤ 2 * y + 1); omega
  · have := Nat.mul_le_mul hc (by omega : 64 + 1 ≤ z + 1); omega

def D1 : ℕ := G (fun x => x ^ 2) (fun y => y * (2 * y + 1)) (fun z => z * (z + 1) / 2)

set_option maxRecDepth 100000 in
theorem cnt {n : ℕ} (hn : n ≤ 2000) : a n = D1 / B ^ n % B := by
  rw [D1, G_eq, lane _ _ _ _ _ hs]
  simp only [q_eq, sum_boole, Nat.cast_id, filter_filter, a]
  congr 1
  ext ⟨x, y, z⟩
  simp only [mem_filter, mem_product, mem_range]
  constructor
  · rintro ⟨-, hp, he⟩
    exact ⟨(bd hn he).1, he, hp⟩
  · rintro ⟨-, he, hp⟩
    exact ⟨(bd hn he).2, hp, he⟩

def D2 : ℕ := G (fun x => x * (2 * x + 1)) (fun y => y * (y + 1) / 2) (fun z => z * (z + 1) / 2)

def D3 : ℕ := G (fun x => x ^ 2) (fun y => y * (y + 1)) (fun z => z * (z + 1))

def D4 : ℕ := G (fun x => 2 * x ^ 2) (fun y => y * (y + 1) / 2) (fun z => z * (z + 1))

def L (D n : ℕ) : ℕ := D / B ^ n % B

set_option maxRecDepth 10000 in
theorem hc : (List.range 2001).all fun n => decide (n = 0 ∨ 0 < L D1 n ∧
    (L D1 n = 1 ↔ n ∈ ({1, 2, 3, 8, 9, 23, 30, 44, 48, 198, 219, 1344} : Finset ℕ)) ∧
    (n ≠ 8 → 0 < L D2 n) ∧ (1 < n → 0 < L D3 n ∧ 0 < L D4 n)) := by
  decide +kernel

end A264025

theorem OMA.solution : OMA.R_oeis_a264025_R1.H1 := by
  intro n h0 hn
  have h := List.all_eq_true.1 A264025.hc n (List.mem_range.2 (by omega))
  simp only [decide_eq_true_eq, A264025.L, ← A264025.cnt hn] at h
  obtain ⟨h1, h2, h3, h4⟩ := h.resolve_left (by omega)
  exact ⟨h1, h2, fun h => A264025.ex _ _ _ n (h3 h), fun h => A264025.ex _ _ _ n (h4 h).1,
    fun h => A264025.ex _ _ _ n (h4 h).2⟩
