import OMAReductions.R_oeis_a271099_R1
-- Credit: @LordMike (`U` from the project kernel toolkit, KT_Tools)

/-! Index `k` stands for `x = k / 704`, `y = k / 64 % 11`, `z = k / 8 % 8`, `u = k % 8` with `x ≤ y`, `z ≤ u`;
`f k` is the mask of the `3 v ^ 3` shifted by `x ^ 3 + y ^ 3 + 2 z ^ 3 + 2 u ^ 3`. The two-level masks
`A2` / `D2` hold the `n` hit by at least one / two indices; the kernel checks them on `[0, 1000]`. -/

namespace A271099s

open OMA.S_oeis_a271099

def U (f : ℕ → ℕ) : List ℕ → ℕ
  | [] => 0
  | a :: l => f a ||| U f l

theorem U_bit (f : ℕ → ℕ) (i : ℕ) : ∀ l, (U f l).testBit i = true ↔ ∃ a ∈ l, (f a).testBit i = true
  | [] => by simp [U]
  | a :: l => by simp only [U, Nat.testBit_or, Bool.or_eq_true, U_bit f i l, List.mem_cons, exists_eq_or_imp]

/-- Bits set by at least one / at least two of `f (256 * b + j)`, `j < i`, and of `f k`, `k < 256 * c`. -/
def A1 (f : ℕ → ℕ) (b : ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => A1 f b i ||| f (256 * b + i)

def D1 (f : ℕ → ℕ) (b : ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => D1 f b i ||| (A1 f b i &&& f (256 * b + i))

def A2 (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | b + 1 => A2 f b ||| A1 f b 256

def D2 (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | b + 1 => D2 f b ||| D1 f b 256 ||| (A2 f b &&& A1 f b 256)

theorem A1_bit (f : ℕ → ℕ) (b n : ℕ) :
    ∀ i, (A1 f b i).testBit n = true → ∃ j < i, (f (256 * b + j)).testBit n = true
  | 0, h => by simp [A1] at h
  | i + 1, h => by
    rw [A1, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · obtain ⟨j, hj, h⟩ := A1_bit f b n i h
      exact ⟨j, by omega, h⟩
    · exact ⟨i, by omega, h⟩

theorem D1_bit (f : ℕ → ℕ) (b n : ℕ) : ∀ i, (D1 f b i).testBit n = true → ∃ j < i, ∃ j' < i, j ≠ j' ∧
    (f (256 * b + j)).testBit n = true ∧ (f (256 * b + j')).testBit n = true
  | 0, h => by simp [D1] at h
  | i + 1, h => by
    rw [D1, Nat.testBit_or, Nat.testBit_and, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨h1, h2⟩
    · obtain ⟨j, hj, j', hj', h⟩ := D1_bit f b n i h
      exact ⟨j, by omega, j', by omega, h⟩
    · obtain ⟨j, hj, h⟩ := A1_bit f b n i h1
      exact ⟨j, by omega, i, by omega, by omega, h, h2⟩

theorem A2_bit (f : ℕ → ℕ) (n : ℕ) : ∀ c, (A2 f c).testBit n = true → ∃ k < 256 * c, (f k).testBit n = true
  | 0, h => by simp [A2] at h
  | c + 1, h => by
    rw [A2, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · obtain ⟨k, hk, h⟩ := A2_bit f n c h
      exact ⟨k, by omega, h⟩
    · obtain ⟨j, hj, h⟩ := A1_bit f c n 256 h
      exact ⟨_, by omega, h⟩

theorem D2_bit (f : ℕ → ℕ) (n : ℕ) : ∀ c, (D2 f c).testBit n = true →
    ∃ k k', k ≠ k' ∧ (f k).testBit n = true ∧ (f k').testBit n = true
  | 0, h => by simp [D2] at h
  | c + 1, h => by
    simp only [D2, Nat.testBit_or, Nat.testBit_and, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with (h | h) | ⟨h1, h2⟩
    · exact D2_bit f n c h
    · obtain ⟨j, hj, j', hj', hne, h, h'⟩ := D1_bit f c n 256 h
      exact ⟨_, _, by omega, h, h'⟩
    · obtain ⟨k, hk, h⟩ := A2_bit f n c h1
      obtain ⟨j, hj, h'⟩ := A1_bit f c n 256 h2
      exact ⟨k, _, by omega, h, h'⟩

theorem bit_of {N a L n : ℕ} (h : (N >>> a) % 2 ^ L = 2 ^ L - 1) (h1 : a ≤ n) (h2 : n < a + L) :
    N.testBit n = true := by
  have := congrArg (Nat.testBit · (n - a)) h
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one, Nat.testBit_shiftRight] at this
  rw [Nat.add_sub_cancel' h1] at this
  simpa [show n - a < L by omega] using this

def CB : ℕ := U (fun v => 2 ^ (3 * v ^ 3)) (List.range 11)

def c (k : ℕ) : ℕ := (k / 704) ^ 3 + (k / 64 % 11) ^ 3 + 2 * (k / 8 % 8) ^ 3 + 2 * (k % 8) ^ 3

def f (k : ℕ) : ℕ :=
  bif decide (k / 704 ≤ k / 64 % 11) && decide (k / 8 % 8 ≤ k % 8) && decide (c k ≤ 1000) then CB <<< c k
  else 0

theorem f_bit {k n : ℕ} (h : (f k).testBit n = true) : ∃ v, k / 704 ≤ k / 64 % 11 ∧ k / 8 % 8 ≤ k % 8 ∧
    (k / 704) ^ 3 + (k / 64 % 11) ^ 3 + 2 * (k / 8 % 8) ^ 3 + 2 * (k % 8) ^ 3 + 3 * v ^ 3 = n := by
  unfold f at h
  cases hv : (decide (k / 704 ≤ k / 64 % 11) && decide (k / 8 % 8 ≤ k % 8) && decide (c k ≤ 1000)) <;>
    rw [hv] at h
  · simp at h
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
    simp only [cond_true, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨v, -, hw⟩ := (U_bit _ _ _).1 h.2
    rw [Nat.testBit_two_pow, decide_eq_true_eq] at hw
    have h1 := h.1
    unfold c at h1 hw
    exact ⟨v, hv.1.1, hv.1.2, by omega⟩

def EL : List ℕ := [0, 1, 10, 14, 15, 17, 22, 38, 39, 45, 47, 50, 52, 76, 102, 103, 188, 295, 366, 534]

def E : ℕ := U (2 ^ ·) EL

theorem E_bit {n : ℕ} (h : E.testBit n = true) : n ∈ ({0, 1, 10, 14, 15, 17, 22, 38, 39, 45, 47, 50, 52,
    76, 102, 103, 188, 295, 366, 534} : Finset ℕ) := by
  obtain ⟨a, ha, h⟩ := (U_bit _ n EL).1 h
  rw [Nat.testBit_two_pow, decide_eq_true_eq] at h
  subst h
  simpa [EL] using ha

set_option maxRecDepth 100000 in
theorem hA : (A2 f 31 >>> 0) % 2 ^ 1001 = 2 ^ 1001 - 1 := by decide +kernel

set_option maxRecDepth 100000 in
theorem hD : ((D2 f 31 ||| E) >>> 0) % 2 ^ 1001 = 2 ^ 1001 - 1 := by decide +kernel

theorem fs (n : ℕ) : {x : ℕ × ℕ × ℕ × ℕ × ℕ | x.1 ≤ x.2.1 ∧ x.2.2.1 ≤ x.2.2.2.1 ∧
    x.1 ^ 3 + x.2.1 ^ 3 + 2 * x.2.2.1 ^ 3 + 2 * x.2.2.2.1 ^ 3 + 3 * x.2.2.2.2 ^ 3 = n}.Finite := by
  refine (Finset.finite_toSet (Finset.range (n + 1) ×ˢ Finset.range (n + 1) ×ˢ Finset.range (n + 1) ×ˢ
    Finset.range (n + 1) ×ˢ Finset.range (n + 1))).subset fun t ht => ?_
  obtain ⟨-, -, h⟩ := ht
  have h1 := Nat.le_self_pow (by norm_num : 3 ≠ 0) t.1
  have h2 := Nat.le_self_pow (by norm_num : 3 ≠ 0) t.2.1
  have h3 := Nat.le_self_pow (by norm_num : 3 ≠ 0) t.2.2.1
  have h4 := Nat.le_self_pow (by norm_num : 3 ≠ 0) t.2.2.2.1
  have h5 := Nat.le_self_pow (by norm_num : 3 ≠ 0) t.2.2.2.2
  simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio]
  omega

end A271099s

open OMA.S_oeis_a271099 A271099s in
theorem OMA.solution : OMA.R_oeis_a271099_R1.H1 := by
  intro n hn
  refine ⟨?_, fun ha => ?_⟩
  · obtain ⟨k, -, h⟩ := A2_bit f n 31 (bit_of hA (by omega) (by omega))
    obtain ⟨v, h1, h2, h3⟩ := f_bit h
    exact (Set.ncard_pos (fs n)).2 ⟨(_, _, _, _, v), h1, h2, h3⟩
  by_contra hne
  have hb := bit_of hD (n := n) (by omega) (by omega)
  rw [Nat.testBit_or, Bool.or_eq_true] at hb
  rcases hb with hb | hb
  · obtain ⟨k, k', hk, h, h'⟩ := D2_bit f n 31 hb
    obtain ⟨v, h1, h2, h3⟩ := f_bit h
    obtain ⟨v', h1', h2', h3'⟩ := f_bit h'
    have := (Set.one_lt_ncard (fs n)).2 ⟨(_, _, _, _, v), ⟨h1, h2, h3⟩, (_, _, _, _, v'), ⟨h1', h2', h3'⟩,
      fun e => hk (by simp only [Prod.mk.injEq] at e; omega)⟩
    simp only [a] at ha
    omega
  · exact hne (E_bit hb)
