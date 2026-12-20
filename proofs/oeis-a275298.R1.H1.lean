import OMAReductions.R_oeis_a275298_R1
-- Credit: @LordMike (`U` from the project kernel toolkit, KT_Tools)

/-! Index `k` stands for `w = k / 1111`, `s = k / 101 % 11`, `y = k % 101`, i.e. the tuples
`(w, w + s ^ 2, y, z)`; `f k` is the mask of the squares `z ^ 2` with `z ≥ max y (w + 1)`, shifted by
`w ^ 3 + x ^ 2 + y ^ 2`. The two-level masks `A2` / `D2` hold the `n` hit by at least one / two indices,
and the kernel checks them on `[1, 10000]` (`D2` together with the fifteen exceptions). -/

namespace A275298s

open OMA.S_oeis_a275298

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

def SQ : ℕ := U (fun z => 2 ^ (z ^ 2)) (List.range 101)

theorem SQ_bit {v : ℕ} (h : SQ.testBit v = true) : ∃ z, z ^ 2 = v := by
  obtain ⟨z, -, h⟩ := (U_bit _ v _).1 h
  rw [Nat.testBit_two_pow, decide_eq_true_eq] at h
  exact ⟨z, h⟩

theorem SQge_bit {m v : ℕ} (h : (SQ ^^^ (SQ % 2 ^ m ^ 2)).testBit v = true) : ∃ z, m ≤ z ∧ z ^ 2 = v := by
  rw [Nat.testBit_xor, Nat.testBit_mod_two_pow] at h
  cases h1 : SQ.testBit v <;> rw [h1] at h
  · simp at h
  · have hv : ¬ v < m ^ 2 := by simpa using h
    obtain ⟨z, rfl⟩ := SQ_bit h1
    exact ⟨z, (Nat.pow_le_pow_iff_left two_ne_zero).1 (by omega), rfl⟩

def c (k : ℕ) : ℕ := (k / 1111) ^ 3 + (k / 1111 + (k / 101 % 11) ^ 2) ^ 2 + (k % 101) ^ 2

def f (k : ℕ) : ℕ :=
  bif decide (c k ≤ 10000) then (SQ ^^^ (SQ % 2 ^ (max (k % 101) (k / 1111 + 1)) ^ 2)) <<< c k else 0

theorem mk {n w s y z : ℕ} (h1 : y ≤ z) (h2 : w < z) (h : w ^ 3 + (w + s ^ 2) ^ 2 + y ^ 2 + z ^ 2 = n) :
    P n w (w + s ^ 2) y z :=
  ⟨h1, h2, ⟨s, by push_cast; ring⟩, h⟩

theorem f_bit {k n : ℕ} (h : (f k).testBit n = true) :
    ∃ z, P n (k / 1111) (k / 1111 + (k / 101 % 11) ^ 2) (k % 101) z := by
  unfold f at h
  cases hv : decide (c k ≤ 10000) <;> rw [hv] at h
  · simp at h
  · simp only [cond_true, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨z, hz, hz2⟩ := SQge_bit h.2
    have h1 := h.1
    unfold c at h1 hz2
    exact ⟨z, mk (by omega) (by omega) (by omega)⟩

def EL : List ℕ := [1, 3, 4, 7, 8, 12, 16, 23, 24, 40, 47, 71, 167, 311, 599]

def E : ℕ := U (2 ^ ·) EL

theorem E_bit {n : ℕ} (h : E.testBit n = true) :
    n ∈ ({1, 3, 4, 7, 8, 12, 16, 23, 24, 40, 47, 71, 167, 311, 599} : Finset ℕ) := by
  obtain ⟨a, ha, h⟩ := (U_bit _ n EL).1 h
  rw [Nat.testBit_two_pow, decide_eq_true_eq] at h
  subst h
  simpa [EL] using ha

set_option maxRecDepth 100000 in
theorem hA : (A2 f 96 >>> 1) % 2 ^ 10000 = 2 ^ 10000 - 1 := by decide +kernel

set_option maxRecDepth 100000 in
theorem hD : ((D2 f 96 ||| E) >>> 1) % 2 ^ 10000 = 2 ^ 10000 - 1 := by decide +kernel

theorem fs (n : ℕ) : {t : ℕ × ℕ × ℕ × ℕ | P n t.1 t.2.1 t.2.2.1 t.2.2.2}.Finite := by
  refine (Finset.finite_toSet (Finset.range (n + 1) ×ˢ Finset.range (n + 1) ×ˢ Finset.range (n + 1) ×ˢ
    Finset.range (n + 1))).subset fun t ht => ?_
  have ht : P n t.1 t.2.1 t.2.2.1 t.2.2.2 := ht
  obtain ⟨-, -, -, h⟩ := ht
  have h1 := Nat.le_self_pow (by norm_num : 3 ≠ 0) t.1
  have h2 := Nat.le_self_pow two_ne_zero t.2.1
  have h3 := Nat.le_self_pow two_ne_zero t.2.2.1
  have h4 := Nat.le_self_pow two_ne_zero t.2.2.2
  simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio]
  omega

end A275298s

open OMA.S_oeis_a275298 A275298s in
theorem OMA.solution : OMA.R_oeis_a275298_R1.H1 := by
  intro n h0 hn
  refine ⟨?_, fun ha => ?_⟩
  · obtain ⟨k, -, h⟩ := A2_bit f n 96 (bit_of hA (by omega) (by omega))
    obtain ⟨z, hz⟩ := f_bit h
    exact (Set.ncard_pos (fs n)).2 ⟨(_, _, _, _), hz⟩
  by_contra hne
  have hb := bit_of hD (n := n) (by omega) (by omega)
  rw [Nat.testBit_or, Bool.or_eq_true] at hb
  rcases hb with hb | hb
  · obtain ⟨k, k', hk, h, h'⟩ := D2_bit f n 96 hb
    obtain ⟨z, hz⟩ := f_bit h
    obtain ⟨z', hz'⟩ := f_bit h'
    have := (Set.one_lt_ncard (fs n)).2 ⟨(_, _, _, _), hz, (_, _, _, _), hz', fun e => hk ?_⟩
    · simp only [a] at ha
      omega
    · simp only [Prod.mk.injEq] at e
      obtain ⟨e1, e2, e3, -⟩ := e
      have : (k / 101 % 11) ^ 2 = (k' / 101 % 11) ^ 2 := by omega
      have := Nat.pow_left_injective two_ne_zero this
      omega
  · exact hne (E_bit hb)
