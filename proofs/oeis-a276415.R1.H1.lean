import OMAReductions.R_oeis_a276415_R1
-- Credit: @LordMike (`U` from the project kernel toolkit, KT_Tools)

/-! `PM` has bit `v` only for `C v` (prime below `101 ^ 2`). Index `k < 242` stands for `x = k / 11`,
`y = k % 11`, and `W k` is `PM` shifted by `x ^ 3 + y ^ 4`. `A k` / `D k` hold the `n` hit by at least one /
two indices below `k`; the kernel checks both on `[2, 10000]` (`D` together with the exceptions). -/

namespace A276415s

open OMA.S_oeis_a276415

def U (f : ℕ → ℕ) : List ℕ → ℕ
  | [] => 0
  | a :: l => f a ||| U f l

theorem U_bit (f : ℕ → ℕ) (i : ℕ) : ∀ l, (U f l).testBit i = true ↔ ∃ a ∈ l, (f a).testBit i = true
  | [] => by simp [U]
  | a :: l => by simp only [U, Nat.testBit_or, Bool.or_eq_true, U_bit f i l, List.mem_cons, exists_eq_or_imp]

def F : ℕ := Nat.factorial 100

def C (q : ℕ) : Bool :=
  decide (2 ≤ q) && (Nat.gcd q F == 1 || decide (q ≤ 100) && Nat.gcd q (q - 1).factorial == 1)

theorem C_prime {q : ℕ} (h : C q = true) (hq : q < 10201) : q.Prime := by
  simp only [C, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at h
  by_contra hn
  have h2 := Nat.minFac_sq_le_self (by omega) hn
  have hd := Nat.minFac_prime (show q ≠ 1 by omega)
  have h3 := hd.two_le
  have hlt : q.minFac < q := by nlinarith
  have key : ∀ k, q.minFac ≤ k → Nat.gcd q k.factorial = 1 → False := fun k hk hg => by
    have := Nat.dvd_gcd (Nat.minFac_dvd q) (Nat.dvd_factorial hd.pos hk)
    rw [hg, Nat.dvd_one] at this
    exact hd.one_lt.ne' this
  rcases h.2 with h | ⟨-, h⟩
  · exact key 100 (by nlinarith) h
  · exact key (q - 1) (by omega) h

def PB (b : ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => PB b i ||| bif C (256 * b + i) then 2 ^ i else 0

def PM' : ℕ → ℕ
  | 0 => 0
  | b + 1 => PM' b ||| (PB b 256 <<< (256 * b))

def PM : ℕ := PM' 40

theorem PB_bit (b : ℕ) : ∀ k i, (PB b k).testBit i = true → i < k ∧ C (256 * b + i) = true
  | 0, i, h => by simp [PB] at h
  | k + 1, i, h => by
    rw [PB, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · have := PB_bit b k i h
      exact ⟨by omega, this.2⟩
    · cases hc : C (256 * b + k) <;> rw [hc] at h
      · simp at h
      · simp only [cond_true, Nat.testBit_two_pow, decide_eq_true_eq] at h
        subst h
        exact ⟨by omega, hc⟩

theorem PM'_bit : ∀ c v, (PM' c).testBit v = true → C v = true
  | 0, v, h => by simp [PM'] at h
  | c + 1, v, h => by
    rw [PM', Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft, Bool.and_eq_true,
      decide_eq_true_eq] at h
    rcases h with h | ⟨h1, h2⟩
    · exact PM'_bit c v h
    · have := (PB_bit c 256 _ h2).2
      rwa [Nat.add_sub_cancel' h1] at this

def W (k : ℕ) : ℕ := PM <<< ((k / 11) ^ 3 + (k % 11) ^ 4)

theorem W_bit {k n : ℕ} (h : (W k).testBit n = true) (hn : n ≤ 10000) :
    P n (n - ((k / 11) ^ 3 + (k % 11) ^ 4)) (k / 11) (k % 11) := by
  rw [W, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨C_prime (PM'_bit _ _ h.2) (by omega), by omega⟩

def A : ℕ → ℕ
  | 0 => 0
  | k + 1 => A k ||| W k

def D : ℕ → ℕ
  | 0 => 0
  | k + 1 => D k ||| (A k &&& W k)

theorem A_bit {n : ℕ} : ∀ {k}, (A k).testBit n = true → ∃ t < k, (W t).testBit n = true
  | 0, h => by simp [A] at h
  | k + 1, h => by
    rw [A, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · obtain ⟨t, ht, h⟩ := A_bit h
      exact ⟨t, by omega, h⟩
    · exact ⟨k, by omega, h⟩

theorem D_bit {n : ℕ} : ∀ {k}, (D k).testBit n = true →
    ∃ t < k, ∃ s < k, t ≠ s ∧ (W t).testBit n = true ∧ (W s).testBit n = true
  | 0, h => by simp [D] at h
  | k + 1, h => by
    rw [D, Nat.testBit_or, Nat.testBit_and, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with h | ⟨h1, h2⟩
    · obtain ⟨t, ht, s, hs, h⟩ := D_bit h
      exact ⟨t, by omega, s, by omega, h⟩
    · obtain ⟨t, ht, h⟩ := A_bit h1
      exact ⟨t, by omega, k, by omega, by omega, h, h2⟩

def EL : List ℕ := [2, 9, 10, 16, 17, 36, 52, 502]

def E : ℕ := U (2 ^ ·) EL

theorem E_bit {n : ℕ} (h : E.testBit n = true) : n ∈ ({2, 9, 10, 16, 17, 36, 52, 502} : Finset ℕ) := by
  obtain ⟨a, ha, h⟩ := (U_bit _ n EL).1 h
  rw [Nat.testBit_two_pow, decide_eq_true_eq] at h
  subst h
  simpa [EL] using ha

set_option maxRecDepth 100000 in
theorem hA : (A 242 >>> 2) % 2 ^ 9999 = 2 ^ 9999 - 1 := by decide +kernel

set_option maxRecDepth 100000 in
theorem hD : ((D 242 ||| E) >>> 2) % 2 ^ 9999 = 2 ^ 9999 - 1 := by decide +kernel

theorem bit_of {N a L n : ℕ} (h : (N >>> a) % 2 ^ L = 2 ^ L - 1) (h1 : a ≤ n) (h2 : n < a + L) :
    N.testBit n = true := by
  have := congrArg (Nat.testBit · (n - a)) h
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one, Nat.testBit_shiftRight] at this
  rw [Nat.add_sub_cancel' h1] at this
  simpa [show n - a < L by omega] using this

theorem fs (n : ℕ) : {t : ℕ × ℕ × ℕ | P n t.1 t.2.1 t.2.2}.Finite := by
  refine (Finset.finite_toSet (Finset.range (n + 1) ×ˢ Finset.range (n + 1) ×ˢ
    Finset.range (n + 1))).subset fun t ht => ?_
  have ht : P n t.1 t.2.1 t.2.2 := ht
  obtain ⟨-, h⟩ := ht
  have h1 := Nat.le_self_pow (by norm_num : 3 ≠ 0) t.2.1
  have h2 := Nat.le_self_pow (by norm_num : 4 ≠ 0) t.2.2
  simp only [Finset.coe_product, Finset.coe_range, Set.mem_prod, Set.mem_Iio]
  omega

end A276415s

open OMA.S_oeis_a276415 A276415s in
theorem OMA.solution : OMA.R_oeis_a276415_R1.H1 := by
  intro n h0 hn
  refine ⟨fun h1 => ?_, fun ha => ?_⟩
  · obtain ⟨t, -, h⟩ := A_bit (bit_of hA (by omega) (by omega) : (A 242).testBit n = true)
    exact (Set.ncard_pos (fs n)).2 ⟨(_, _, _), W_bit h hn⟩
  rcases Nat.lt_or_ge 1 n with h1 | h1
  · by_contra hne
    have hb := (bit_of hD (by omega) (by omega) : (D 242 ||| E).testBit n = true)
    rw [Nat.testBit_or, Bool.or_eq_true] at hb
    rcases hb with hb | hb
    · obtain ⟨t, -, s, -, hts, h1, h2⟩ := D_bit hb
      have := (Set.one_lt_ncard (fs n)).2 ⟨(_, _, _), W_bit h1 hn, (_, _, _), W_bit h2 hn,
        fun e => hts (by simp only [Prod.mk.injEq] at e; omega)⟩
      simp only [a] at ha
      omega
    · exact hne (E_bit hb)
  · have : a n = 0 := by
      rw [a, Set.ncard_eq_zero (fs n)]
      ext ⟨p, x, y⟩
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨hp, he⟩
      have := hp.two_le
      omega
    omega
