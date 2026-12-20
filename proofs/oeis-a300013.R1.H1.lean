import OMAReductions.R_oeis_a300013_R1

/-! `PM` has bit `v` only for `C v` (prime below `142 ^ 2`); `nx (p + 1) 100` is the first `q > p` with
`C q`, so it is `nextPrime p`. Bit `v` of `Y p` says `C p`, `C q`, and that `v - p` and `v + 2 - q` are in
`PM`; the kernel checks that every `2 n`, `2 ≤ n ≤ 10000`, is a bit of the union of the `Y p`. -/

namespace A300013s

open OMA.S_oeis_a300013

def F : ℕ := Nat.factorial 141

def C (q : ℕ) : Bool :=
  decide (2 ≤ q) && (Nat.gcd q F == 1 || decide (q ≤ 141) && Nat.gcd q (q - 1).factorial == 1)

theorem C_prime {q : ℕ} (h : C q = true) (hq : q < 20164) : q.Prime := by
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
  · exact key 141 (by nlinarith) h
  · exact key (q - 1) (by omega) h

theorem C_of_prime {p : ℕ} (hp : p.Prime) : C p = true := by
  simp only [C, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq]
  have := hp.two_le
  refine ⟨this, ?_⟩
  rcases Nat.lt_or_ge 141 p with h | h
  · have : Nat.Coprime p (Nat.factorial 141) :=
      (Nat.Prime.coprime_iff_not_dvd hp).2 (by rw [hp.dvd_factorial]; omega)
    exact Or.inl this
  · have : Nat.Coprime p (Nat.factorial (p - 1)) :=
      (Nat.Prime.coprime_iff_not_dvd hp).2 (by rw [hp.dvd_factorial]; omega)
    exact Or.inr ⟨h, this⟩

def nx : ℕ → ℕ → ℕ
  | r, 0 => r
  | r, k + 1 => bif C r then r else nx (r + 1) k

theorem nx_spec : ∀ k r, r ≤ nx r k ∧ ∀ s, r ≤ s → s < nx r k → C s = false
  | 0, r => ⟨le_rfl, fun s h1 h2 => by simp [nx] at h2; omega⟩
  | k + 1, r => by
    cases hc : C r
    · have := nx_spec k (r + 1)
      simp only [nx, hc, cond_false]
      refine ⟨by omega, fun s h1 h2 => ?_⟩
      rcases Nat.eq_or_lt_of_le h1 with rfl | h1
      · exact hc
      · exact this.2 s h1 h2
    · simp only [nx, hc, cond_true]
      exact ⟨le_rfl, fun s h1 h2 => by omega⟩

def PB (b : ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => PB b i ||| bif C (256 * b + i) then 2 ^ i else 0

def PM' : ℕ → ℕ
  | 0 => 0
  | b + 1 => PM' b ||| (PB b 256 <<< (256 * b))

def PM : ℕ := PM' 79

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

def Y (p : ℕ) : ℕ :=
  bif C p && C (nx (p + 1) 100) then (PM <<< p) &&& (PM <<< (nx (p + 1) 100 - 2)) else 0

theorem Y_bit {p v : ℕ} (h : (Y p).testBit v = true) : C p = true ∧ C (nx (p + 1) 100) = true ∧
    p ≤ v ∧ C (v - p) = true ∧ nx (p + 1) 100 - 2 ≤ v ∧ C (v - (nx (p + 1) 100 - 2)) = true := by
  unfold Y at h
  cases hc : (C p && C (nx (p + 1) 100)) <;> rw [hc] at h
  · simp at h
  · simp only [cond_true, Nat.testBit_and, Nat.testBit_shiftLeft, Bool.and_eq_true,
      decide_eq_true_eq] at h hc
    exact ⟨hc.1, hc.2, h.1.1, PM'_bit _ _ h.1.2, h.2.1, PM'_bit _ _ h.2.2⟩

def AB (b : ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => AB b i ||| Y (256 * b + i)

def AC : ℕ → ℕ
  | 0 => 0
  | b + 1 => AC b ||| AB b 256

theorem AB_bit (b v : ℕ) : ∀ k, (AB b k).testBit v = true → ∃ p, (Y p).testBit v = true
  | 0, h => by simp [AB] at h
  | k + 1, h => by
    rw [AB, Nat.testBit_or, Bool.or_eq_true] at h
    exact h.elim (AB_bit b v k) fun h => ⟨_, h⟩

theorem AC_bit (v : ℕ) : ∀ c, (AC c).testBit v = true → ∃ p, (Y p).testBit v = true
  | 0, h => by simp [AC] at h
  | c + 1, h => by
    rw [AC, Nat.testBit_or, Bool.or_eq_true] at h
    exact h.elim (AC_bit v c) (AB_bit c v 256)

set_option maxRecDepth 100000 in
theorem hc : (List.range' 2 9999).all (fun n => (AC 79).testBit (2 * n)) = true := by decide +kernel

end A300013s

open OMA.S_oeis_a300013 A300013s in
theorem OMA.solution : OMA.R_oeis_a300013_R1.H1 := by
  intro n h1 hn
  obtain ⟨p, h⟩ := AC_bit _ 79 (List.all_eq_true.1 hc n (List.mem_range'_1.2 ⟨by omega, by omega⟩))
  obtain ⟨hp, hq, hpv, hr, hqv, hs⟩ := Y_bit h
  have hnx := nx_spec 100 (p + 1)
  generalize nx (p + 1) 100 = q at hq hqv hs hnx
  have hq' : q.Prime := C_prime hq (by omega)
  have he : nextPrime p = q := by
    rw [nextPrime, Nat.find_eq_iff]
    refine ⟨⟨hnx.1, hq'⟩, fun r hr ⟨h1, h2⟩ => ?_⟩
    have := hnx.2 r h1 hr
    rw [C_of_prime h2] at this
    exact absurd this (by decide)
  have hfin : {p : ℕ | p.Prime ∧ (2 * n - p).Prime ∧ (2 * n + 2 - nextPrime p).Prime}.Finite :=
    (Finset.finite_toSet (Finset.range (2 * n))).subset fun p hp => by
      have := hp.2.1.two_le
      simp only [Finset.coe_range, Set.mem_Iio]
      omega
  have hp' : p.Prime := C_prime hp (by omega)
  have := hp'.two_le
  have hr' : (2 * n - p).Prime := C_prime hr (by omega)
  have hs' : (2 * n + 2 - nextPrime p).Prime := by
    rw [he, show 2 * n + 2 - q = 2 * n - (q - 2) by omega]
    exact C_prime hs (by omega)
  exact (Set.ncard_pos hfin).2 ⟨p, hp', hr', hs'⟩
