import OMAReductions.R_oeis_a387947_R2_H1_R1

/-! For each odd composite `n` the kernel tries `n = d e` with `e` ascending and primes `s`, taking
`r = s + d t` with `t ≡ (2 - 2 s) d⁻¹ (mod e)` (or every `t ≤ e` when `d` has no inverse mod `e`).
A prime `n` contradicts the hypothesis at `p = n`. `C q` holds exactly for the primes below `55 ^ 2`. -/

namespace A387947s

def C (q : ℕ) : Bool := decide (2 ≤ q) && decide (q < 3025) &&
  (Nat.gcd q (Nat.factorial 54) == 1 || decide (q ≤ 54) && Nat.gcd q (q - 1).factorial == 1)

theorem C_prime {q : ℕ} (h : C q = true) : q.Prime := by
  simp only [C, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at h
  obtain ⟨⟨h0, hq⟩, h⟩ := h
  by_contra hn
  have h2 := Nat.minFac_sq_le_self (by omega) hn
  have hd := Nat.minFac_prime (show q ≠ 1 by omega)
  have h3 := hd.two_le
  have hlt : q.minFac < q := by nlinarith
  have key : ∀ k, q.minFac ≤ k → Nat.gcd q k.factorial = 1 → False := fun k hk hg => by
    have := Nat.dvd_gcd (Nat.minFac_dvd q) (Nat.dvd_factorial hd.pos hk)
    rw [hg, Nat.dvd_one] at this
    exact hd.one_lt.ne' this
  rcases h with h | ⟨-, h⟩
  · exact key 54 (by nlinarith) h
  · exact key (q - 1) (by omega) h

/-- The odd primes below `3001`. -/
def S : List ℕ := (List.range' 3 2998).filter C

/-- An inverse of `d` modulo `e`, or `0`. -/
def inv (d e : ℕ) : ℕ := ((List.range' 1 e).find? fun t => d * t % e == 1).getD 0

def cand (n d e s t : ℕ) : Bool := decide (s < s + d * t) && decide (s + d * t ≤ n) && C (s + d * t) &&
  (s + d * t + s - 2) % e == 0

def W (n : ℕ) : Bool := (List.range' 3 (n - 3)).any fun e => n % e == 0 && decide (2 ≤ n / e) &&
  S.any fun s => cand n (n / e) e s ((2 + 2 * (e - 1) * s) * inv (n / e) e % e) ||
    inv (n / e) e == 0 && (List.range' 1 e).any fun t => cand n (n / e) e s t

def T (lo len : ℕ) : Bool := (List.range' lo len 2).all fun n => C n || W n

set_option maxRecDepth 100000 in
theorem h0 : T 101 725 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h1 : T 1551 725 = true := by decide +kernel

theorem cand_sound {n d e s t : ℕ} (hs : s ∈ S) (h : cand n d e s t = true) :
    ∃ r : ℕ, r.Prime ∧ s.Prime ∧ 2 < s ∧ s < r ∧ r ≤ n ∧ d ∣ r - s ∧ e ∣ r + s - 2 := by
  simp only [cand, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  obtain ⟨hs1, hs2⟩ := List.mem_filter.1 hs
  refine ⟨s + d * t, C_prime h3, C_prime hs2, by rw [List.mem_range'_1] at hs1; omega, h1, h2, ?_,
    Nat.dvd_of_mod_eq_zero h4⟩
  rw [Nat.add_sub_cancel_left]
  exact dvd_mul_right d t

end A387947s

open A387947s in
theorem OMA.solution : OMA.R_oeis_a387947_R2_H1_R1.H1 := by
  intro n hn hodd hyp hn2
  obtain ⟨m, rfl⟩ := hodd
  have hT : C (2 * m + 1) = true ∨ W (2 * m + 1) = true := by
    rw [← Bool.or_eq_true]
    by_cases c : 2 * m + 1 < 1551
    · exact List.all_eq_true.1 h0 _ (List.mem_range'.2 ⟨m - 50, by omega, by omega⟩)
    · exact List.all_eq_true.1 h1 _ (List.mem_range'.2 ⟨m - 775, by omega, by omega⟩)
  rcases hT with hC | hW
  · exact absurd (by rw [Nat.div_self (by omega)]; exact one_dvd _) (hyp _ (C_prime hC) (by omega) dvd_rfl)
  · obtain ⟨e, he, h⟩ := List.any_eq_true.1 hW
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨⟨hd, h2⟩, h⟩ := h
    rw [List.mem_range'_1] at he
    obtain ⟨s, hs, h⟩ := List.any_eq_true.1 h
    rw [Bool.or_eq_true, Bool.and_eq_true] at h
    obtain ⟨t, ht⟩ : ∃ t, cand (2 * m + 1) ((2 * m + 1) / e) e s t = true := by
      rcases h with h | ⟨-, h⟩
      · exact ⟨_, h⟩
      · obtain ⟨t, -, ht⟩ := List.any_eq_true.1 h
        exact ⟨t, ht⟩
    obtain ⟨r, hr, hsp, h3, h4, h5, h6, h7⟩ := cand_sound hs ht
    exact ⟨_, e, r, s, by omega, by omega, (Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hd)).symm, hr, hsp,
      h3, h4, h5, h6, h7⟩
