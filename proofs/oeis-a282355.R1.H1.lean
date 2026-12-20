import OMAReductions.R_oeis_a282355_R1

/-! A kernel walk over `P < 3600`, carrying `c = Nat.count Nat.Prime P`, lists the pairs `(j, P)` with `j` prime
and `P = nth Prime (j - 1)`; for each `n` a search finds a pair with `n - P = p * q` (`p` the least divisor).
`C q` holds exactly for the primes below `101 ^ 2`. -/

namespace A282355s

def C (q : ℕ) : Bool := decide (2 ≤ q) && decide (q < 10201) &&
  (Nat.gcd q (Nat.factorial 100) == 1 || decide (q ≤ 100) && Nat.gcd q (q - 1).factorial == 1)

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
  · exact key 100 (by nlinarith) h
  · exact key (q - 1) (by omega) h

theorem C_of_prime {p : ℕ} (hp : p.Prime) (hq : p < 10201) : C p = true := by
  simp only [C, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq]
  have := hp.two_le
  refine ⟨⟨this, hq⟩, ?_⟩
  rcases Nat.lt_or_ge 100 p with h | h
  · exact Or.inl ((Nat.Prime.coprime_iff_not_dvd hp).2 (by rw [hp.dvd_factorial]; omega))
  · exact Or.inr ⟨h, (Nat.Prime.coprime_iff_not_dvd hp).2 (by rw [hp.dvd_factorial]; omega)⟩

def walk : ℕ → ℕ → ℕ → List (ℕ × ℕ)
  | 0, _, _ => []
  | k + 1, P, c => if C P = true then
      (if C (c + 1) = true then (c + 1, P) :: walk k (P + 1) (c + 1) else walk k (P + 1) (c + 1))
    else walk k (P + 1) c

theorem walk_sound : ∀ k P c, P + k ≤ 10201 → c = Nat.count Nat.Prime P → ∀ e ∈ walk k P c,
    e.1.Prime ∧ Nat.nth Nat.Prime (e.1 - 1) = e.2 := by
  intro k
  induction k with
  | zero => intro P c _ _ e he; simp [walk] at he
  | succ k ih =>
    intro P c hk hc e he
    unfold walk at he
    by_cases hP : C P = true
    · have hp := C_prime hP
      have hc' : c + 1 = Nat.count Nat.Prime (P + 1) := by rw [Nat.count_succ, if_pos hp, hc]
      rw [if_pos hP] at he
      split_ifs at he with hj
      · rcases List.mem_cons.1 he with rfl | he
        · exact ⟨C_prime hj, by rw [Nat.add_sub_cancel, hc]; exact Nat.nth_count hp⟩
        · exact ih (P + 1) (c + 1) (by omega) hc' e he
      · exact ih (P + 1) (c + 1) (by omega) hc' e he
    · have hp : ¬ P.Prime := fun h => hP (C_of_prime h (by omega))
      have hc' : c = Nat.count Nat.Prime (P + 1) := by rw [Nat.count_succ, if_neg hp, hc, Nat.add_zero]
      rw [if_neg hP] at he
      exact ih (P + 1) c (by omega) hc' e he

def L : List (ℕ × ℕ) := walk 3600 0 0

def S (v : ℕ) : Bool := match (List.range' 2 99).find? fun p => v % p == 0 with
  | some p => C p && C (v / p)
  | none => false

theorem S_sound {v : ℕ} (h : S v = true) : ∃ p q, p.Prime ∧ q.Prime ∧ v = p * q := by
  unfold S at h
  split at h
  · rename_i p hp
    rw [Bool.and_eq_true] at h
    have hd := List.find?_some hp
    rw [beq_iff_eq] at hd
    exact ⟨p, v / p, C_prime h.1, C_prime h.2, (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hd)).symm⟩
  · simp at h

def T (lo len : ℕ) : Bool := (List.range' lo len).all fun n => L.any fun e => decide (e.2 < n) && S (n - e.2)

set_option maxRecDepth 100000 in
theorem h0 : T 528 2369 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h1 : T 2897 2368 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h2 : T 5265 2368 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h3 : T 7633 2368 = true := by decide +kernel

theorem key {lo len n : ℕ} (hT : T lo len = true) (hl : lo ≤ n) (hn : n < lo + len) :
    ∃ j p q : ℕ, j.Prime ∧ p.Prime ∧ q.Prime ∧ n = Nat.nth Nat.Prime (j - 1) + p * q := by
  obtain ⟨e, he, h⟩ := List.any_eq_true.1 (List.all_eq_true.1 hT n (List.mem_range'_1.2 ⟨hl, hn⟩))
  rw [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hj, hnth⟩ := walk_sound 3600 0 0 (by norm_num) (Nat.count_zero _).symm e he
  obtain ⟨p, q, hp, hq, hv⟩ := S_sound h.2
  exact ⟨e.1, p, q, hj, hp, hq, by rw [hnth, ← hv]; omega⟩

end A282355s

open A282355s in
theorem OMA.solution : OMA.R_oeis_a282355_R1.H1 := by
  intro n hn1 hn2
  by_cases c1 : n < 2897
  · exact key h0 (by omega) c1
  by_cases c2 : n < 5265
  · exact key h1 (by omega) c2
  by_cases c3 : n < 7633
  · exact key h2 (by omega) c3
  exact key h3 (by omega) (by omega)
