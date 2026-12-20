import OMAReductions.R_oeis_a236541_R1

/-! A kernel walk over `P < 59358` carries `c = π(P)` and the pairs `(i, nth Prime i)` met so far, newest
first. At the prime `P = nth Prime c` with `c = 2 n - 2` it zips the first 450 pairs with that list, giving
`k = i + 1` and `m = 2 n - k`, and checks `prime k + m` and `k + prime m` with `C`, exact below `251 ^ 2`. -/

namespace A236541s

def C (q : ℕ) : Bool := decide (2 ≤ q) && decide (q < 63001) &&
  (Nat.gcd q (Nat.factorial 250) == 1 || decide (q ≤ 250) && Nat.gcd q (q - 1).factorial == 1)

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
  · exact key 250 (by nlinarith) h
  · exact key (q - 1) (by omega) h

theorem C_of_prime {p : ℕ} (hp : p.Prime) (hq : p < 63001) : C p = true := by
  simp only [C, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq]
  have := hp.two_le
  refine ⟨⟨this, hq⟩, ?_⟩
  rcases Nat.lt_or_ge 250 p with h | h
  · exact Or.inl ((Nat.Prime.coprime_iff_not_dvd hp).2 (by rw [hp.dvd_factorial]; omega))
  · exact Or.inr ⟨h, (Nat.Prime.coprime_iff_not_dvd hp).2 (by rw [hp.dvd_factorial]; omega)⟩

theorem stepP {P c : ℕ} (hP : P < 63001) (hc : c = Nat.count Nat.Prime P) :
    (C P = true → Nat.nth Nat.Prime c = P ∧ c + 1 = Nat.count Nat.Prime (P + 1)) ∧
    (¬ C P = true → c = Nat.count Nat.Prime (P + 1)) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hp := C_prime h
    exact ⟨by rw [hc]; exact Nat.nth_count hp, by rw [Nat.count_succ, if_pos hp, hc]⟩
  · have hp : ¬ P.Prime := fun hp => h (C_of_prime hp hP)
    rw [Nat.count_succ, if_neg hp, hc, Nat.add_zero]

def wl : ℕ → ℕ → ℕ → List (ℕ × ℕ)
  | 0, _, _ => []
  | k + 1, P, c => if C P = true then (c, P) :: wl k (P + 1) (c + 1) else wl k (P + 1) c

theorem wl_sound : ∀ k P c, P + k ≤ 63001 → c = Nat.count Nat.Prime P →
    ∀ e ∈ wl k P c, e.2 = Nat.nth Nat.Prime e.1 := by
  intro k
  induction k with
  | zero => intro P c _ _ e he; simp [wl] at he
  | succ k ih =>
    intro P c hk hc e he
    have hs := stepP (P := P) (c := c) (by omega) hc
    unfold wl at he
    by_cases hP : C P = true
    · rw [if_pos hP] at he
      rcases List.mem_cons.1 he with rfl | he
      · exact (hs.1 hP).1.symm
      · exact ih (P + 1) (c + 1) (by omega) (hs.1 hP).2 e he
    · rw [if_neg hP] at he
      exact ih (P + 1) c (by omega) (hs.2 hP) e he

/-- The first 450 primes with their indices. -/
def S : List (ℕ × ℕ) := wl 3182 0 0

def go : ℕ → ℕ → ℕ → List (ℕ × ℕ) → Bool
  | 0, _, c, _ => decide (5999 ≤ c)
  | k + 1, P, c, W => if C P = true then
      (decide (c % 2 = 1) || decide (c < 62) || decide (5998 < c) ||
        (S.zip ((c, P) :: W)).any fun e => decide (e.1.1 + e.2.1 = c) && decide (e.1.1 ≤ e.2.1) &&
          C (e.1.2 + (e.2.1 + 1)) && C (e.1.1 + 1 + e.2.2)) &&
      go k (P + 1) (c + 1) ((c, P) :: W)
    else go k (P + 1) c W

theorem go_sound : ∀ k P c W, P + k ≤ 63001 → c = Nat.count Nat.Prime P →
    (∀ e ∈ W, e.2 = Nat.nth Nat.Prime e.1) → go k P c W = true → ∀ j, c ≤ j → j % 2 = 0 → 62 ≤ j →
    j ≤ 5998 → ∃ k m : ℕ, 0 < k ∧ k ≤ m ∧ k + m = j + 2 ∧ (Nat.nth Nat.Prime (k - 1) + m).Prime ∧
      (k + Nat.nth Nat.Prime (m - 1)).Prime := by
  intro k
  induction k with
  | zero => intro P c W _ _ _ h j hj _ _ _; simp only [go, decide_eq_true_eq] at h; omega
  | succ k ih =>
    intro P c W hk hc hW h j hj h0 h2 h3
    have hs := stepP (P := P) (c := c) (by omega) hc
    unfold go at h
    by_cases hP : C P = true
    · rw [if_pos hP, Bool.and_eq_true] at h
      obtain ⟨hn, hc'⟩ := hs.1 hP
      have hW' : ∀ e ∈ (c, P) :: W, e.2 = Nat.nth Nat.Prime e.1 := by
        intro e he
        rcases List.mem_cons.1 he with rfl | he
        · exact hn.symm
        · exact hW e he
      rcases Nat.lt_or_ge c j with hlt | hge
      · exact ih (P + 1) (c + 1) _ (by omega) hc' hW' h.2 j hlt h0 h2 h3
      · have hcj : c = j := by omega
        have h1 := h.1
        simp only [Bool.or_eq_true, decide_eq_true_eq] at h1
        rcases h1 with ((h1 | h1) | h1) | h1
        · omega
        · omega
        · omega
        · obtain ⟨⟨s, w⟩, hm, h1⟩ := List.any_eq_true.1 h1
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
          obtain ⟨⟨⟨hsum, hle⟩, hc1⟩, hc2⟩ := h1
          obtain ⟨hs1, hw1⟩ := List.of_mem_zip hm
          have es := wl_sound 3182 0 0 (by norm_num) (Nat.count_zero _).symm s hs1
          have ew := hW' w hw1
          refine ⟨s.1 + 1, w.1 + 1, by omega, by omega, by omega, ?_, ?_⟩
          · rw [Nat.add_sub_cancel, ← es]
            exact C_prime hc1
          · rw [Nat.add_sub_cancel, ← ew]
            exact C_prime hc2
    · rw [if_neg hP] at h
      exact ih (P + 1) c W (by omega) (hs.2 hP) hW h j hj h0 h2 h3

set_option maxRecDepth 100000 in
theorem hgo : go 59358 0 0 [] = true := by decide +kernel

end A236541s

open A236541s in
theorem OMA.solution : OMA.R_oeis_a236541_R1.H1 := by
  intro n hn1 hn2
  have := go_sound 59358 0 0 [] (by norm_num) (Nat.count_zero _).symm (by simp) hgo (2 * n - 2)
    (by omega) (by omega) (by omega) (by omega)
  rwa [show 2 * n - 2 + 2 = 2 * n by omega] at this
