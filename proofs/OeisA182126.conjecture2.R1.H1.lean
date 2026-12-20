import OMAReductions.R_OeisA182126_conjecture2_R1
import Mathlib

/-! A kernel walk over `P ≤ 10000` carries `c = π(P)` and the pairs `(i, nth Prime i)` met so far, newest first. At the
prime `P = nth Prime c` with `c = k + 2`, `k > 60`, it checks the inequality with the two previous pairs. `C q` holds
exactly for the primes below `101 ^ 2`. -/

namespace A182126s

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

theorem stepP {P c : ℕ} (hP : P < 10201) (hc : c = Nat.count Nat.Prime P) :
    (C P = true → Nat.nth Nat.Prime c = P ∧ c + 1 = Nat.count Nat.Prime (P + 1)) ∧
    (¬ C P = true → c = Nat.count Nat.Prime (P + 1)) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hp := C_prime h
    exact ⟨by rw [hc]; exact Nat.nth_count hp, by rw [Nat.count_succ, if_pos hp, hc]⟩
  · have hp : ¬ P.Prime := fun hp => h (C_of_prime hp hP)
    rw [Nat.count_succ, if_neg hp, hc, Nat.add_zero]

abbrev E := ℕ × ℕ

def chk (P c : ℕ) (W : List E) : Bool :=
  decide (c < 63) || match W with
    | q :: q' :: _ => decide (q.1 + 1 = c) && decide (q'.1 + 2 = c) && decide ((P - q'.2) * (P - q.2) < P)
    | _ => false

def go : ℕ → ℕ → ℕ → List E → Bool
  | 0, _, _, _ => true
  | k + 1, P, c, W => if C P = true then chk P c W && go k (P + 1) (c + 1) ((c, P) :: W) else go k (P + 1) c W

theorem go_sound : ∀ k P c W, P + k ≤ 10201 → c = Nat.count Nat.Prime P →
    (∀ e ∈ W, e.2 = Nat.nth Nat.Prime e.1) → go k P c W = true → ∀ i, c ≤ i + 2 →
    i + 2 < Nat.count Nat.Prime (P + k) → 60 < i → (Nat.nth Nat.Prime (i + 2) - Nat.nth Nat.Prime i) *
      (Nat.nth Nat.Prime (i + 2) - Nat.nth Nat.Prime (i + 1)) < Nat.nth Nat.Prime (i + 2) := by
  intro k
  induction k with
  | zero => intro P c W _ hc _ _ i hi hi2; simp only [Nat.add_zero] at hi2; omega
  | succ k ih =>
    intro P c W hk hc hW h i hi hi2 h60
    have hs := stepP (P := P) (c := c) (by omega) hc
    unfold go at h
    by_cases hP : C P = true
    · rw [if_pos hP, Bool.and_eq_true] at h
      obtain ⟨hn, hc'⟩ := hs.1 hP
      rcases Nat.lt_or_ge c (i + 2) with hlt | hge
      · refine ih (P + 1) (c + 1) _ (by omega) hc' ?_ h.2 i hlt (by rwa [Nat.add_right_comm]) h60
        intro e he
        rcases List.mem_cons.1 he with rfl | he
        · exact hn.symm
        · exact hW e he
      · have h1 := h.1
        unfold chk at h1
        simp only [Bool.or_eq_true, decide_eq_true_eq] at h1
        rcases h1 with h1 | h1
        · omega
        · split at h1
          · rename_i q q' _
            simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
            obtain ⟨⟨hq1, hq2⟩, h1⟩ := h1
            have sq := hW q (by simp)
            have sq' := hW q' (by simp)
            rw [show i + 2 = c by omega, hn, show i + 1 = q.1 by omega, ← sq, show i = q'.1 by omega, ← sq']
            exact h1
          · simp at h1
    · rw [if_neg hP] at h
      exact ih (P + 1) c W (by omega) (hs.2 hP) hW h i hi (by rwa [Nat.add_right_comm]) h60

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem hgo : go 10001 0 0 [] = true := by decide +kernel

end A182126s

open A182126s in
theorem OMA.solution : OMA.R_OeisA182126_conjecture2_R1.H1 := by
  intro k hk hle
  exact go_sound 10001 0 0 [] (by norm_num) (Nat.count_zero _).symm (by simp) hgo k (by omega)
    ((Nat.lt_nth_iff_count_lt (p := Nat.Prime) Nat.infinite_setOfPred_prime).2 (by omega)) hk
