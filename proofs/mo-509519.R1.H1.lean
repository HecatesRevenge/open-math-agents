import OMAReductions.R_mo_509519_R1

/-! A kernel walk over `P < 104760` carries `c = π(P)`, the pairs `(i, nth Prime i)` met so far (newest first)
and a pair of consecutive entries of largest gap so far. At the prime `P = nth Prime c` it refutes
`IsRecord i ∧ IsRecord (i + 1)` for `i = c - 2`: `gap i` or `gap (i + 1)` is at most that gap, or
`gap (i + 1) ≤ gap i`. `C q` holds exactly for the primes below `324 ^ 2`. -/

open OMA.S_mo_509519

namespace M509519s

def C (q : ℕ) : Bool := decide (2 ≤ q) && decide (q < 104976) &&
  (Nat.gcd q (Nat.factorial 323) == 1 || decide (q ≤ 323) && Nat.gcd q (q - 1).factorial == 1)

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
  · exact key 323 (by nlinarith) h
  · exact key (q - 1) (by omega) h

theorem C_of_prime {p : ℕ} (hp : p.Prime) (hq : p < 104976) : C p = true := by
  simp only [C, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq]
  have := hp.two_le
  refine ⟨⟨this, hq⟩, ?_⟩
  rcases Nat.lt_or_ge 323 p with h | h
  · exact Or.inl ((Nat.Prime.coprime_iff_not_dvd hp).2 (by rw [hp.dvd_factorial]; omega))
  · exact Or.inr ⟨h, (Nat.Prime.coprime_iff_not_dvd hp).2 (by rw [hp.dvd_factorial]; omega)⟩

theorem stepP {P c : ℕ} (hP : P < 104976) (hc : c = Nat.count Nat.Prime P) :
    (C P = true → Nat.nth Nat.Prime c = P ∧ c + 1 = Nat.count Nat.Prime (P + 1)) ∧
    (¬ C P = true → c = Nat.count Nat.Prime (P + 1)) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hp := C_prime h
    exact ⟨by rw [hc]; exact Nat.nth_count hp, by rw [Nat.count_succ, if_pos hp, hc]⟩
  · have hp : ¬ P.Prime := fun hp => h (C_of_prime hp hP)
    rw [Nat.count_succ, if_neg hp, hc, Nat.add_zero]

abbrev E := ℕ × ℕ

def chk (P c : ℕ) (W : List E) (B : Option (E × E)) : Bool :=
  decide (c < 4) || decide (10001 < c) || match W, B with
    | q :: q' :: _, some b => decide (b.2.1 = b.1.1 + 1) && decide (b.1.1 + 2 < c) && decide (q.1 + 1 = c) &&
        decide (q'.1 + 2 = c) && (decide (q.2 - q'.2 ≤ b.2.2 - b.1.2) || decide (P - q.2 ≤ b.2.2 - b.1.2) ||
          decide (P - q.2 ≤ q.2 - q'.2))
    | _, _ => false

def upd (W : List E) (B : Option (E × E)) : Option (E × E) := match W, B with
  | q :: q' :: _, some b => if q.2 - q'.2 ≤ b.2.2 - b.1.2 then some b else some (q', q)
  | q :: q' :: _, none => some (q', q)
  | _, _ => B

def go : ℕ → ℕ → ℕ → List E → Option (E × E) → Bool
  | 0, _, c, _, _ => decide (10002 ≤ c)
  | k + 1, P, c, W, B => if C P = true then chk P c W B && go k (P + 1) (c + 1) ((c, P) :: W) (upd W B)
      else go k (P + 1) c W B

def Sd (e : E) : Prop := e.2 = Nat.nth Nat.Prime e.1

theorem upd_sound {W : List E} {B : Option (E × E)} (hW : ∀ e ∈ W, Sd e)
    (hB : ∀ b, B = some b → Sd b.1 ∧ Sd b.2) : ∀ b, upd W B = some b → Sd b.1 ∧ Sd b.2 := by
  intro b h
  unfold upd at h
  split at h
  · split_ifs at h
    · exact hB b (by simpa using h)
    · cases h; exact ⟨hW _ (by simp), hW _ (by simp)⟩
  · cases h; exact ⟨hW _ (by simp), hW _ (by simp)⟩
  · exact hB b h

theorem go_sound : ∀ k P c W B, P + k ≤ 104976 → c = Nat.count Nat.Prime P → (∀ e ∈ W, Sd e) →
    (∀ b, B = some b → Sd b.1 ∧ Sd b.2) → go k P c W B = true → ∀ i, c ≤ i + 2 → 2 ≤ i → i ≤ 9999 →
    ¬ (IsRecord i ∧ IsRecord (i + 1)) := by
  intro k
  induction k with
  | zero => intro P c W B _ _ _ _ h i hi _ _; simp only [go, decide_eq_true_eq] at h; omega
  | succ k ih =>
    intro P c W B hk hc hW hB h i hi h2 h3
    have hs := stepP (P := P) (c := c) (by omega) hc
    unfold go at h
    by_cases hP : C P = true
    · rw [if_pos hP, Bool.and_eq_true] at h
      obtain ⟨hn, hc'⟩ := hs.1 hP
      have hW' : ∀ e ∈ (c, P) :: W, Sd e := by
        intro e he
        rcases List.mem_cons.1 he with rfl | he
        · exact hn.symm
        · exact hW e he
      rcases Nat.lt_or_ge c (i + 2) with hlt | hge
      · exact ih (P + 1) (c + 1) _ _ (by omega) hc' hW' (upd_sound hW hB) h.2 i hlt h2 h3
      · have h1 := h.1
        unfold chk at h1
        simp only [Bool.or_eq_true, decide_eq_true_eq] at h1
        rcases h1 with (h1 | h1) | h1
        · omega
        · omega
        · split at h1
          · rename_i q q' _ b
            simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h1
            obtain ⟨⟨⟨⟨hb1, hb2⟩, hq1⟩, hq2⟩, h1⟩ := h1
            obtain ⟨sb1, sb2⟩ := hB b rfl
            have sq := hW q (by simp)
            have sq' := hW q' (by simp)
            unfold Sd at sb1 sb2 sq sq'
            rw [hb1] at sb2
            have e1 : gap b.1.1 = b.2.2 - b.1.2 := by unfold gap; rw [sb2, sb1]
            have e2 : gap i = q.2 - q'.2 := by
              unfold gap; rw [sq, sq', show q.1 = i + 1 by omega, show q'.1 = i by omega]
            have e3 : gap (i + 1) = P - q.2 := by
              unfold gap; rw [sq, ← hn, show q.1 = i + 1 by omega, show c = i + 1 + 1 by omega]
            rintro ⟨r1, r2⟩
            have g1 := r1 b.1.1 (by omega)
            have g2 := r2 b.1.1 (by omega)
            have g3 := r2 i (by omega)
            rw [e1, e2] at g1
            rw [e1, e3] at g2
            rw [e2, e3] at g3
            omega
          · simp at h1
    · rw [if_neg hP] at h
      exact ih (P + 1) c W B (by omega) (hs.2 hP) hW hB h i hi h2 h3

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem hgo : go 104760 0 0 [] none = true := by decide +kernel

end M509519s

open M509519s in
theorem OMA.solution : OMA.R_mo_509519_R1.H1 := by
  intro i hi h3
  have h2 : 2 ≤ i := by
    by_contra hc
    interval_cases i
    · rw [Nat.nth_prime_zero_eq_two] at h3; omega
    · rw [Nat.nth_prime_one_eq_three] at h3; omega
  exact go_sound 104760 0 0 [] none (by norm_num) (Nat.count_zero _).symm (by simp) (by simp) hgo i
    (by omega) h2 (by omega)
