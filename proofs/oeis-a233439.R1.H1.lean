import OMAReductions.R_oeis_a233439_R1

/-! A kernel walk over `P < 27450` carries `c = π(P)` and the pairs `(i, nth Prime i)` met so far, newest
first. At the prime `P = nth Prime c` it zips the first 65 pairs with that list to find `i` with
`p_{i+1} ^ 2 + 4 p_{c+1-i} ^ 2` certified prime by `D`; `n = c + 2`, `k = i + 1`. -/

namespace A233439s

/-- `55000!`, as 55 products of a thousand factors. -/
def F : ℕ := ((List.range 55).map fun b => (List.range' (1000 * b + 1) 1000).prod).prod

theorem dvdF {d : ℕ} (h1 : 1 ≤ d) (h2 : d ≤ 55000) : d ∣ F :=
  (List.dvd_prod (List.mem_range'_1.2 ⟨by omega, by omega⟩ :
    d ∈ List.range' (1000 * ((d - 1) / 1000) + 1) 1000)).trans
    (List.dvd_prod (List.mem_map.2 ⟨_, List.mem_range.2 (by omega), rfl⟩))

theorem cop_prime {q K M : ℕ} (h2 : 2 ≤ q) (hq : q < (K + 1) ^ 2) (hM : ∀ d, 1 ≤ d → d ≤ K → d ∣ M)
    (h : Nat.gcd q M = 1) : q.Prime := by
  by_contra hn
  have h1 := Nat.minFac_sq_le_self (by omega) hn
  have hd := Nat.minFac_prime (show q ≠ 1 by omega)
  have : q.minFac ∣ Nat.gcd q M := Nat.dvd_gcd (Nat.minFac_dvd q) (hM _ hd.pos (by nlinarith))
  rw [h, Nat.dvd_one] at this
  exact hd.one_lt.ne' this

/-- `C q` holds exactly for the primes below `167 ^ 2`. -/
def C (q : ℕ) : Bool := decide (2 ≤ q) && decide (q < 27889) &&
  (Nat.gcd q (Nat.factorial 166) == 1 || decide (q ≤ 166) && Nat.gcd q (q - 1).factorial == 1)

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
  · exact key 166 (by nlinarith) h
  · exact key (q - 1) (by omega) h

theorem C_of_prime {p : ℕ} (hp : p.Prime) (hq : p < 27889) : C p = true := by
  simp only [C, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq]
  have := hp.two_le
  refine ⟨⟨this, hq⟩, ?_⟩
  rcases Nat.lt_or_ge 166 p with h | h
  · exact Or.inl ((Nat.Prime.coprime_iff_not_dvd hp).2 (by rw [hp.dvd_factorial]; omega))
  · exact Or.inr ⟨h, (Nat.Prime.coprime_iff_not_dvd hp).2 (by rw [hp.dvd_factorial]; omega)⟩

/-- A primality certificate for `v < 55001 ^ 2`. -/
def D (v : ℕ) : Bool := decide (2 ≤ v) && (Nat.gcd v F == 1 && decide (v < 3025110001) ||
  decide (v < 55225) && Nat.gcd v (Nat.factorial 234) == 1 || C v)

theorem D_prime {v : ℕ} (h : D v = true) : v.Prime := by
  simp only [D, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨h2, (⟨hg, hl⟩ | ⟨hl, hg⟩) | hC⟩ := h
  · exact cop_prime (K := 55000) h2 (hl.trans_eq (by norm_num)) (fun _ h1 h2 => dvdF h1 h2) hg
  · exact cop_prime (K := 234) h2 (hl.trans_eq (by norm_num)) (fun _ h1 h2 => Nat.dvd_factorial h1 h2) hg
  · exact C_prime hC

theorem stepP {P c : ℕ} (hP : P < 27889) (hc : c = Nat.count Nat.Prime P) :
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

theorem wl_sound : ∀ k P c, P + k ≤ 27889 → c = Nat.count Nat.Prime P →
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

/-- The first 65 primes with their indices. -/
def S : List (ℕ × ℕ) := wl 314 0 0

def go : ℕ → ℕ → ℕ → List (ℕ × ℕ) → Bool
  | 0, _, c, _ => decide (2999 ≤ c)
  | k + 1, P, c, W => if C P = true then
      (decide (c + 2 < 4) || decide (3000 < c + 2) || (S.zip ((c, P) :: W)).any fun e =>
        decide (e.1.1 + e.2.1 = c) && D (e.1.2 ^ 2 + 4 * e.2.2 ^ 2)) &&
      go k (P + 1) (c + 1) ((c, P) :: W)
    else go k (P + 1) c W

theorem go_sound : ∀ k P c W, P + k ≤ 27889 → c = Nat.count Nat.Prime P →
    (∀ e ∈ W, e.2 = Nat.nth Nat.Prime e.1) → go k P c W = true → ∀ j, c ≤ j → 2 ≤ j → j ≤ 2998 →
    ∃ k, 0 < k ∧ k < j + 2 ∧
      (Nat.nth Nat.Prime (k - 1) ^ 2 + 4 * Nat.nth Nat.Prime (j + 2 - k - 1) ^ 2).Prime := by
  intro k
  induction k with
  | zero => intro P c W _ _ _ h j hj _ _; simp only [go, decide_eq_true_eq] at h; omega
  | succ k ih =>
    intro P c W hk hc hW h j hj h2 h3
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
      · exact ih (P + 1) (c + 1) _ (by omega) hc' hW' h.2 j hlt h2 h3
      · have hcj : c = j := by omega
        have h1 := h.1
        simp only [Bool.or_eq_true, decide_eq_true_eq] at h1
        rcases h1 with (h1 | h1) | h1
        · omega
        · omega
        · obtain ⟨⟨s, w⟩, hm, h1⟩ := List.any_eq_true.1 h1
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
          obtain ⟨hsum, hD⟩ := h1
          obtain ⟨hs1, hw1⟩ := List.of_mem_zip hm
          have es := wl_sound 314 0 0 (by norm_num) (Nat.count_zero _).symm s hs1
          have ew := hW' w hw1
          refine ⟨s.1 + 1, by omega, by omega, ?_⟩
          rw [Nat.add_sub_cancel, show j + 2 - (s.1 + 1) - 1 = w.1 by omega, ← es, ← ew]
          exact D_prime hD
    · rw [if_neg hP] at h
      exact ih (P + 1) c W (by omega) (hs.2 hP) hW h j hj h2 h3

set_option maxRecDepth 100000 in
theorem hgo : go 27450 0 0 [] = true := by decide +kernel

end A233439s

open A233439s in
theorem OMA.solution : OMA.R_oeis_a233439_R1.H1 := by
  intro n hn1 hn2
  have := go_sound 27450 0 0 [] (by norm_num) (Nat.count_zero _).symm (by simp) hgo (n - 2)
    (by omega) (by omega) (by omega)
  rwa [show n - 2 + 2 = n by omega] at this
