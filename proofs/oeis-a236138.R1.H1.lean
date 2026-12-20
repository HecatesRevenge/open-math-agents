import OMAReductions.R_oeis_a236138_R1

/-! A kernel walk lists `(i, nth Prime i)` for the primes below `4970`; from it `good` collects the `p < 667`
satisfying the three primality conditions. For each `n` the kernel zips the totient table `(m, φ m)` with its
first `n - 1` entries reversed, so each pair is `(k, n - k)`, and finds one with
`(3 φ k + φ (n - k)) / 3 - 1 ∈ good`. `C q` holds exactly for the primes below `71 ^ 2`. -/

namespace A236138s

open OMA.S_oeis_a236138

def C (q : ℕ) : Bool := decide (2 ≤ q) && decide (q < 5041) &&
  (Nat.gcd q (Nat.factorial 70) == 1 || decide (q ≤ 70) && Nat.gcd q (q - 1).factorial == 1)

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
  · exact key 70 (by nlinarith) h
  · exact key (q - 1) (by omega) h

theorem C_of_prime {p : ℕ} (hp : p.Prime) (hq : p < 5041) : C p = true := by
  simp only [C, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq]
  have := hp.two_le
  refine ⟨⟨this, hq⟩, ?_⟩
  rcases Nat.lt_or_ge 70 p with h | h
  · exact Or.inl ((Nat.Prime.coprime_iff_not_dvd hp).2 (by rw [hp.dvd_factorial]; omega))
  · exact Or.inr ⟨h, (Nat.Prime.coprime_iff_not_dvd hp).2 (by rw [hp.dvd_factorial]; omega)⟩

theorem stepP {P c : ℕ} (hP : P < 5041) (hc : c = Nat.count Nat.Prime P) :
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

theorem wl_sound : ∀ k P c, P + k ≤ 5041 → c = Nat.count Nat.Prime P →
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

def look (i : ℕ) : Option (ℕ × ℕ) := (wl 4970 0 0).find? fun e => e.1 == i

theorem look_sound {i : ℕ} {e : ℕ × ℕ} (h : look i = some e) : e.2 = Nat.nth Nat.Prime i := by
  have h1 := List.find?_some h
  rw [beq_iff_eq] at h1
  rw [wl_sound 4970 0 0 (by norm_num) (Nat.count_zero _).symm e (List.mem_of_find?_eq_some h), h1]

def goodP (p : ℕ) : Bool := C p && (look (p - 2)).any fun a => (look ((p - 1) / 2 - 1)).any fun b =>
  C (a.2 - (p - 1)) && C (a.2 - 2 * b.2)

def good : List ℕ := (List.range' 2 665).filter goodP

theorem good_sound {p : ℕ} (h : p ∈ good) :
    p.Prime ∧ (pr (p - 1) - (p - 1)).Prime ∧ (pr (p - 1) - 2 * pr ((p - 1) / 2)).Prime := by
  have h := (List.mem_filter.1 h).2
  simp only [goodP, Bool.and_eq_true, Option.any_eq_true] at h
  obtain ⟨hp, a, ha, b, hb, h1, h2⟩ := h
  unfold pr
  rw [show p - 1 - 1 = p - 2 by omega, ← look_sound ha, ← look_sound hb]
  exact ⟨C_prime hp, C_prime h1, C_prime h2⟩

/-- The totients of `1, …, 499`. -/
def Φ : List (ℕ × ℕ) := (List.range' 1 499).map fun m => (m, Nat.totient m)

theorem Φ_sound {e : ℕ × ℕ} (h : e ∈ Φ) : 1 ≤ e.1 ∧ e.2 = Nat.totient e.1 := by
  obtain ⟨m, hm, rfl⟩ := List.mem_map.1 h
  exact ⟨(List.mem_range'_1.1 hm).1, rfl⟩

def T (lo len : ℕ) : Bool := (List.range' lo len).all fun n =>
  (Φ.zip (Φ.take (n - 1)).reverse).any fun e => decide (e.1.1 + e.2.1 = n) &&
    (3 * e.1.2 + e.2.2) % 3 == 0 && good.contains ((3 * e.1.2 + e.2.2) / 3 - 1)

set_option maxRecDepth 100000 in
theorem h0 : T 74 216 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h1 : T 290 211 = true := by decide +kernel

theorem key {lo len n : ℕ} (hT : T lo len = true) (hl : lo ≤ n) (hn : n < lo + len) :
    ∃ k p : ℕ, 0 < k ∧ k < n ∧ 3 * (p + 1) = 3 * Nat.totient k + Nat.totient (n - k) ∧ p.Prime ∧
      (pr (p - 1) - (p - 1)).Prime ∧ (pr (p - 1) - 2 * pr ((p - 1) / 2)).Prime := by
  obtain ⟨⟨a, b⟩, hm, h⟩ := List.any_eq_true.1 (List.all_eq_true.1 hT n (List.mem_range'_1.2 ⟨hl, hn⟩))
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.contains_iff_mem] at h
  obtain ⟨⟨hs, h3⟩, hg⟩ := h
  obtain ⟨ha, hb⟩ := List.of_mem_zip hm
  obtain ⟨a1, ea⟩ := Φ_sound ha
  obtain ⟨b1, eb⟩ := Φ_sound (List.mem_of_mem_take (List.mem_reverse.1 hb))
  have hgood := good_sound hg
  have h2 := hgood.1.two_le
  refine ⟨a.1, (3 * a.2 + b.2) / 3 - 1, by omega, by omega, ?_, hgood⟩
  rw [← ea, show n - a.1 = b.1 by omega, ← eb]
  omega

end A236138s

open A236138s in
theorem OMA.solution : OMA.R_oeis_a236138_R1.H1 := by
  intro n hn1 hn2
  by_cases c : n < 290
  · exact key h0 (by omega) c
  · exact key h1 (by omega) (by omega)
