import OMAReductions.R_oeis_a373421_R1_H2_R1
-- Credit: @LordMike (`U` from the project kernel toolkit, KT_Tools)

/-! If `N`, `M` are practical, `N ∣ M`, `1 < q ≤ N + 1` and `q` is coprime to `N`, then `M * q` is
practical: write `t = q * s + r` with `s ≤ M` (divisors of `M`, times `q`) and `r < q` (divisors of
`N`, never multiples of `q`). The bits of `G 4 1 2` are numbers built from `1` this way, and ten more
are checked by a subset-sum bitset over their divisors. Shifting by all pentagonal numbers covers
`(2671, 98000]`. -/

namespace A373421s
open OMA.S_oeis_a373421

def U (f : ℕ → ℕ) : List ℕ → ℕ
  | [] => 0
  | a :: l => f a ||| U f l

theorem U_bit (f : ℕ → ℕ) (i : ℕ) : ∀ l, (U f l).testBit i = true → ∃ a ∈ l, (f a).testBit i = true
  | [] => by simp [U]
  | a :: l => by
    rw [U, Nat.testBit_or, Bool.or_eq_true]
    rintro (h | h)
    · exact ⟨a, by simp, h⟩
    · obtain ⟨b, hb, h⟩ := U_bit f i l h
      exact ⟨b, by simp [hb], h⟩

theorem bs {N M q : ℕ} (hN : IsPractical N) (hM : IsPractical M) (hNM : N ∣ M) (hq : 1 < q)
    (hqN : q ≤ N + 1) (hc : Nat.Coprime q N) : IsPractical (M * q) := by
  obtain ⟨-, hNp⟩ := hN
  obtain ⟨hM0, hMp⟩ := hM
  refine ⟨Nat.mul_pos hM0 (by omega), fun t ht => ?_⟩
  obtain ⟨D1, h1, e1⟩ := hMp (t / q) (Nat.div_le_of_le_mul (by rw [mul_comm]; exact ht))
  obtain ⟨D2, h2, e2⟩ := hNp (t % q) (by have := Nat.mod_lt t (by omega : 0 < q); omega)
  refine ⟨D2 ∪ D1.image (q * ·), fun x hx => ?_, ?_⟩
  · rw [Nat.mem_divisors]
    refine ⟨?_, by positivity⟩
    rcases Finset.mem_union.1 hx with hx | hx
    · exact (Nat.dvd_of_mem_divisors (h2 hx)).trans (hNM.trans (dvd_mul_right M q))
    · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 hx
      rw [mul_comm M q]
      exact mul_dvd_mul_left q (Nat.dvd_of_mem_divisors (h1 hd))
  · rw [Finset.sum_union, Finset.sum_image, ← Finset.mul_sum, e1, e2, Nat.mod_add_div]
    · intro a _ b _ h
      exact Nat.eq_of_mul_eq_mul_left (by omega) h
    · rw [Finset.disjoint_left]
      intro x hx hx'
      obtain ⟨d, -, rfl⟩ := Finset.mem_image.1 hx'
      have := hc.eq_one_of_dvd ((dvd_mul_right q d).trans (Nat.dvd_of_mem_divisors (h2 hx)))
      omega

theorem bp {N q : ℕ} (hN : IsPractical N) (hq : 1 < q) (hqN : q ≤ N + 1) (hc : Nat.Coprime q N) :
    ∀ e, IsPractical (N * q ^ e)
  | 0 => by simpa using hN
  | e + 1 => by
    rw [pow_succ, ← mul_assoc]
    exact bs hN (bp hN hq hqN hc e) (dvd_mul_right N _) hq hqN hc

def X : ℕ := 98000

def E (g : ℕ → ℕ) (q : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, M => bif decide (M ≤ X) then 2 ^ M ||| g M ||| E g q k (M * q) else 0

theorem E_bit (g : ℕ → ℕ) (q x : ℕ) :
    ∀ k M, (E g q k M).testBit x = true → ∃ j, x = M * q ^ j ∨ (g (M * q ^ j)).testBit x = true
  | 0, M, h => by simp [E] at h
  | k + 1, M, h => by
    unfold E at h
    cases hM : decide (M ≤ X) <;> simp only [hM, cond_false, cond_true, Nat.zero_testBit,
      Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq] at h
    · exact absurd h (by simp)
    rcases h with (h | h) | h
    · exact ⟨0, Or.inl (by simp [h])⟩
    · exact ⟨0, Or.inr (by simpa using h)⟩
    · obtain ⟨j, hj⟩ := E_bit g q x k (M * q) h
      exact ⟨j + 1, by rwa [pow_succ', ← mul_assoc]⟩

def G : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | f + 1, N, lo => U (fun q => bif Nat.gcd q N == 1 then E (fun M => G f M (q + 1)) q 17 (N * q)
      else 0) (List.range' lo (min (N + 1) (X / N) + 1 - lo))

theorem G_sound : ∀ f N lo x, IsPractical N → 2 ≤ lo → (G f N lo).testBit x = true → IsPractical x
  | 0, _, _, _, _, _, h => by simp [G] at h
  | f + 1, N, lo, x, hN, hlo, h => by
    obtain ⟨q, hq, h⟩ := U_bit _ _ _ h
    rw [List.mem_range'_1] at hq
    cases hc : Nat.gcd q N == 1 <;> simp only [hc, cond_false, cond_true, Nat.zero_testBit] at h
    · exact absurd h (by simp)
    have hc' : Nat.Coprime q N := by simpa using hc
    obtain ⟨j, hj | hj⟩ := E_bit _ q x 17 (N * q) h
    · rw [hj, mul_assoc, ← pow_succ']
      exact bp hN (by omega) (by omega) hc' _
    · rw [mul_assoc, ← pow_succ'] at hj
      exact G_sound f _ (q + 1) x (bp hN (by omega) (by omega) hc' _) (by omega) hj

def SS : List ℕ → ℕ
  | [] => 1
  | d :: l => SS l ||| (SS l <<< d)

theorem SS_bit : ∀ l : List ℕ, l.Nodup → ∀ m, (SS l).testBit m = true → ∃ s ⊆ l.toFinset, ∑ i ∈ s, i = m
  | [], _, m, h => by
    rw [SS, show (1 : ℕ) = 2 ^ 0 from rfl, Nat.testBit_two_pow] at h
    exact ⟨∅, by simp, by simpa using of_decide_eq_true h⟩
  | d :: l, hn, m, h => by
    rw [List.nodup_cons] at hn
    rw [SS, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft, Bool.and_eq_true,
      decide_eq_true_eq] at h
    rcases h with h | ⟨hd, h⟩
    · obtain ⟨s, hs, e⟩ := SS_bit l hn.2 m h
      exact ⟨s, fun x hx => by have := hs hx; simp at this ⊢; exact Or.inr this, e⟩
    · obtain ⟨s, hs, e⟩ := SS_bit l hn.2 (m - d) h
      have hds : d ∉ s := fun h' => hn.1 (by simpa using hs h')
      refine ⟨insert d s, Finset.insert_subset (by simp) fun x hx => by
        have := hs hx; simp at this ⊢; exact Or.inr this, ?_⟩
      rw [Finset.sum_insert hds, e]
      omega

def dv (p : ℕ) : List ℕ := (List.range (p + 1)).filter fun d => p % d == 0

def dp (p : ℕ) : Bool := SS (dv p) % 2 ^ (p + 1) == 2 ^ (p + 1) - 1

theorem dp_sound {p : ℕ} (hp : 0 < p) (h : dp p = true) : IsPractical p := by
  refine ⟨hp, fun m hm => ?_⟩
  have hb := congrArg (·.testBit m) (beq_iff_eq.1 h)
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one, show m < p + 1 by omega,
    decide_true, Bool.true_and] at hb
  obtain ⟨s, hs, e⟩ := SS_bit _ ((List.nodup_range).filter _) m hb
  refine ⟨s, fun d hd => ?_, e⟩
  have := hs hd
  simp only [List.mem_toFinset, List.mem_filter, beq_iff_eq] at this
  exact Nat.mem_divisors.2 ⟨Nat.dvd_of_mod_eq_zero this.2, by omega⟩

def PM : ℕ := G 4 1 2 ||| U (fun p => bif dp p then 2 ^ p else 0)
  [1326, 888, 3848, 5688, 4806, 5696, 5312, 1908, 228, 30592]

theorem PM_sound {x : ℕ} (h : PM.testBit x = true) : IsPractical x := by
  rw [PM, Nat.testBit_or, Bool.or_eq_true] at h
  rcases h with h | h
  · exact G_sound 4 1 2 x ⟨one_pos, fun m hm => by
      interval_cases m
      exacts [⟨∅, by simp, by simp⟩, ⟨{1}, by simp, by simp⟩]⟩ le_rfl h
  · obtain ⟨p, hp, h⟩ := U_bit _ _ _ h
    cases hd : dp p <;> simp only [hd, cond_false, cond_true, Nat.zero_testBit,
      Nat.testBit_two_pow, decide_eq_true_eq] at h
    · exact absurd h (by simp)
    subst h
    exact dp_sound (by simp at hp; omega) hd

def CV : ℕ := U (fun k => PM <<< (k * (3 * k - 1) / 2)) (List.range 257)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem hc : (CV >>> 2672) % 2 ^ 95329 = 2 ^ 95329 - 1 := by decide +kernel

end A373421s

theorem OMA.solution : OMA.R_oeis_a373421_R1_H2_R1.H1 := by
  intro n h1 h2
  have hb := congrArg (·.testBit (n - 2672)) A373421s.hc
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one, Nat.testBit_shiftRight,
    show n - 2672 < 95329 by omega, show 2672 + (n - 2672) = n by omega, decide_true,
    Bool.true_and] at hb
  obtain ⟨k, -, hk⟩ := A373421s.U_bit _ _ _ hb
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at hk
  exact ⟨_, k, A373421s.PM_sound hk.2, Nat.sub_add_cancel hk.1⟩
