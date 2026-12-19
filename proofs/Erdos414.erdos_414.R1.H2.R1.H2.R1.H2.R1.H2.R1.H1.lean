import OMAReductions.R_Erdos414_erdos_414_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! The divisor count from the range `6000 < n ≤ 16000` proof: `τ(n)` pairs each `d ≤ √n` with `n / d`
(`card_div`), so `h n = g n` below `166 ^ 2` and `h n ≤ n + 332`. A start `n ≤ 25000` with `h n ≤ 25000`
is fine by induction down from the top, so the kernel only checks the top `332` starts: either
`h n ≤ 25000`, or the orbit of `n` meets the orbit of `24920`, which lies on the orbit of `1`. -/

namespace OMA.E414b
open Erdos414 Finset

def M (v : ℕ) : Prop := ∃ i j : ℕ, h^[i] v = h^[j] 1

theorem fwd {v : ℕ} (hv : M v) : M (h v) := by
  obtain ⟨i, j, e⟩ := hv
  exact ⟨i, j + 1, by rw [← Function.iterate_succ_apply, Function.iterate_succ_apply', e,
    Function.iterate_succ_apply']⟩

theorem bwd {v : ℕ} (hv : M (h v)) : M v := by
  obtain ⟨i, j, e⟩ := hv
  exact ⟨i + 1, j, by rw [Function.iterate_succ_apply, e]⟩

def f (n d : ℕ) : ℕ := if n % d = 0 then (if d * d < n then 2 else if d * d = n then 1 else 0) else 0

def c (n B : ℕ) : ℕ := Nat.rec 0 (fun d acc => acc + f n d) B

theorem card_div (n B : ℕ) (hn : n ≠ 0) (hB : n < B * B) : n.divisors.card = c n B := by
  have hc : ∀ B, c n B = ∑ d ∈ range B, f n d := by
    intro B
    induction B with
    | zero => rfl
    | succ k ih => rw [sum_range_succ, ← ih]; rfl
  have hf : ∀ d, f n d = 2 * (if d ∣ n ∧ d * d < n then 1 else 0) +
      (if d ∣ n ∧ d * d = n then 1 else 0) := by
    intro d
    by_cases h : d ∣ n
    · rw [f, if_pos (Nat.mod_eq_zero_of_dvd h)]
      rcases lt_trichotomy (d * d) n with h1 | h1 | h1
      · simp [h, h1, h1.ne]
      · simp [h, h1]
      · simp [h, h1.ne', not_lt.2 h1.le]
    · rw [f, if_neg (fun e => h (Nat.dvd_of_mod_eq_zero e))]; simp [h]
  have hr : ∀ p : ℕ → Prop, [DecidablePred p] → (∀ d, p d → d * d ≤ n) →
      (range B).filter (fun d => d ∣ n ∧ p d) = n.divisors.filter p := by
    intro p _ hp
    ext d
    simp only [mem_filter, mem_range, Nat.mem_divisors]
    constructor
    · rintro ⟨-, h1, h2⟩; exact ⟨⟨h1, hn⟩, h2⟩
    · rintro ⟨⟨h1, -⟩, h2⟩
      refine ⟨?_, h1, h2⟩
      by_contra hd
      have := hp d h2
      have : B * B ≤ d * d := Nat.mul_le_mul (not_lt.1 hd) (not_lt.1 hd)
      omega
  have hs : (n.divisors.filter (fun d => n < d * d)).card =
      (n.divisors.filter (fun d => d * d < n)).card := by
    refine card_bij' (fun d _ => n / d) (fun d _ => n / d) ?_ ?_
      (fun d hd => Nat.div_div_self (Nat.mem_divisors.1 (mem_filter.1 hd).1).1 hn)
      (fun d hd => Nat.div_div_self (Nat.mem_divisors.1 (mem_filter.1 hd).1).1 hn) <;>
    · intro d hd
      simp only [mem_filter, Nat.mem_divisors] at hd ⊢
      obtain ⟨⟨⟨e, rfl⟩, -⟩, h2⟩ := hd
      have h0 : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
      rw [Nat.mul_div_cancel_left e h0]
      refine ⟨⟨Dvd.intro_left d rfl, hn⟩, ?_⟩
      have e0 : 0 < e := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
      rcases lt_trichotomy e d with h3 | rfl | h3 <;> nlinarith
  rw [hc B, sum_congr rfl (fun d _ => hf d), sum_add_distrib, ← mul_sum, sum_boole, sum_boole,
    Nat.cast_id, Nat.cast_id, hr _ (fun d h => h.le), hr _ (fun d h => h.le),
    ← card_filter_add_card_filter_not (s := n.divisors) (fun d => d * d < n),
    ← card_filter_add_card_filter_not (s := n.divisors.filter fun d => ¬ d * d < n) (fun d => d * d = n),
    filter_filter, filter_filter, two_mul]
  have e1 : n.divisors.filter (fun d => ¬ d * d < n ∧ d * d = n) = n.divisors.filter (fun d => d * d = n) :=
    filter_congr (fun d _ => by constructor <;> intro h <;> [exact h.2; exact ⟨by omega, h⟩])
  have e2 : n.divisors.filter (fun d => ¬ d * d < n ∧ ¬ d * d = n) = n.divisors.filter (fun d => n < d * d) :=
    filter_congr (fun d _ => by omega)
  rw [e1, e2, hs]; ring

theorem c_le (n : ℕ) : ∀ B, c n B ≤ 2 * B
  | 0 => Nat.le_refl 0
  | B + 1 => by
    have := c_le n B
    show c n B + f n B ≤ _
    unfold f; split_ifs <;> omega

def g (n : ℕ) : ℕ := n + c n 166

theorem hg {n : ℕ} (h0 : 0 < n) (h1 : n < 27556) : h n = g n := by
  rw [h, g, card_div n 166 (by omega) (by omega)]

def mt (k : ℕ) : ℕ → ℕ → Bool :=
  Nat.rec (fun _ _ => false) (fun _ r x y => x == y || (0 < x && x < 27556 && 0 < y && y < 27556 &&
    if x < y then r (g x) y else r x (g y))) k

theorem mt_sound : ∀ k x y, mt k x y = true → M y → M x := by
  intro k
  induction k with
  | zero => intro x y e; simp [mt] at e
  | succ k ih =>
    intro x y e hy
    simp only [mt, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq] at e
    rcases e with rfl | ⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, e⟩
    · exact hy
    · split at e
      · exact bwd (by rw [hg a1 a2]; exact ih _ _ e hy)
      · exact ih _ _ e (by rw [← hg a3 a4]; exact fwd hy)

def all (N : ℕ) (p : ℕ → Bool) : Bool := Nat.rec true (fun i r => p i && r) N

theorem all_sound (p : ℕ → Bool) : ∀ N, all N p = true → ∀ i < N, p i = true := by
  intro N
  induction N with
  | zero => intro _ i hi; omega
  | succ N ih =>
    intro e i hi
    simp only [all, Bool.and_eq_true] at e
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · exact ih e.2 i hi
    · exact e.1

def ok (n : ℕ) : Bool := decide (g n ≤ 25000) || mt 600 n 24920

theorem hc : all 332 (fun i => ok (24669 + i)) = true := by decide +kernel

theorem m0 : mt 2200 24920 1 = true := by decide +kernel

end OMA.E414b

open OMA.E414b in
theorem OMA.solution : OMA.R_Erdos414_erdos_414_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n
  induction hk : 25000 - n using Nat.strong_induction_on generalizing n with
  | _ k ih =>
    intro h1 h2
    have hgn : Erdos414.h n = g n := hg (by omega) (by omega)
    have hn : n < g n := by
      rw [← hgn, Erdos414.h]; exact Nat.lt_add_of_pos_right (Finset.card_pos.2 ⟨1, by simp; omega⟩)
    have : g n ≤ 25000 ∨ mt 600 n 24920 = true := by
      by_cases h3 : n < 24669
      · exact .inl (by have := c_le n 166; simp only [g] at *; omega)
      · have := all_sound _ _ hc (n - 24669) (by omega)
        rw [show 24669 + (n - 24669) = n by omega] at this
        simpa [ok] using this
    rcases this with e | e
    · exact bwd (by rw [hgn]; exact ih _ (by omega) (g n) rfl (by omega) e)
    · exact mt_sound _ _ _ e (mt_sound _ _ _ m0 ⟨0, 0, rfl⟩)
