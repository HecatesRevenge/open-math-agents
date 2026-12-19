import OMAReductions.R_oeis_a256855_R1_H3_R1

/-! Bit masks: `G` has the generalized pentagonal numbers `w (3 w ± 1) / 2`, and the `|||` of `G` shifted
by `x (3 x + 1) / 2 + 3 y (3 y + 1) / 2` has every bit up to `2000`, as the kernel checks. -/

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

def G : ℕ := U (fun w => 2 ^ (w * (3 * w + 1) / 2) ||| 2 ^ (w * (3 * w - 1) / 2)) (List.range 37)

theorem hc : U (fun x => U (fun y => G <<< (x * (3 * x + 1) / 2 + 3 * y * (3 * y + 1) / 2)) (List.range 21))
    (List.range 37) % 2 ^ 2001 = 2 ^ 2001 - 1 := by
  decide +kernel

theorem E (w : ℕ) : ((w * (3 * w - 1) : ℕ) : ℤ) = w * (3 * w - 1) := by
  rcases w with _ | w
  · simp
  · rw [Nat.cast_mul, Nat.cast_sub (by omega)]
    push_cast
    ring

theorem OMA.solution : OMA.R_oeis_a256855_R1_H3_R1.H1 := by
  intro n hn
  have h := congrArg (Nat.testBit · n) hc
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one, show n < 2001 by omega, decide_true,
    Bool.true_and] at h
  obtain ⟨x, -, h⟩ := U_bit _ _ _ h
  obtain ⟨y, -, h⟩ := U_bit _ _ _ h
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hs, h⟩ := h
  obtain ⟨w, -, h⟩ := U_bit _ _ _ h
  simp only [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq] at h
  have e1 : ((x * (3 * x + 1) / 2 : ℕ) : ℤ) = x * (3 * x + 1) / 2 := by rw [Int.natCast_div]; push_cast; rfl
  have e4 : ((3 * y * (3 * y + 1) / 2 : ℕ) : ℤ) = 3 * y * (3 * y + 1) / 2 := by rw [Int.natCast_div]; push_cast; rfl
  have e2 : ((w * (3 * w - 1) / 2 : ℕ) : ℤ) = -w * (3 * -w + 1) / 2 := by
    rw [Int.natCast_div, E]
    congr 1
    ring
  have e3 : ((w * (3 * w + 1) / 2 : ℕ) : ℤ) = w * (3 * w + 1) / 2 := by rw [Int.natCast_div]; push_cast; rfl
  refine ⟨x, y, ?_⟩
  rcases h with h | h
  · refine ⟨w, ?_⟩
    rw [← e1, ← e4, ← e3]
    omega
  · refine ⟨-w, ?_⟩
    rw [← e1, ← e4, ← e2]
    omega
