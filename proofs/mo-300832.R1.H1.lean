import OMAReductions.R_mo_300832_R1

/-! Bit masks: `Q` has the squares `b ^ 2 ≤ 10000`, `T` the sums `a ^ 2 + b ^ 2`, and `V` the sums
`a ^ 2 + b ^ 2 + 3 ^ c + 5 ^ d` (`c < 9`, `d < 6`), built by `|||` of shifts; the kernel checks that `V`
has every bit from `2` to `10000`. -/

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

theorem sh {x k i : ℕ} (h : (x <<< k).testBit i = true) : k ≤ i ∧ x.testBit (i - k) = true := by
  simpa [Nat.testBit_shiftLeft] using h

def T : ℕ := U (fun a => U (fun b => 2 ^ (b * b)) (List.range 101) <<< (a * a)) (List.range 101)

theorem hc : (U (fun c => U (fun d => T <<< (3 ^ c + 5 ^ d)) (List.range 6)) (List.range 9) ||| 3) % 2 ^ 10001 =
    2 ^ 10001 - 1 := by
  decide +kernel

theorem OMA.solution : OMA.R_mo_300832_R1.H1 := by
  intro n h1 h2
  have h := congrArg (Nat.testBit · n) hc
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one, Nat.testBit_or,
    Nat.testBit_eq_false_of_lt (show 3 < 2 ^ n from lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right two_pos h1)),
    show n < 10001 by omega, decide_true, Bool.true_and, Bool.or_false] at h
  obtain ⟨c, -, h⟩ := U_bit _ _ _ h
  obtain ⟨d, -, h⟩ := U_bit _ _ _ h
  obtain ⟨hs, h⟩ := sh h
  obtain ⟨a, -, h⟩ := U_bit _ _ _ h
  obtain ⟨ha, h⟩ := sh h
  obtain ⟨b, -, h⟩ := U_bit _ _ _ h
  rw [Nat.testBit_two_pow, decide_eq_true_eq] at h
  exact ⟨a, b, c, d, by rw [sq, sq]; omega⟩
