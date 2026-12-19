import OMAReductions.R_oeis_a005097_R1

/-! `P` has bit `j` for each `1 ≤ j < 97234` with `2 j + 1` prime (`C`: no factor up to `441`). The kernel
checks that the `|||` of the shifts `P <<< a` over the bits `a < 180` of `P` has every bit from `2` to
`97233`. -/

open OMA.S_oeis_a005097

private def F : ℕ := Nat.factorial 441

private def C (x : ℕ) : Bool := 2 ≤ x && x < 195364 && Nat.gcd x (if x ≤ 442 then (x - 1).factorial else F) == 1

private theorem pr {n m : ℕ} (h : 2 ≤ n) (h' : n < (m + 1) ^ 2) (hc : Nat.gcd n m.factorial = 1) :
    n.Prime := by
  by_contra hp
  have := Nat.minFac_sq_le_self (by omega) hp
  have h2 := Nat.minFac_prime (show n ≠ 1 by omega)
  have h3 : n.minFac ≤ m := by nlinarith [h2.two_le]
  have := Nat.dvd_gcd (Nat.minFac_dvd n) (Nat.dvd_factorial h2.pos h3)
  rw [hc] at this
  exact h2.one_lt.ne' (Nat.dvd_one.mp this)

private theorem pC {x : ℕ} (h : C x) : x.Prime := by
  simp only [C, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  split_ifs at h3 with h4
  · exact pr h1 (by rw [Nat.sub_add_cancel (by omega)]; nlinarith) h3
  · exact pr (m := 441) h1 (by norm_num; omega) h3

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

def P : ℕ := U (fun j => bif 1 ≤ j && C (2 * j + 1) then 2 ^ j else 0) (List.range 97234)

theorem P_bit {j : ℕ} (h : P.testBit j = true) : inA005097 j := by
  obtain ⟨x, -, h⟩ := U_bit _ _ _ h
  cases e : (1 ≤ x && C (2 * x + 1))
  · simp [e] at h
  · simp only [e, cond_true, Nat.testBit_two_pow, decide_eq_true_eq] at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at e
    exact h ▸ ⟨e.1, pC e.2⟩

set_option maxRecDepth 100000 in
theorem hc : (U (fun a => bif P.testBit a then P <<< a else 0) (List.range 180) ||| 3) % 2 ^ 97234 = 2 ^ 97234 - 1 := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a005097_R1.H1 := by
  intro n h2 h9
  have h := congrArg (Nat.testBit · n) hc
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one, Nat.testBit_or,
    Nat.testBit_eq_false_of_lt (show 3 < 2 ^ n from lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right two_pos h2)),
    h9, decide_true, Bool.true_and, Bool.or_false] at h
  obtain ⟨a, ha, h⟩ := U_bit _ _ _ h
  cases e : P.testBit a
  · simp [e] at h
  · simp only [e, cond_true, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨a, n - a, by simp at ha; omega, P_bit e, P_bit h.2, by omega⟩
