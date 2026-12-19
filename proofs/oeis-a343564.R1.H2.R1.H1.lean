import OMAReductions.R_oeis_a343564_R1_H2_R1

/-! `P` has bit `x` for each prime `x < 8613` (`C`: no factor up to `92`). For `1 ≤ D < 301`, the bits
`n > 3 D` of `(P <<< D) &&& (P >>> D)` are the `n` with `n - D` and `n + D` prime; the kernel checks that
their `|||` has every bit from `121` to `8312`. -/

private def F : ℕ := Nat.factorial 92

private def C (x : ℕ) : Bool := 2 ≤ x && x < 8649 && Nat.gcd x (if x ≤ 93 then (x - 1).factorial else F) == 1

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
  · exact pr (m := 92) h1 (by norm_num; omega) h3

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

def P : ℕ := U (fun x => bif C x then 2 ^ x else 0) (List.range 8613)

theorem P_bit {j : ℕ} (h : P.testBit j = true) : j.Prime := by
  obtain ⟨x, -, h⟩ := U_bit _ _ _ h
  cases e : C x
  · simp [e] at h
  · simp only [e, cond_true, Nat.testBit_two_pow, decide_eq_true_eq] at h
    exact h ▸ pC e

theorem hc : (U (fun D => (P <<< D &&& P >>> D) >>> (3 * D + 1) <<< (3 * D + 1)) (List.range' 1 300) |||
    2 ^ 121 - 1) % 2 ^ 8313 = 2 ^ 8313 - 1 := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a343564_R1_H2_R1.H1 := by
  intro n h1 h8
  have h := congrArg (Nat.testBit · n) hc
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one, Nat.testBit_or, show n < 8313 by omega,
    show ¬ n < 121 by omega, decide_true, decide_false, Bool.true_and, Bool.or_false] at h
  obtain ⟨D, hD, h⟩ := U_bit _ _ _ h
  rw [Nat.testBit_shiftLeft, Nat.testBit_shiftRight, Nat.testBit_and, Nat.testBit_shiftLeft,
    Nat.testBit_shiftRight] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h0, ⟨-, h2⟩, h3⟩ := h
  rw [List.mem_range'_1] at hD
  rw [show 3 * D + 1 + (n - (3 * D + 1)) = n by omega] at h2 h3
  refine ⟨n - D, P_bit h2, ?_, by omega, by omega⟩
  rw [show 2 * n - (n - D) = D + n by omega]
  exact P_bit h3
