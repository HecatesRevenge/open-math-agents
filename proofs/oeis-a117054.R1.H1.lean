import OMAReductions.R_oeis_a117054_R1

/-! `P` has bit `x` for each prime `x ≤ 70001` (`C`: no factor up to `264`). Shifting `P` by each
`k (k + 1)`, `1 ≤ k ≤ 264`, and taking `|||` gives every odd `2 n + 1 ∈ [5, 70001]`, as the kernel
checks. -/

private def F : ℕ := Nat.factorial 264

private def C (x : ℕ) : Bool := 2 ≤ x && x < 70225 && Nat.gcd x (if x ≤ 265 then (x - 1).factorial else F) == 1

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
  · exact pr (m := 264) h1 (by norm_num; omega) h3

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

def P : ℕ := U (fun x => bif C x then 2 ^ x else 0) (List.range 70002)

theorem P_bit {j : ℕ} (h : P.testBit j = true) : j.Prime := by
  obtain ⟨x, -, h⟩ := U_bit _ _ _ h
  cases e : C x
  · simp [e] at h
  · simp only [e, cond_true, Nat.testBit_two_pow, decide_eq_true_eq] at h
    exact h ▸ pC e

theorem hc : (List.range' 2 34999).all fun n =>
    (U (fun k => P <<< (k * (k + 1))) (List.range' 1 264)).testBit (2 * n + 1) := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a117054_R1.H1 := by
  intro n h2 h35
  have h := List.all_eq_true.1 hc n (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  obtain ⟨k, hk, h⟩ := U_bit _ _ _ h
  have h' := (Nat.testBit_shiftLeft ..).symm.trans h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h'
  rw [List.mem_range'_1] at hk
  have : k ≤ k * (k + 1) := Nat.le_mul_of_pos_right k (by omega)
  exact Finset.card_pos.2 ⟨_, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), P_bit h'.2, k,
    Finset.mem_Icc.2 ⟨by omega, by omega⟩, by omega⟩⟩
