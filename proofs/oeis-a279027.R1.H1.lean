import OMAReductions.R_oeis_a279027_R1

/-! `P` has bit `x` for each prime `x ≤ 80000` (`C`: no factor up to `282`). Shifting `P` by each prime
`q ∈ Q` (all `≡ 3 mod 4`) and taking `|||` gives every even `2 n ∈ [6, 80000]`, as the kernel checks. -/

private def F : ℕ := Nat.factorial 282

private def C (x : ℕ) : Bool := 2 ≤ x && x < 80089 && Nat.gcd x (if x ≤ 283 then (x - 1).factorial else F) == 1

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
  · exact pr (m := 282) h1 (by norm_num; omega) h3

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

def P : ℕ := U (fun x => bif C x then 2 ^ x else 0) (List.range 80001)

theorem P_bit {j : ℕ} (h : P.testBit j = true) : j.Prime := by
  obtain ⟨x, -, h⟩ := U_bit _ _ _ h
  cases e : C x
  · simp [e] at h
  · simp only [e, cond_true, Nat.testBit_two_pow, decide_eq_true_eq] at h
    exact h ▸ pC e

def Q : List ℕ := [3, 7, 11, 19, 587, 2311, 659, 2543, 4783, 1559, 307, 739, 9491, 227, 1171, 523, 491, 11971, 2399, 9739, 4463, 9343, 2087, 139, 1259, 131, 1723, 1627, 683, 71, 2803, 14747, 151, 263, 7927, 59]

theorem hc : Q.all (fun q => C q && q % 4 == 3) ∧
    (List.range' 3 39998).all fun n => (U (fun q => P <<< q) Q).testBit (2 * n) := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a279027_R1.H1 := by
  intro n h3 h4
  have h := List.all_eq_true.1 hc.2 n (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  obtain ⟨q, hq, h⟩ := U_bit _ _ _ h
  have h' := (Nat.testBit_shiftLeft ..).symm.trans h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h'
  have hq' := List.all_eq_true.1 hc.1 q hq
  simp only [Bool.and_eq_true, beq_iff_eq] at hq'
  have hp := P_bit h'.2
  exact Finset.card_pos.2 ⟨q, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by have := hp.two_le; omega), hq'.2,
    pC hq'.1, hp⟩⟩
