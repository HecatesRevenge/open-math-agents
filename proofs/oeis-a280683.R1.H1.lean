import OMAReductions.R_oeis_a280683_R1

/-! `SP` has bit `p q` for primes `p < q` (`C`: no factor up to `39`). Shifting `SP` by each `a ∈ A`
(bits of `SP`) and taking `|||` gives every `n ∈ [83, 3000]`, as the kernel checks. -/

open OMA.S_oeis_a280683

private def G : ℕ := Nat.factorial 39

private def C (x : ℕ) : Bool := 2 ≤ x && x < 1600 && Nat.gcd x (if x ≤ 40 then (x - 1).factorial else G) == 1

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
  · exact pr (m := 39) h1 (by norm_num; omega) h3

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

def SP : ℕ := U (fun p => U (fun q => bif C p && C q then 2 ^ (p * q) else 0) (List.range' (p + 1) (3000 / p)))
  (List.range 55)

theorem SP_bit {x : ℕ} (h : SP.testBit x = true) : IsSquarefreeSemiprime x := by
  obtain ⟨p, -, h⟩ := U_bit _ _ _ h
  obtain ⟨q, hq, h⟩ := U_bit _ _ _ h
  cases e : (C p && C q)
  · simp [e] at h
  · simp only [e, cond_true, Nat.testBit_two_pow, decide_eq_true_eq] at h
    simp only [Bool.and_eq_true] at e
    rw [List.mem_range'_1] at hq
    exact ⟨p, q, pC e.1, pC e.2, by omega, h.symm⟩

def A : List ℕ := [6, 65, 55, 86, 85, 51, 10, 221, 94, 111, 562, 259, 93, 203, 502, 21, 35]

theorem hc : A.all SP.testBit ∧ (List.range' 83 2918).all fun n => (U (fun a => SP <<< a) A).testBit n := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a280683_R1.H1 := by
  intro n h82 h3
  have h := List.all_eq_true.1 hc.2 n (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  obtain ⟨a, ha, h⟩ := U_bit _ _ _ h
  have h' := (Nat.testBit_shiftLeft ..).symm.trans h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h'
  unfold count
  classical
  exact Finset.card_pos.2 ⟨a, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega),
    SP_bit (List.all_eq_true.1 hc.1 a ha), SP_bit h'.2⟩⟩
