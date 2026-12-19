import OMAReductions.R_OeisA229969_conjecture_1_R1

/-! `T` holds, in the block `R k` of bits `3001 k + z`, a bit for each `z` with `2 k z - 1` prime (`C`: no
factor up to `772`). For each pair `x ≤ y < 100` with `2 x - 1`, `2 y - 1`, `2 x y - 1` prime, the bits `z ≥ y` of `R 1 &&& R x &&& R y` shifted by `x + y`
give the `n = x + y + z` with all six numbers prime; the kernel checks they cover `6 ≤ n ≤ 3000`. -/

private def F : ℕ := Nat.factorial 772

private def C (x : ℕ) : Bool := 2 ≤ x && x < 597529 && Nat.gcd x (if x ≤ 773 then (x - 1).factorial else F) == 1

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
  · exact pr (m := 772) h1 (by norm_num; omega) h3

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

def T : ℕ := U (fun k => bif k == 1 || C (2 * k - 1) then
  U (fun z => bif C (2 * k * z - 1) then 2 ^ z else 0) (List.range 3001) <<< (3001 * k) else 0) (List.range 100)

def R (k : ℕ) : ℕ := (T >>> (3001 * k)) % 2 ^ 3001

theorem R_bit {k z : ℕ} (hz : z < 3001) (h : (R k).testBit z = true) : (2 * k * z - 1).Prime := by
  rw [R, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight] at h
  simp only [hz, decide_true, Bool.true_and] at h
  obtain ⟨j, -, h⟩ := U_bit _ _ _ h
  cases e : (j == 1 || C (2 * j - 1))
  · simp [e] at h
  rw [e, cond_true, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨w, hw, h⟩ := U_bit _ _ _ h.2
  cases e' : C (2 * j * w - 1)
  · simp [e'] at h
  rw [e', cond_true, Nat.testBit_two_pow, decide_eq_true_eq] at h
  rw [List.mem_range] at hw
  obtain ⟨rfl, rfl⟩ : j = k ∧ w = z := by omega
  exact pC e'

def W : ℕ := U (fun x => U (fun y => bif C (2 * x - 1) && C (2 * y - 1) && C (2 * x * y - 1) then
  (R 1 &&& R x &&& R y) >>> y <<< y <<< (x + y) else 0) (List.range' x (100 - x))) (List.range 100)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
theorem hc : (W ||| 63) % 2 ^ 3001 = 2 ^ 3001 - 1 := by
  decide +kernel

theorem OMA.solution : OMA.R_OeisA229969_conjecture_1_R1.H1 := by
  intro n h5 h3
  have h := congrArg (Nat.testBit · n) hc
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one, Nat.testBit_or,
    Nat.testBit_eq_false_of_lt (show 63 < 2 ^ n from lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right two_pos h5)),
    show n < 3001 by omega, decide_true, Bool.true_and, Bool.or_false] at h
  obtain ⟨x, -, h⟩ := U_bit _ _ _ h
  obtain ⟨y, hy, h⟩ := U_bit _ _ _ h
  cases e : (C (2 * x - 1) && C (2 * y - 1) && C (2 * x * y - 1))
  · simp [e] at h
  rw [e, cond_true, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, Nat.testBit_shiftLeft,
    Bool.and_eq_true, decide_eq_true_eq, Nat.testBit_shiftRight, Nat.testBit_and, Nat.testBit_and] at h
  simp only [Bool.and_eq_true] at h e
  obtain ⟨h0, h3, ⟨h1, h2⟩, h4⟩ := h
  rw [show y + (n - (x + y) - y) = n - x - y by omega] at h1 h2 h4
  have p1 := R_bit (by omega) h1
  have p2 := pC e.1.1
  rw [List.mem_range'_1] at hy
  have := p2.two_le
  unfold OeisA229969.a
  refine Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨x, Finset.mem_Icc.2 ⟨by omega, by omega⟩,
    Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨y, Finset.mem_Icc.2 ⟨by omega, by omega⟩, ?_⟩⟩
  simp only [mul_one] at p1
  simp [p1, p2, pC e.1.2, pC e.2, R_bit (by omega) h2, R_bit (by omega) h4]
