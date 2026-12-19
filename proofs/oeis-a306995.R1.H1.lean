import OMAReductions.R_oeis_a306995_R1

/-! `C` decides primality below `265 ^ 2` (no factor up to `264`); the kernel finds, for each prime
`p ∈ [5, 35000]`, a prime `q < min p 198` with `2 p + q` prime. -/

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

private theorem cP {x : ℕ} (h : x.Prime) (hx : x < 70225) : C x := by
  simp only [C, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  refine ⟨⟨h.two_le, hx⟩, ?_⟩
  split_ifs with h4 <;> refine (h.coprime_iff_not_dvd).2 fun hd => ?_
  · have := (h.dvd_factorial).1 hd
    have := h.two_le
    omega
  · have := (h.dvd_factorial (n := 264)).1 hd
    omega

theorem hc : (List.range 35001).all fun p => !C p || decide (p < 5) ||
    ((List.range 198).filter C).any fun q => decide (q < p) && C (2 * p + q) := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a306995_R1.H1 := by
  intro p hp h5 h35
  have h := List.all_eq_true.1 hc p (List.mem_range.2 (by omega))
  simp only [cP hp (by omega), Bool.not_true, Bool.false_or, show ¬ p < 5 by omega, decide_false,
    List.any_eq_true, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨q, ⟨-, h1⟩, h2, h3⟩ := h
  exact Finset.card_pos.2 ⟨q, Finset.mem_filter.2 ⟨Finset.mem_range.2 h2, pC h1, pC h3⟩⟩
