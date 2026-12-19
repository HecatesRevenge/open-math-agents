import OMAReductions.R_oeis_a073703_R2

/-! `C` decides primality below `246 ^ 2` (no factor up to `245`); the kernel finds, for each prime
`q ≤ 30000`, a prime `p < 198` with `p + 2 q` prime. -/

private def F : ℕ := Nat.factorial 245

private def C (x : ℕ) : Bool := 2 ≤ x && x < 60516 && Nat.gcd x (if x ≤ 246 then (x - 1).factorial else F) == 1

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
  · exact pr (m := 245) h1 (by norm_num; omega) h3

private theorem cP {x : ℕ} (h : x.Prime) (hx : x < 60516) : C x := by
  simp only [C, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  refine ⟨⟨h.two_le, hx⟩, ?_⟩
  split_ifs with h4 <;> refine (h.coprime_iff_not_dvd).2 fun hd => ?_
  · have := (h.dvd_factorial).1 hd
    have := h.two_le
    omega
  · have := (h.dvd_factorial (n := 245)).1 hd
    omega

theorem hc : (List.range 30001).all fun q => !C q || (List.range 198).any fun p => C p && C (p + 2 * q) := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a073703_R2.H1 := by
  intro q hq h3
  have h := List.all_eq_true.1 hc q (List.mem_range.2 (by omega))
  simp only [cP hq (by omega), Bool.not_true, Bool.false_or, List.any_eq_true, Bool.and_eq_true] at h
  obtain ⟨p, -, h1, h2⟩ := h
  exact ⟨p, pC h1, pC h2⟩
