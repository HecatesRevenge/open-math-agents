import OMAReductions.R_oeis_a279756_R1

/-! `C` decides primality below `1601 ^ 2` (no factor up to `40`, resp. `1600`); the kernel finds, for
each prime `q ≤ 20000`, a `k < 84` with `2 + k * q` prime and in `[q, q ^ 2)`. -/

private def G : ℕ := Nat.factorial 40

private def F : ℕ := Nat.factorial 1600

private def C (x : ℕ) : Bool :=
  2 ≤ x && x < 2563201 && Nat.gcd x (if x ≤ 41 then (x - 1).factorial else if x < 1681 then G else F) == 1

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
  split_ifs at h3 with h4 h5
  · exact pr h1 (by rw [Nat.sub_add_cancel (by omega)]; nlinarith) h3
  · exact pr (m := 40) h1 (by norm_num; omega) h3
  · exact pr (m := 1600) h1 (by norm_num; omega) h3

private theorem cP {x : ℕ} (h : x.Prime) (hx : x < 2563201) : C x := by
  simp only [C, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  refine ⟨⟨h.two_le, hx⟩, ?_⟩
  split_ifs with h4 h5 <;> refine (h.coprime_iff_not_dvd).2 fun hd => ?_
  · have := (h.dvd_factorial).1 hd
    have := h.two_le
    omega
  · have := (h.dvd_factorial (n := 40)).1 hd
    omega
  · have := (h.dvd_factorial (n := 1600)).1 hd
    omega

theorem hc : (List.range 20001).all fun q => !C q ||
    (List.range 84).any fun k => C (2 + k * q) && decide (q ≤ 2 + k * q) && decide (2 + k * q < q * q) := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a279756_R1.H1 := by
  intro q hq h20
  have h := List.all_eq_true.1 hc q (List.mem_range.2 (by omega))
  simp only [cP hq (by omega), Bool.not_true, Bool.false_or, List.any_eq_true, Bool.and_eq_true,
    decide_eq_true_eq] at h
  obtain ⟨k, -, ⟨h1, h2⟩, h3⟩ := h
  exact ⟨_, pC h1, h2, Nat.add_mul_mod_self_right 2 k q, by rw [sq]; exact h3⟩
