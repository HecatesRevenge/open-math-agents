import OMAReductions.R_oeis_a002620_R2_H1_R1_H2_R1

/-! `C` decides primality below `1052 ^ 2` (no factor up to `1051`); for each `750 < m ≤ 1050` the kernel
finds `0 < j < m` with `m * m + j` prime. -/

private def F : ℕ := Nat.factorial 1051

private def C (x : ℕ) : Bool := 2 ≤ x && x < 1106704 && Nat.gcd x (if x ≤ 1052 then (x - 1).factorial else F) == 1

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
  · exact pr (m := 1051) h1 (by norm_num; omega) h3


theorem hc : (List.range' 751 300).all fun m => (List.range' 1 (m - 1)).any fun j => C (m * m + j) := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a002620_R2_H1_R1_H2_R1.H2 := by
  intro m h1 h2
  have h := List.all_eq_true.1 hc m (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  simp only [List.any_eq_true, List.mem_range'_1] at h
  obtain ⟨j, hj, h⟩ := h
  exact ⟨_, pC h, by omega, by omega⟩
