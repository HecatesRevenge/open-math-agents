import OMAReductions.R_OeisA229969_conjecture_3b_R1_H2_R1_H2_R1

/-! Kernel search for the witness `y` (with `z = n - 2 - y`); `C q` certifies `q` prime. -/

namespace A229969s

/-- `9000!`, as nine products of a thousand factors. -/
def F : ℕ := ((List.range 9).map fun b => (List.range' (1000 * b + 1) 1000).prod).prod

theorem dvdF {d : ℕ} (h1 : 1 ≤ d) (h2 : d ≤ 9000) : d ∣ F :=
  (List.dvd_prod (List.mem_range'_1.2 ⟨by omega, by omega⟩ :
    d ∈ List.range' (1000 * ((d - 1) / 1000) + 1) 1000)).trans
    (List.dvd_prod (List.mem_map.2 ⟨_, List.mem_range.2 (by omega), rfl⟩))

/-- No prime factor up to `9000` (or `100`, or below itself), so prime below `9001 ^ 2`. -/
def C (q : ℕ) : Bool := decide (2 ≤ q) && ((Nat.gcd q F == 1 || decide (q ≤ 9000) && Nat.gcd q (Nat.factorial 100) == 1) ||
  decide (q ≤ 100) && Nat.gcd q (q - 1).factorial == 1)

theorem C_prime {q : ℕ} (h : C q = true) (hq : q < 81018001) : q.Prime := by
  simp only [C, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at h
  by_contra hn
  have h2 := Nat.minFac_sq_le_self (by omega) hn
  have hd := Nat.minFac_prime (show q ≠ 1 by omega)
  have h3 := hd.two_le
  have hlt : q.minFac < q := by nlinarith
  have key : ∀ m, q.minFac ∣ m → Nat.gcd q m = 1 → False := fun m hm hg => by
    have := Nat.dvd_gcd (Nat.minFac_dvd q) hm
    rw [hg, Nat.dvd_one] at this
    exact hd.one_lt.ne' this
  rcases h.2 with (h | ⟨h1, h⟩) | ⟨-, h⟩
  · exact key F (dvdF (by omega) (by nlinarith)) h
  · exact key _ (Nat.dvd_factorial hd.pos (by nlinarith)) h
  · exact key _ (Nat.dvd_factorial hd.pos (by omega)) h

set_option maxRecDepth 100000 in
theorem hc : (List.range' 3001 5192).all (fun n => (List.range' 1 (n - 3)).any fun y =>
    C (2 * y + 1) && C (2 * (n - 2 - y) + 1) && decide (4 * y * (n - 2 - y) + 1 < 81018001) &&
      C (4 * y * (n - 2 - y) + 1)) = true := by
  decide +kernel

end A229969s

open A229969s in
theorem OMA.solution : OMA.R_OeisA229969_conjecture_3b_R1_H2_R1_H2_R1.H1 := by
  intro n h1 h2
  obtain ⟨y, hy, h⟩ := List.any_eq_true.1 (List.all_eq_true.1 hc n (List.mem_range'_1.2 ⟨by omega, by omega⟩))
  rw [List.mem_range'_1] at hy
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h3, h4⟩, h5⟩, h6⟩ := h
  exact ⟨y, n - 2 - y, by omega, by omega, by omega, C_prime h3 (by omega), C_prime h4 (by omega), C_prime h6 h5⟩
