import OMAReductions.R_oeis_a397263_R1

/-! Every `n ≤ 10000` has a prime `q` with `n * n < q ≤ n * n + n` (kernel search; `C q` certifies `q` prime), hence `nextprime (n * n) - n * n ≤ n`. -/

namespace A397263s

open OMA.S_oeis_a397263

/-- `10000!`, as ten products of a thousand factors. -/
def F : ℕ := ((List.range 10).map fun b => (List.range' (1000 * b + 1) 1000).prod).prod

theorem dvdF {d : ℕ} (h1 : 1 ≤ d) (h2 : d ≤ 10000) : d ∣ F :=
  (List.dvd_prod (List.mem_range'_1.2 ⟨by omega, by omega⟩ :
    d ∈ List.range' (1000 * ((d - 1) / 1000) + 1) 1000)).trans
    (List.dvd_prod (List.mem_map.2 ⟨_, List.mem_range.2 (by omega), rfl⟩))

/-- No prime factor up to `10000` (or `100`, or below itself), so prime below `10001 ^ 2`. -/
def C (q : ℕ) : Bool := decide (2 ≤ q) && ((Nat.gcd q F == 1 || decide (q ≤ 10000) && Nat.gcd q (Nat.factorial 100) == 1) ||
  decide (q ≤ 100) && Nat.gcd q (q - 1).factorial == 1)

theorem C_prime {q : ℕ} (h : C q = true) (hq : q < 100020001) : q.Prime := by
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
theorem hc : (List.range' 1 10000).all (fun n => (List.range' (n * n + 1) n).any C) = true := by
  decide +kernel

end A397263s

open OMA.S_oeis_a397263 A397263s in
theorem OMA.solution : OMA.R_oeis_a397263_R1.H1 := by
  intro n h1 h2
  obtain ⟨q, hq, hc⟩ := List.any_eq_true.1 (List.all_eq_true.1 hc n (List.mem_range'_1.2 ⟨h1, by omega⟩))
  rw [List.mem_range'_1] at hq
  have : n * n ≤ 10000 * 10000 := Nat.mul_le_mul h2 h2
  have hle : nextprime (n * n) ≤ q := Nat.find_min' _ ⟨by omega, C_prime hc (by omega)⟩
  exact (min_le_left _ _).trans (by omega)
