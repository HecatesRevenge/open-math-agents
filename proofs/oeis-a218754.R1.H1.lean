import OMAReductions.R_oeis_a218754_R1

/-! Kernel search for the prime `q ≤ n / 2` (with `p = n - c n * q`); `C q` certifies `q` prime below
`4001 ^ 2`. -/

namespace A218754s

open OMA.S_oeis_a218754

/-- `4000!`, as four products of a thousand factors. -/
def F : ℕ := ((List.range 4).map fun b => (List.range' (1000 * b + 1) 1000).prod).prod

theorem dvdF {d : ℕ} (h1 : 1 ≤ d) (h2 : d ≤ 4000) : d ∣ F :=
  (List.dvd_prod (List.mem_range'_1.2 ⟨by omega, by omega⟩ :
    d ∈ List.range' (1000 * ((d - 1) / 1000) + 1) 1000)).trans
    (List.dvd_prod (List.mem_map.2 ⟨_, List.mem_range.2 (by omega), rfl⟩))

def C (q : ℕ) : Bool := decide (2 ≤ q) && decide (q < 16008001) &&
  ((Nat.gcd q F == 1 || decide (q ≤ 4000) && Nat.gcd q (Nat.factorial 100) == 1) ||
    decide (q ≤ 100) && Nat.gcd q (q - 1).factorial == 1)

theorem C_prime {q : ℕ} (h : C q = true) : q.Prime := by
  simp only [C, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at h
  obtain ⟨⟨h0, hq⟩, h⟩ := h
  by_contra hn
  have h2 := Nat.minFac_sq_le_self (by omega) hn
  have hd := Nat.minFac_prime (show q ≠ 1 by omega)
  have h3 := hd.two_le
  have hlt : q.minFac < q := by nlinarith
  have key : ∀ m, q.minFac ∣ m → Nat.gcd q m = 1 → False := fun m hm hg => by
    have := Nat.dvd_gcd (Nat.minFac_dvd q) hm
    rw [hg, Nat.dvd_one] at this
    exact hd.one_lt.ne' this
  rcases h with (h | ⟨h1, h⟩) | ⟨-, h⟩
  · exact key F (dvdF (by omega) (by nlinarith)) h
  · exact key _ (Nat.dvd_factorial hd.pos (by nlinarith)) h
  · exact key _ (Nat.dvd_factorial hd.pos (by omega)) h

set_option maxRecDepth 100000 in
theorem hc : (List.range' 1188 1813).all (fun n => (List.range' 2 (n / 2 - 1)).any fun q =>
    C q && C (n - c n * q) && C ((n - c n * q) ^ 2 + 3 * (n - c n * q) * q + q ^ 2) &&
      decide (c n * q ≤ n)) = true := by
  decide +kernel

end A218754s

open OMA.S_oeis_a218754 A218754s in
theorem OMA.solution : OMA.R_oeis_a218754_R1.H1 := by
  intro n hn1 hn2
  obtain ⟨q, hq, h⟩ := List.any_eq_true.1 (List.all_eq_true.1 hc n (List.mem_range'_1.2 ⟨hn1, by omega⟩))
  rw [List.mem_range'_1] at hq
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  exact ⟨n - c n * q, q, C_prime h2, C_prime h1, by omega, by omega, C_prime h3⟩
