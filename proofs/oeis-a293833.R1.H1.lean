import OMAReductions.R_oeis_a293833_R1

/-! `Nat.size n = Nat.log2 n + 1` turns `b n` into the computable `B n`; a kernel search finds two primes
`p < q` in `(B n, B (n + 1))`. `C q` certifies `q` prime below `1501 ^ 2`. -/

namespace A293833s

open OMA.S_oeis_a293833

/-- `1500!`, as two products of 750 factors. -/
def F : ℕ := ((List.range 2).map fun b => (List.range' (750 * b + 1) 750).prod).prod

theorem dvdF {d : ℕ} (h1 : 1 ≤ d) (h2 : d ≤ 1500) : d ∣ F :=
  (List.dvd_prod (List.mem_range'_1.2 ⟨by omega, by omega⟩ :
    d ∈ List.range' (750 * ((d - 1) / 750) + 1) 750)).trans
    (List.dvd_prod (List.mem_map.2 ⟨_, List.mem_range.2 (by omega), rfl⟩))

def C (q : ℕ) : Bool := decide (2 ≤ q) && decide (q < 2253001) &&
  (Nat.gcd q F == 1 || decide (q ≤ 1500) && Nat.gcd q (Nat.factorial 40) == 1)

theorem C_prime {q : ℕ} (h : C q = true) : q.Prime := by
  simp only [C, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at h
  obtain ⟨⟨h0, hq⟩, h⟩ := h
  by_contra hn
  have h2 := Nat.minFac_sq_le_self (by omega) hn
  have hd := Nat.minFac_prime (show q ≠ 1 by omega)
  have key : ∀ m, q.minFac ∣ m → Nat.gcd q m = 1 → False := fun m hm hg => by
    have := Nat.dvd_gcd (Nat.minFac_dvd q) hm
    rw [hg, Nat.dvd_one] at this
    exact hd.one_lt.ne' this
  rcases h with h | ⟨h1, h⟩
  · exact key F (dvdF hd.one_lt.le (by nlinarith)) h
  · exact key _ (Nat.dvd_factorial hd.pos (by nlinarith)) h

def B (n : ℕ) : ℕ := n * (2 ^ (Nat.log2 n + 1) + 1)

theorem bB {n : ℕ} (h : n ≠ 0) : b n = B n := by
  unfold b B
  rw [le_antisymm (Nat.size_le.2 Nat.lt_log2_self) (Nat.lt_size.2 (Nat.log2_self_le h))]

set_option maxRecDepth 100000 in
theorem hc : (List.range' 16 1008).all (fun n => (List.range' (B n + 1) (B (n + 1) - B n - 1)).any fun p =>
    C p && (List.range' (p + 1) (B (n + 1) - p - 1)).any C) = true := by
  decide +kernel

end A293833s

open OMA.S_oeis_a293833 A293833s in
theorem OMA.solution : OMA.R_oeis_a293833_R1.H1 := by
  intro n h1 h2
  obtain ⟨p, hp, h⟩ := List.any_eq_true.1 (List.all_eq_true.1 hc n (List.mem_range'_1.2 ⟨h1, by omega⟩))
  rw [Bool.and_eq_true] at h
  obtain ⟨q, hq, h'⟩ := List.any_eq_true.1 h.2
  rw [List.mem_range'_1] at hp hq
  rw [bB (by omega), bB (by omega)]
  exact Finset.one_lt_card.2 ⟨p, Finset.mem_filter.2 ⟨Finset.mem_Ioo.2 ⟨by omega, by omega⟩, C_prime h.1⟩,
    q, Finset.mem_filter.2 ⟨Finset.mem_Ioo.2 ⟨by omega, by omega⟩, C_prime h'⟩, by omega⟩
