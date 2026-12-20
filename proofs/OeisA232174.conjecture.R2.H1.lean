import OMAReductions.R_OeisA232174_conjecture_R2

/-! Kernel search for the witness `y` (with `x = n - y`); `C q` certifies `q` prime below `36001 ^ 2`. -/

namespace A232174s

/-- `36000!`, as 36 products of a thousand factors. -/
def F : ℕ := ((List.range 36).map fun b => (List.range' (1000 * b + 1) 1000).prod).prod

theorem dvdF {d : ℕ} (h1 : 1 ≤ d) (h2 : d ≤ 36000) : d ∣ F :=
  (List.dvd_prod (List.mem_range'_1.2 ⟨by omega, by omega⟩ :
    d ∈ List.range' (1000 * ((d - 1) / 1000) + 1) 1000)).trans
    (List.dvd_prod (List.mem_map.2 ⟨_, List.mem_range.2 (by omega), rfl⟩))

def C (q : ℕ) : Bool := decide (2 ≤ q) && decide (q < 1296072001) &&
  ((Nat.gcd q F == 1 || decide (q ≤ 36000) && Nat.gcd q (Nat.factorial 200) == 1) ||
    decide (q ≤ 200) && Nat.gcd q (q - 1).factorial == 1)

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
theorem hc : (List.range' 2 5999).all (fun n => (List.range' 1 (n - 1)).any fun y =>
    C (n - y + n * y) && C ((n - y) ^ 2 + n * y ^ 2)) = true := by
  decide +kernel

end A232174s

open A232174s in
theorem OMA.solution : OMA.R_OeisA232174_conjecture_R2.H1 := by
  intro n h1 h2
  obtain ⟨y, hy, h⟩ := List.any_eq_true.1 (List.all_eq_true.1 hc n (List.mem_range'_1.2 ⟨by omega, by omega⟩))
  rw [List.mem_range'_1] at hy
  rw [Bool.and_eq_true] at h
  exact ⟨n - y, y, by omega, by omega, by omega, C_prime h.1, C_prime h.2⟩
