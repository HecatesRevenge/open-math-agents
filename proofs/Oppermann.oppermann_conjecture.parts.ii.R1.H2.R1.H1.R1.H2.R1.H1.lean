import OMAReductions.R_Oppermann_oppermann_conjecture_parts_ii_R1_H2_R1_H1_R1_H2_R1

/-! For each `x` the kernel finds `d < x` with `x ^ 2 + d` coprime to `10000!`; since
`x ^ 2 + d < 10001 ^ 2`, that number is prime. -/

open Finset

namespace OppermannS

def F : ℕ := Nat.factorial 10000

theorem prime_of_cop {q : ℕ} (h2 : 2 ≤ q) (hq : q < 100020001) (h : Nat.gcd q F = 1) : q.Prime := by
  by_contra hn
  have h1 := Nat.minFac_sq_le_self (by omega) hn
  have hd := Nat.minFac_prime (show q ≠ 1 by omega)
  have hle : q.minFac ≤ 10000 := by nlinarith
  have : q.minFac ∣ Nat.gcd q F := Nat.dvd_gcd (Nat.minFac_dvd q) (Nat.dvd_factorial hd.pos hle)
  rw [h, Nat.dvd_one] at this
  exact hd.one_lt.ne' this

def T (lo len : ℕ) : Bool :=
  (List.range' lo len).all fun x => (List.range' 1 (x - 1)).any fun d => Nat.gcd (x ^ 2 + d) F == 1

set_option maxRecDepth 100000 in
theorem h0 : T 2501 4000 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h1 : T 6501 3500 = true := by decide +kernel

theorem key {lo len x : ℕ} (hT : T lo len = true) (hl : lo ≤ x) (hx : x < lo + len) (h2 : 2500 < x)
    (h3 : x ≤ 10000) : ∃ p ∈ Ioo (x ^ 2) (x * (x + 1)), p.Prime := by
  obtain ⟨d, hd, h⟩ := List.any_eq_true.1 (List.all_eq_true.1 hT x (List.mem_range'_1.2 ⟨hl, hx⟩))
  rw [List.mem_range'_1] at hd
  have e : x * (x + 1) = x ^ 2 + x := by ring
  have hx2 : x ^ 2 ≤ 100000000 := by nlinarith
  exact ⟨x ^ 2 + d, mem_Ioo.2 ⟨by omega, by omega⟩, prime_of_cop (by nlinarith) (by omega) (beq_iff_eq.1 h)⟩

end OppermannS

open OppermannS in
theorem OMA.solution : OMA.R_Oppermann_oppermann_conjecture_parts_ii_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro x _ hx h
  by_cases c : x < 6501
  · exact key h0 (by omega) c h hx
  · exact key h1 (by omega) (by omega) h hx
