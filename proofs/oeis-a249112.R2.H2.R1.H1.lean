import OMAReductions.R_oeis_a249112_R2_H2_R1

/-! Kernel search for the two witnesses `k₁ < k₂ < 200`; `C q` (no factor up to `180`) certifies `q` prime
below `181 ^ 2`. -/

namespace A249112s

def C (q : ℕ) : Bool := decide (2 ≤ q) && Nat.gcd q (Nat.factorial 180) == 1

theorem C_prime {q : ℕ} (h : C q = true) (hq : q < 32761) : q.Prime := by
  simp only [C, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  by_contra hn
  have h2 := Nat.minFac_sq_le_self (by omega) hn
  have hd := Nat.minFac_prime (show q ≠ 1 by omega)
  have := Nat.dvd_gcd (Nat.minFac_dvd q) (Nat.dvd_factorial hd.pos (show q.minFac ≤ 180 by nlinarith))
  rw [h.2, Nat.dvd_one] at this
  exact hd.one_lt.ne' this

set_option maxRecDepth 100000 in
theorem hc : (List.range' 10001 2500).all (fun n => (List.range' 1 199).any fun a =>
    C (n + a * (a + 1) / 2) && (List.range' (a + 1) (199 - a)).any fun b => C (n + b * (b + 1) / 2)) = true := by
  decide +kernel

theorem T_le {a : ℕ} (h : a < 200) : a * (a + 1) / 2 ≤ 19900 :=
  (Nat.div_le_div_right (Nat.mul_le_mul (by omega : a ≤ 199) (by omega : a + 1 ≤ 200))).trans (by norm_num)

end A249112s

open A249112s in
theorem OMA.solution : OMA.R_oeis_a249112_R2_H2_R1.H1 := by
  intro n h1 h2 _
  obtain ⟨a, ha, h⟩ := List.any_eq_true.1 (List.all_eq_true.1 hc n (List.mem_range'_1.2 ⟨by omega, by omega⟩))
  rw [Bool.and_eq_true] at h
  obtain ⟨b, hb, h'⟩ := List.any_eq_true.1 h.2
  rw [List.mem_range'_1] at ha hb
  have := T_le (a := a) (by omega)
  have := T_le (a := b) (by omega)
  exact ⟨a, b, by omega, by omega, C_prime h.1 (by omega), C_prime h' (by omega)⟩
