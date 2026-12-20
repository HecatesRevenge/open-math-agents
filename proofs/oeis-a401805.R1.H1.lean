import OMAReductions.R_oeis_a401805_R1
import Mathlib.Data.Nat.Prime.Factorial

namespace A401805s

def F : ℕ := Nat.factorial 216

/-- Exactly the primes below `217 ^ 2` (no factor up to `216`, or below itself). -/
def C (q : ℕ) : Bool :=
  decide (2 ≤ q) && (Nat.gcd q F == 1 || decide (q ≤ 216) && Nat.gcd q (q - 1).factorial == 1)

theorem C_prime {q : ℕ} (h : C q = true) (hq : q < 47089) : q.Prime := by
  simp only [C, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at h
  by_contra hn
  have h2 := Nat.minFac_sq_le_self (by omega) hn
  have hd := Nat.minFac_prime (show q ≠ 1 by omega)
  have h3 := hd.two_le
  have hlt : q.minFac < q := by nlinarith
  have key : ∀ k, q.minFac ≤ k → Nat.gcd q k.factorial = 1 → False := fun k hk hg => by
    have := Nat.dvd_gcd (Nat.minFac_dvd q) (Nat.dvd_factorial hd.pos hk)
    rw [hg, Nat.dvd_one] at this
    exact hd.one_lt.ne' this
  rcases h.2 with h | ⟨-, h⟩
  · exact key 216 (by nlinarith) h
  · exact key (q - 1) (by omega) h

theorem C_of_prime {p : ℕ} (hp : p.Prime) : C p = true := by
  simp only [C, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq]
  have := hp.two_le
  refine ⟨this, ?_⟩
  rcases Nat.lt_or_ge 216 p with h | h
  · have : Nat.Coprime p (Nat.factorial 216) :=
      (Nat.Prime.coprime_iff_not_dvd hp).2 (by rw [hp.dvd_factorial]; omega)
    exact Or.inl this
  · have : Nat.Coprime p (Nat.factorial (p - 1)) :=
      (Nat.Prime.coprime_iff_not_dvd hp).2 (by rw [hp.dvd_factorial]; omega)
    exact Or.inr ⟨h, this⟩

def EL : List ℕ := [739, 907, 1579, 2851, 3607, 4153, 6073, 7789, 10663, 12637, 18451, 46807]

set_option maxRecDepth 100000 in
theorem hc : (List.range' 1 7802 6).all (fun p => !C p || EL.contains p || (List.range 73).any fun m =>
    decide ((3 * m + 1) * (3 * m + 2) + 5 ≤ p) && C (p - (3 * m + 1) * (3 * m + 2)) &&
      C (p - (3 * m + 1) * (3 * m + 2) + 2)) = true := by
  decide +kernel

end A401805s

open A401805s in
theorem OMA.solution : OMA.R_oeis_a401805_R1.H1 := by
  intro p hp h6 hle hex
  have h := List.all_eq_true.1 hc p (List.mem_range'.2 ⟨p / 6, by omega, by omega⟩)
  rw [C_of_prime hp, Bool.not_true, Bool.false_or, Bool.or_eq_true] at h
  rcases h with h | h
  · exact (hex (by simpa [EL] using h)).elim
  · obtain ⟨m, -, h⟩ := List.any_eq_true.1 h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨m, h.1.1, C_prime h.1.2 (by omega), C_prime h.2 (by omega)⟩
