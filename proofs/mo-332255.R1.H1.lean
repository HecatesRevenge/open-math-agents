import OMAReductions.R_mo_332255_R1

/-! For each `p ≤ 15000` coprime to `min (p - 1) 123 !` (all primes) the kernel finds `m` with
`q = (m * m) ^ (p - 2) % p` prime and `q * m * m % p = 1`; primality of `q < 124 ^ 2` is a gcd
with a factorial. -/

namespace M332255s

def C (q : ℕ) : Bool := 2 ≤ q && Nat.gcd q (min (q - 1) 123).factorial == 1

theorem C_prime {q : ℕ} (h : C q = true) (hq : q < 15376) : q.Prime := by
  simp only [C, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  by_contra hn
  have h2 := Nat.minFac_sq_le_self (by omega) hn
  have hd := Nat.minFac_prime (show q ≠ 1 by omega)
  have := hd.two_le
  have hlt : q.minFac < q := by nlinarith
  have : q.minFac ≤ min (q - 1) 123 := le_min (by omega) (by nlinarith)
  have := Nat.dvd_gcd (Nat.minFac_dvd q) (Nat.dvd_factorial hd.pos this)
  rw [h.2, Nat.dvd_one] at this
  exact hd.one_lt.ne' this

set_option maxRecDepth 100000 in
theorem hc : (List.range' 6 14995).all (fun p => Nat.gcd p (min (p - 1) 123).factorial != 1 ||
    (List.range' 2 121).any fun m => decide (m * m < p) && C ((m * m) ^ (p - 2) % p) &&
      (m * m) ^ (p - 2) % p * (m * m) % p == 1) = true := by decide +kernel

end M332255s

theorem OMA.solution : OMA.R_mo_332255_R1.H1 := by
  intro p hp h5 h1
  have h := List.all_eq_true.1 M332255s.hc p (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  have hco : Nat.gcd p (min (p - 1) 123).factorial = 1 :=
    (Nat.Prime.coprime_iff_not_dvd hp).2 (by rw [hp.dvd_factorial]; omega)
  rw [Bool.or_eq_true, hco] at h
  obtain ⟨m, -, h⟩ := List.any_eq_true.1 (h.resolve_left (by decide))
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨hmp, hC⟩, he⟩ := h
  have hq := Nat.mod_lt ((m * m) ^ (p - 2)) (by omega : 0 < p)
  refine ⟨_, m, M332255s.C_prime hC (by omega), hq, by rw [sq]; exact hmp, ?_⟩
  rw [Nat.ModEq, sq, he, Nat.one_mod_eq_one.2 (by omega)]
