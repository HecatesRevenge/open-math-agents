import OMAReductions.R_oeis_a343973_R1_H1_R1

/-! For each `j` the kernel shows `3 * 2 ^ j + 1` or `3 * 2 ^ (j + 1) + 1` composite: by a common factor
with the product `M` of the primes below `1000` (`sf`), or else by failing the base-`2` Fermat test (`fe`). -/

namespace A343973

def mpow (p b fuel : ℕ) : ℕ → ℕ :=
  Nat.rec (fun e => b ^ e % p) (fun _ r e => ((r (e / 16)) ^ 16 * b ^ (e % 16)) % p) fuel

theorem mpow_eq (p b fuel e : ℕ) : mpow p b fuel e = b ^ e % p := by
  induction fuel generalizing e with
  | zero => rfl
  | succ f ih =>
    show ((mpow p b f (e / 16)) ^ 16 * b ^ (e % 16)) % p = _
    rw [ih]
    calc _ = ((b ^ (e / 16)) ^ 16 * b ^ (e % 16)) % p := ((Nat.mod_modEq (b ^ (e / 16)) p).pow 16).mul_right _
      _ = _ := by rw [← pow_mul, ← pow_add, Nat.mul_comm (e / 16) 16, Nat.div_add_mod]

/-- The product of the primes below `1000`. -/
def M : ℕ := 0xbe0f0c31d0243c3e18b15e7eb8fd4a97f3ae4a5a61753efe596658ed204dbc89152cce4f6d45ff31e75e47af0d9ee0769cc2359ed51b3d07670fa3841bfb1ab25c81a32286bc76a00d1099cda6579441ac501c02fc26f0af5f8cc3be08a0bf94463ca1907448cce8674a9e295c0ae0e69e87c82733ac3152cbb92ef1bcbd031323b19855bf71377f659746fb77fab5061f6f26bf8cac3eb81bfac313af73f48414820594f2bbfa1772ed42696

def sf (v : ℕ) : Bool := decide (1 < Nat.gcd v M ∧ Nat.gcd v M < v)

def fe (v : ℕ) : Bool := decide (Nat.Coprime 2 v ∧ mpow v 2 (v.log2 / 4 + 1) (v - 1) ≠ 1 % v)

theorem sfn {v : ℕ} (h : sf v = true) (hp : v.Prime) : False := by
  simp only [sf, decide_eq_true_eq] at h
  have := (Nat.dvd_prime hp).1 (Nat.gcd_dvd_left v M); omega

theorem fen {v : ℕ} (h : fe v = true) (hp : v.Prime) : False := by
  simp only [fe, decide_eq_true_eq] at h
  exact h.2 (by rw [mpow_eq]; exact Nat.ModEq.pow_card_sub_one_eq_one hp h.1)

set_option maxHeartbeats 0 in
theorem hc : (List.range 4994).all fun i => sf (3 * 2 ^ (i + 6) + 1) || sf (3 * 2 ^ (i + 6 + 1) + 1) ||
    fe (3 * 2 ^ (i + 6) + 1) || fe (3 * 2 ^ (i + 6 + 1) + 1) := by
  decide +kernel

end A343973

theorem OMA.solution : OMA.R_oeis_a343973_R1_H1_R1.H1 := by
  intro j h1 h2 hA hB
  have h := List.all_eq_true.1 A343973.hc (j - 6) (List.mem_range.2 (by omega))
  rw [show j - 6 + 6 = j by omega] at h
  simp only [Bool.or_eq_true] at h
  rcases h with ((h | h) | h) | h
  · exact A343973.sfn h hA
  · exact A343973.sfn h hB
  · exact A343973.fen h hA
  · exact A343973.fen h hB
