import OMAReductions.R_oeis_a277879_R1

/-! The first 200 primes are below 1224 (`Nat.count`, checked with `C`); for each odd prime `p < 1224` a
kernel search finds `r` with `q = (p - 1) * r - 1`. `C q` holds exactly for the primes below `161 ^ 2`. -/

namespace A277879s

def C (q : ℕ) : Bool := decide (2 ≤ q) && decide (q < 25921) &&
  (Nat.gcd q (Nat.factorial 160) == 1 || decide (q ≤ 160) && Nat.gcd q (q - 1).factorial == 1)

theorem C_prime {q : ℕ} (h : C q = true) : q.Prime := by
  simp only [C, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at h
  obtain ⟨⟨h0, hq⟩, h⟩ := h
  by_contra hn
  have h2 := Nat.minFac_sq_le_self (by omega) hn
  have hd := Nat.minFac_prime (show q ≠ 1 by omega)
  have h3 := hd.two_le
  have hlt : q.minFac < q := by nlinarith
  have key : ∀ k, q.minFac ≤ k → Nat.gcd q k.factorial = 1 → False := fun k hk hg => by
    have := Nat.dvd_gcd (Nat.minFac_dvd q) (Nat.dvd_factorial hd.pos hk)
    rw [hg, Nat.dvd_one] at this
    exact hd.one_lt.ne' this
  rcases h with h | ⟨-, h⟩
  · exact key 160 (by nlinarith) h
  · exact key (q - 1) (by omega) h

theorem C_of_prime {p : ℕ} (hp : p.Prime) (hq : p < 25921) : C p = true := by
  simp only [C, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq]
  have := hp.two_le
  refine ⟨⟨this, hq⟩, ?_⟩
  rcases Nat.lt_or_ge 160 p with h | h
  · exact Or.inl ((Nat.Prime.coprime_iff_not_dvd hp).2 (by rw [hp.dvd_factorial]; omega))
  · exact Or.inr ⟨h, (Nat.Prime.coprime_iff_not_dvd hp).2 (by rw [hp.dvd_factorial]; omega)⟩

theorem hcount : Nat.count Nat.Prime 1223 = 199 := by
  rw [Nat.count_eq_card_filter_range, Finset.filter_congr (q := fun x => C x = true)
    fun x hx => ⟨fun h => C_of_prime h (by simp at hx; omega), C_prime⟩]
  decide +kernel

set_option maxRecDepth 100000 in
theorem hc : (List.range' 3 1221).all (fun p => !C p || (List.range 30).any fun r =>
    C r && C ((p - 1) * r - 1) && decide (r < (p - 1) * r - 1)) = true := by
  decide +kernel

end A277879s

open A277879s in
theorem OMA.solution : OMA.R_oeis_a277879_R1.H1 := by
  intro n h1 h2
  have hm := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hp := Nat.prime_nth_prime (n - 1)
  have h0 := (Nat.prime_nth_prime 0).two_le
  have hlo : Nat.nth Nat.Prime 0 < Nat.nth Nat.Prime (n - 1) := hm (show 0 < n - 1 by omega)
  have hhi : Nat.nth Nat.Prime (n - 1) ≤ 1223 := by
    rw [← Nat.nth_count (p := Nat.Prime) (n := 1223) (by norm_num), hcount]
    exact hm.monotone (by omega)
  show ∃ r q, OMA.S_oeis_a277879.Rep (Nat.nth Nat.Prime (n - 1)) r q
  generalize Nat.nth Nat.Prime (n - 1) = P at hp hlo hhi ⊢
  obtain ⟨m, rfl⟩ : ∃ m, P = m + 1 := ⟨P - 1, by omega⟩
  have h := List.all_eq_true.1 hc (m + 1) (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  rw [C_of_prime hp (by omega), Bool.not_true, Bool.false_or] at h
  obtain ⟨r, -, h⟩ := List.any_eq_true.1 h
  simp only [Nat.add_sub_cancel, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨r, m * r - 1, C_prime h.1.1, C_prime h.1.2, h.2, by rw [add_mul, one_mul]; omega⟩
