import OMAReductions.R_oeis_a092940_R1

/-! `prime n ≤ 541` for `n ≤ 100` (`Nat.count`, checked with `C`). For `n ≥ 3` a kernel search gives a prime
`p ∈ (P, 2 P)` with `2 P - p` prime, so `a n > P = prime n`; `a 1 = 2` and `a 2 = 3` are decided through `C`.
`C q` holds exactly for the primes below `33 ^ 2`. -/

namespace A092940s

open OMA.S_oeis_a092940

def C (q : ℕ) : Bool := decide (2 ≤ q) && decide (q < 1089) &&
  (Nat.gcd q (Nat.factorial 32) == 1 || decide (q ≤ 32) && Nat.gcd q (q - 1).factorial == 1)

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
  · exact key 32 (by nlinarith) h
  · exact key (q - 1) (by omega) h

theorem C_of_prime {p : ℕ} (hp : p.Prime) (hq : p < 1089) : C p = true := by
  simp only [C, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq]
  have := hp.two_le
  refine ⟨⟨this, hq⟩, ?_⟩
  rcases Nat.lt_or_ge 32 p with h | h
  · exact Or.inl ((Nat.Prime.coprime_iff_not_dvd hp).2 (by rw [hp.dvd_factorial]; omega))
  · exact Or.inr ⟨h, (Nat.Prime.coprime_iff_not_dvd hp).2 (by rw [hp.dvd_factorial]; omega)⟩

theorem hC {q : ℕ} (hq : q < 1089) : q.Prime ↔ C q = true := ⟨fun h => C_of_prime h hq, C_prime⟩

theorem nthP {k n : ℕ} (hp : n.Prime) (h : ((Finset.range n).filter fun x => C x = true).card = k)
    (hn : n ≤ 1089) : Nat.nth Nat.Prime k = n := by
  rw [← h, ← Finset.filter_congr fun x hx => hC (by rw [Finset.mem_range] at hx; omega),
    ← Nat.count_eq_card_filter_range]
  exact Nat.nth_count hp

theorem n0 : Nat.nth Nat.Prime 0 = 2 := nthP (by norm_num) (by decide +kernel) (by norm_num)

theorem n1 : Nat.nth Nat.Prime 1 = 3 := nthP (by norm_num) (by decide +kernel) (by norm_num)

theorem n2 : Nat.nth Nat.Prime 2 = 5 := nthP (by norm_num) (by decide +kernel) (by norm_num)

theorem n99 : Nat.nth Nat.Prime 99 = 541 := nthP (by norm_num) (by decide +kernel) (by norm_num)

theorem a_eq {n P : ℕ} (hP : prime n = P) (h : P ≤ 541) :
    a n = ((Finset.range (2 * P)).filter fun p => C p = true ∧ C (2 * P - p) = true).sup id := by
  unfold a
  rw [hP]
  exact congrArg (Finset.sup · id) (Finset.filter_congr fun x hx => by
    rw [Finset.mem_range] at hx
    rw [hC (q := x) (by omega), hC (q := 2 * P - x) (by omega)])

set_option maxRecDepth 100000 in
theorem hc : (List.range' 5 537).all (fun P => !C P || (List.range' (P + 1) (P - 1)).any fun p =>
    C p && C (2 * P - p)) = true := by
  decide +kernel

end A092940s

open OMA.S_oeis_a092940 A092940s in
theorem OMA.solution : OMA.R_oeis_a092940_R1.H1 := by
  intro n h1 h2
  rcases (show n = 1 ∨ n = 2 ∨ 3 ≤ n by omega) with rfl | rfl | h3
  · exact ⟨fun _ => Or.inl rfl, fun _ => by
      rw [a_eq (n := 1) (P := 2) n0 (by norm_num), show prime 1 = 2 from n0]; decide +kernel⟩
  · exact ⟨fun _ => Or.inr rfl, fun _ => by
      rw [a_eq (n := 2) (P := 3) n1 (by norm_num), show prime 2 = 3 from n1]; decide +kernel⟩
  refine ⟨fun he => absurd he ?_, fun h => by omega⟩
  have hm := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hp := Nat.prime_nth_prime (n - 1)
  have hlo : Nat.nth Nat.Prime 2 ≤ Nat.nth Nat.Prime (n - 1) := hm.monotone (by omega)
  have hhi : Nat.nth Nat.Prime (n - 1) ≤ Nat.nth Nat.Prime 99 := hm.monotone (by omega)
  rw [n2] at hlo
  rw [n99] at hhi
  have hpn : prime n = Nat.nth Nat.Prime (n - 1) := rfl
  generalize Nat.nth Nat.Prime (n - 1) = P at hp hlo hhi hpn
  rw [a_eq hpn hhi, hpn]
  have h := List.all_eq_true.1 hc P (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  rw [C_of_prime hp (by omega), Bool.not_true, Bool.false_or] at h
  obtain ⟨p, hp', h⟩ := List.any_eq_true.1 h
  rw [List.mem_range'_1] at hp'
  rw [Bool.and_eq_true] at h
  have hmem : p ∈ (Finset.range (2 * P)).filter fun p => C p = true ∧ C (2 * P - p) = true :=
    Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), h⟩
  have := Finset.le_sup (f := id) hmem
  intro he
  rw [he] at this
  exact absurd (show p ≤ P from this) (by omega)
