import OMAReductions.R_oeis_a128913_R1

/-! The kernel walks `n = 1, …, 3000` carrying `π n` (stepped with `C`, exact below `56 ^ 2`) and finds a prime
`p ∈ (2 a n, 2 a (n + 1))`; `C q` certifies `q` prime below `2001 ^ 2`. -/

namespace A128913s

open OMA.S_oeis_a128913

/-- `2000!`, as two products of a thousand factors. -/
def F : ℕ := ((List.range 2).map fun b => (List.range' (1000 * b + 1) 1000).prod).prod

theorem dvdF {d : ℕ} (h1 : 1 ≤ d) (h2 : d ≤ 2000) : d ∣ F :=
  (List.dvd_prod (List.mem_range'_1.2 ⟨by omega, by omega⟩ :
    d ∈ List.range' (1000 * ((d - 1) / 1000) + 1) 1000)).trans
    (List.dvd_prod (List.mem_map.2 ⟨_, List.mem_range.2 (by omega), rfl⟩))

def C (q : ℕ) : Bool := decide (2 ≤ q) && decide (q < 4004001) &&
  ((Nat.gcd q F == 1 || decide (q < 3136) && Nat.gcd q (Nat.factorial 55) == 1) ||
    decide (q ≤ 55) && Nat.gcd q (q - 1).factorial == 1)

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

theorem C_of_prime {p : ℕ} (hp : p.Prime) (hq : p < 3136) : C p = true := by
  simp only [C, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq]
  have := hp.two_le
  refine ⟨⟨this, by omega⟩, ?_⟩
  rcases Nat.lt_or_ge 55 p with h | h
  · exact Or.inl (Or.inr ⟨hq, (Nat.Prime.coprime_iff_not_dvd hp).2 (by rw [hp.dvd_factorial]; omega)⟩)
  · exact Or.inr ⟨h, (Nat.Prime.coprime_iff_not_dvd hp).2 (by rw [hp.dvd_factorial]; omega)⟩

theorem pc_succ (m : ℕ) (hm : m + 1 < 3136) :
    Nat.primeCounting (m + 1) = Nat.primeCounting m + if C (m + 1) = true then 1 else 0 := by
  rw [Nat.primeCounting_eq_primeCounting'_succ, Nat.primeCounting_eq_primeCounting'_succ]
  unfold Nat.primeCounting'
  rw [Nat.count_succ]
  by_cases hp : (m + 1).Prime
  · rw [if_pos hp, if_pos (C_of_prime hp hm)]
  · rw [if_neg hp, if_neg (fun h => hp (C_prime h))]

def go : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | k + 1, n, c => (List.range' (2 * (n * c) + 1)
      (2 * ((n + 1) * (c + if C (n + 1) = true then 1 else 0)) - 2 * (n * c) - 1)).any C &&
      go k (n + 1) (c + if C (n + 1) = true then 1 else 0)

theorem go_sound : ∀ k n c, n + k ≤ 3002 → c = Nat.primeCounting n → go k n c = true → ∀ j < k,
    ∃ p, p.Prime ∧ 2 * a (n + j) < p ∧ p < 2 * a (n + j + 1) := by
  intro k
  induction k with
  | zero => intro n c _ _ _ j hj; omega
  | succ k ih =>
    intro n c hk hc h j hj
    have hc' := pc_succ n (by omega)
    rw [← hc] at hc'
    simp only [go, Bool.and_eq_true] at h
    rcases j with _ | j
    · obtain ⟨p, hp, h1⟩ := List.any_eq_true.1 h.1
      rw [List.mem_range'_1, ← hc'] at hp
      refine ⟨p, C_prime h1, ?_, ?_⟩ <;> simp only [a, Nat.add_zero, ← hc] <;> omega
    · rw [show n + (j + 1) = n + 1 + j by omega]
      exact ih (n + 1) _ (by omega) hc'.symm h.2 j (by omega)

set_option maxRecDepth 100000 in
theorem hgo : go 3000 1 0 = true := by decide +kernel

end A128913s

open A128913s in
theorem OMA.solution : OMA.R_oeis_a128913_R1.H1 := by
  intro n h1 h2
  obtain ⟨j, rfl⟩ : ∃ j, n = 1 + j := ⟨n - 1, by omega⟩
  exact go_sound 3000 1 0 (by norm_num) Nat.primeCounting_one.symm hgo j (by omega)
