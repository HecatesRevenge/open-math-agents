import OMAReductions.R_oeis_a068869_R1_H2_R1

/-! For each `n` the kernel walks upward carrying `n!` and finds a prime `q ∈ (n, n + 160]` with
`(n! + n ^ 2) ^ ((q - 1) / 2) ≡ q - 1 (mod q)`, so `n! + n ^ 2` is not a square (Euler's criterion,
`euler` from @markgoho's proof). `C q` certifies `q` prime below `76 ^ 2`. -/

namespace A068869s

def C (q : ℕ) : Bool := decide (2 ≤ q) && decide (q < 5776) &&
  (Nat.gcd q (Nat.factorial 75) == 1 || decide (q ≤ 75) && Nat.gcd q (q - 1).factorial == 1)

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
  · exact key 75 (by nlinarith) h
  · exact key (q - 1) (by omega) h

theorem euler (q x : ℕ) (hq : q.Prime) (h3 : 3 ≤ q) (h : x ^ ((q - 1) / 2) % q = q - 1) :
    ¬ IsSquare x := by
  rintro ⟨t, rfl⟩
  have hodd : q % 2 = 1 := by
    rcases hq.eq_two_or_odd with h2 | h2
    · omega
    · exact h2
  have he : (t * t) ^ ((q - 1) / 2) = t ^ (q - 1) := by
    rw [← pow_two, ← pow_mul]
    have : 2 * ((q - 1) / 2) = q - 1 := by omega
    rw [this]
  rw [he] at h
  by_cases hd : q ∣ t
  · have hz : t ^ (q - 1) % q = 0 :=
      Nat.mod_eq_zero_of_dvd (dvd_pow hd (by omega))
    omega
  · have hc : Nat.Coprime t q := ((Nat.Prime.coprime_iff_not_dvd hq).mpr hd).symm
    have hf := Nat.ModEq.pow_totient hc
    rw [Nat.totient_prime hq] at hf
    have h1 : t ^ (q - 1) % q = 1 % q := hf
    rw [Nat.mod_eq_of_lt (by omega : 1 < q)] at h1
    omega

def W (i f : ℕ) : Bool := (List.range' (i + 1) 160).any fun q =>
  C q && decide (3 ≤ q) && ((f + i ^ 2) % q) ^ ((q - 1) / 2) % q == q - 1

theorem W_sound {i f : ℕ} (h : W i f = true) : ¬ IsSquare (f + i ^ 2) := by
  obtain ⟨q, -, h⟩ := List.any_eq_true.1 h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  exact euler q _ (C_prime h.1.1) h.1.2 (by rw [Nat.pow_mod]; exact h.2)

def go : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | k + 1, i, f => (i % 2 == 0 || C i || W i f) && go k (i + 1) (f * (i + 1))

theorem go_sound : ∀ k i f, f = i.factorial → go k i f = true → ∀ j < k, Odd (i + j) → ¬ (i + j).Prime →
    ¬ IsSquare ((i + j).factorial + (i + j) ^ 2) := by
  intro k
  induction k with
  | zero => intro i f _ _ j hj; omega
  | succ k ih =>
    intro i f hf h j hj hodd hnp
    simp only [go, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    rcases j with _ | j
    · rw [Nat.add_zero] at hodd hnp ⊢
      rcases h.1 with h1 | h1
      · rcases h1 with h1 | h1
        · rw [Nat.odd_iff] at hodd; omega
        · exact (hnp (C_prime h1)).elim
      · rw [← hf]; exact W_sound h1
    · have e : i + (j + 1) = i + 1 + j := by omega
      rw [e] at hodd hnp ⊢
      exact ih (i + 1) (f * (i + 1)) (by rw [Nat.factorial_succ, hf, Nat.mul_comm]) h.2 j (by omega) hodd hnp

set_option maxRecDepth 100000 in
theorem hgo : go 4968 33 (Nat.factorial 33) = true := by decide +kernel

end A068869s

theorem OMA.solution : OMA.R_oeis_a068869_R1_H2_R1.H1 := by
  intro n h1 h2 hodd hnp
  obtain ⟨j, rfl⟩ : ∃ j, n = 33 + j := ⟨n - 33, by omega⟩
  exact A068869s.go_sound 4968 33 _ rfl A068869s.hgo j (by omega) hodd hnp
