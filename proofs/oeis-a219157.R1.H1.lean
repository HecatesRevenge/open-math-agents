import OMAReductions.R_oeis_a219157_R1

/-! `C` decides primality below `231 ^ 2` (no factor up to `230`). `T` lists the lesser twin primes
`q < 10500`; the kernel finds, for each `n ∈ (30000, 40000]` other than `38451`, a `q ∈ T` whose
partner `p` (`n + q` if `n % 6 = 2`, else `n - (1 + (6 - n % 6) % 6) q`) is a greater twin prime. -/

open OMA.S_oeis_a219157

private def F : ℕ := Nat.factorial 230

private def C (x : ℕ) : Bool := 2 ≤ x && x < 53361 && Nat.gcd x (if x ≤ 231 then (x - 1).factorial else F) == 1

private theorem pr {n m : ℕ} (h : 2 ≤ n) (h' : n < (m + 1) ^ 2) (hc : Nat.gcd n m.factorial = 1) :
    n.Prime := by
  by_contra hp
  have := Nat.minFac_sq_le_self (by omega) hp
  have h2 := Nat.minFac_prime (show n ≠ 1 by omega)
  have h3 : n.minFac ≤ m := by nlinarith [h2.two_le]
  have := Nat.dvd_gcd (Nat.minFac_dvd n) (Nat.dvd_factorial h2.pos h3)
  rw [hc] at this
  exact h2.one_lt.ne' (Nat.dvd_one.mp this)

private theorem pC {x : ℕ} (h : C x) : x.Prime := by
  simp only [C, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  split_ifs at h3 with h4
  · exact pr h1 (by rw [Nat.sub_add_cancel (by omega)]; nlinarith) h3
  · exact pr (m := 230) h1 (by norm_num; omega) h3

private def T : List ℕ := (List.range 10500).filter fun q => C q && C (q + 2)

private def K (n p q : ℕ) : Bool :=
  decide (if n % 6 = 2 then p - q = n ∧ 2 * q < n else p + (1 + (6 - n % 6) % 6) * q = n) &&
    decide (q < p) && C p && C (p - 2)

theorem hc : (List.range 40001).all fun n => n ≤ 30000 || n == 38451 ||
    T.any fun q => K n (if n % 6 = 2 then n + q else n - (1 + (6 - n % 6) % 6) * q) q := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a219157_R1.H1 := by
  intro n h1 h2 h3
  have h := List.all_eq_true.1 hc n (List.mem_range.2 (by omega))
  simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, List.any_eq_true, T, List.mem_filter,
    K, Bool.and_eq_true] at h
  rcases h with (h | rfl) | ⟨q, ⟨-, h4, h5⟩, ⟨⟨h6, h7⟩, h8⟩, h9⟩
  · omega
  · simp at h3
  · exact ⟨_, q, pC h8, pC h4, h7, pC h9, pC h5, h6⟩
