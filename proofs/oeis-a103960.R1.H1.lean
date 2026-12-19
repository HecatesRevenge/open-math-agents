import OMAReductions.R_oeis_a103960_R1

/-! `C x` says `2 ≤ x < 6093 ^ 2` and `x` is coprime to `(min (x - 1) 6092)!`, which for such `x` is
equivalent to primality. The kernel checks that every `q < 104730` passing `C` has a witness `w ≤ 409`,
and that at least 10000 numbers below 104730 pass `C`, so the first 10000 primes are all below it. -/

private def C (x : ℕ) : Bool := 2 ≤ x && x < 37124649 && Nat.gcd x (min (x - 1) 6092).factorial == 1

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
  refine pr h.1.1 ?_ h.2
  rcases le_total x 6093 with h5 | h5
  · rw [min_eq_left (by omega), Nat.sub_add_cancel (by omega)]
    nlinarith
  · rw [min_eq_right (by omega)]
    omega

private theorem cP {x : ℕ} (h : x.Prime) (hx : x < 37124649) : C x := by
  simp only [C, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  exact ⟨⟨h.two_le, hx⟩, (h.coprime_iff_not_dvd).2 fun hd => by
    have := (h.dvd_factorial).1 hd
    have := h.two_le
    omega⟩

private theorem cnt : ∀ m ≤ 37124649, Nat.count Nat.Prime m = Nat.count (fun x => C x = true) m
  | 0, _ => by simp
  | m + 1, h => by
    rw [Nat.count_succ, Nat.count_succ, cnt m (by omega)]
    by_cases hp : m.Prime
    · simp [hp, cP hp (by omega)]
    · simp [hp, show ¬C m = true from fun hc => hp (pC hc)]

private def W (q : ℕ) : Bool := (List.range' 2 408).any fun w => C w && decide (w ≤ q) && C (q * w - 2)

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_oeis_a103960_R1.H1 := by
  have h1 : (List.range 104730).all (fun q => !C q || W q) = true := by decide +kernel
  have h2 : 10000 ≤ Nat.count (fun x => C x = true) 104730 := by decide +kernel
  intro n _ _
  unfold OMA.S_oeis_a103960.prime
  have hq := Nat.prime_nth_prime (n - 1)
  have hlt : Nat.nth Nat.Prime (n - 1) < 104730 := Nat.nth_lt_of_lt_count (by rw [cnt _ (by norm_num)]; omega)
  have := List.all_eq_true.1 h1 _ (List.mem_range.2 hlt)
  simp only [cP hq (by omega), W, Bool.not_true, Bool.false_or, List.any_eq_true, Bool.and_eq_true,
    decide_eq_true_eq] at this
  obtain ⟨w, -, ⟨h3, h4⟩, h5⟩ := this
  exact ⟨w, pC h3, h4, pC h5⟩
