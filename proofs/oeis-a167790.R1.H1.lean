import OMAReductions.R_oeis_a167790_R1

/-! Three walks over `m < 145268` count the primes, keep the sum `S` of those found so far and multiply
into `P` each prefix sum above `3571`; three walks keep each kernel check small. Each prime below `3572`
divides the first `P` or is in `R1`, each prime in `R1` divides the second `P` or is in `R2`, and each
prime in `R2` divides the third `P`; a prime dividing `P` divides one of its factors. `C` decides
primality below `383 ^ 2`. -/

open OMA.S_oeis_a167790

private def G : ℕ := Nat.factorial 382

private def C (x : ℕ) : Bool := 2 ≤ x && x < 146689 && Nat.gcd x (if x ≤ 383 then (x - 1).factorial else G) == 1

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
  · exact pr (m := 382) h1 (by norm_num; omega) h3

private theorem cP {x : ℕ} (h : x.Prime) (hx : x < 146689) : C x := by
  simp only [C, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  refine ⟨⟨h.two_le, hx⟩, ?_⟩
  split_ifs with h4 <;> refine (h.coprime_iff_not_dvd).2 fun hd => ?_
  · have := (h.dvd_factorial).1 hd
    have := h.two_le
    omega
  · have := (h.dvd_factorial (n := 382)).1 hd
    omega

private theorem cnt : ∀ m ≤ 146689, Nat.count Nat.Prime m = Nat.count (fun x => C x = true) m
  | 0, _ => by simp
  | m + 1, h => by
    rw [Nat.count_succ, Nat.count_succ, cnt m (by omega)]
    by_cases hp : m.Prime
    · simp [hp, cP hp (by omega)]
    · simp [hp, show ¬C m = true from fun hc => hp (pC hc)]

private def go : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ × ℕ × ℕ
  | 0, _, c, S, P => (c, S, P)
  | f + 1, m, c, S, P => if C m && (P != 0 || true) then
      go f (m + 1) (c + 1) (S + m) (if 3571 < S + m then P * (S + m) else P) else go f (m + 1) c S P

private abbrev W (t : ℕ) : Prop := ∃ k, 1 ≤ k ∧ 3571 < primePrefixSum k ∧ t ∣ primePrefixSum k

private theorem spec : ∀ f m c S P, c = Nat.count Nat.Prime m → S = primePrefixSum c → m + f ≤ 146689 →
    (∀ t, t.Prime → t ∣ P → W t) → (go f m c S P).1 = Nat.count Nat.Prime (m + f) ∧
      (go f m c S P).2.1 = primePrefixSum (go f m c S P).1 ∧ ∀ t, t.Prime → t ∣ (go f m c S P).2.2 → W t := by
  intro f
  induction f with
  | zero => intro m c S P hc hS _ h; simp only [go, Nat.add_zero]; exact ⟨hc, hS, h⟩
  | succ f ih =>
    intro m c S P hc hS hm h
    by_cases hp : m.Prime
    · rw [go, if_pos (by simp [cP hp (by omega)]), show m + (f + 1) = m + 1 + f by omega]
      have hS' : S + m = primePrefixSum (c + 1) := by
        simp only [primePrefixSum, Finset.sum_range_succ, prime, Nat.add_sub_cancel] at hS ⊢
        rw [← hS, hc, Nat.nth_count hp]
      refine ih _ _ _ _ (by rw [Nat.count_succ, if_pos hp, hc]) hS' (by omega) fun t ht hd => ?_
      split_ifs at hd with h2
      · rcases (Nat.Prime.dvd_mul ht).1 hd with hd | hd
        · exact h t ht hd
        · exact ⟨c + 1, by omega, hS' ▸ h2, hS' ▸ hd⟩
      · exact h t ht hd
    · rw [go, if_neg (by simp [Bool.eq_false_iff.2 fun e => hp (pC e)]), show m + (f + 1) = m + 1 + f by omega]
      exact ih _ _ _ _ (by rw [Nat.count_succ, if_neg hp, hc, Nat.add_zero]) hS (by omega) h

private def R1 : List ℕ := [1021, 1459, 1567, 1723, 1913, 2213, 2333, 2351, 2417, 2557, 2699, 2797, 2803, 2857,
  3049, 3079, 3089, 3203, 3229, 3257, 3259, 3307, 3319, 3329, 3389, 3407, 3413, 3461, 3533, 3571]

private def R2 : List ℕ := [2557, 3257, 3259, 3329, 3413, 3533]

set_option maxHeartbeats 0 in
private theorem K1 : (go 48423 0 0 0 1).1 = 4981 ∧ (go 48423 0 0 0 1).2.1 = 113533412 ∧
    (List.range 3572).all (fun t => !C t || decide (t ∈ R1) || (go 48423 0 0 0 1).2.2 % t == 0) := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem K2 : (go 48422 48423 4981 113533412 1).1 = 9323 ∧
    (go 48422 48423 4981 113533412 1).2.1 = 427911214 ∧
    R1.all (fun t => decide (t ∈ R2) || (go 48422 48423 4981 113533412 1).2.2 % t == 0) := by
  decide +kernel

set_option maxHeartbeats 0 in
private theorem K3 : R2.all (fun t => (go 48423 96845 9323 427911214 1).2.2 % t == 0) := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a167790_R1.H1 := by
  have h0 : ∀ t, t.Prime → t ∣ 1 → W t := fun t ht h => absurd (Nat.dvd_one.1 h) ht.one_lt.ne'
  obtain ⟨d1, e1, f1⟩ := K1
  obtain ⟨d2, e2, f2⟩ := K2
  obtain ⟨a1, b1, c1⟩ := spec 48423 0 0 0 1 (by simp) (by simp [primePrefixSum]) (by norm_num) h0
  rw [d1] at a1 b1
  obtain ⟨a2, b2, c2⟩ := spec 48422 48423 4981 113533412 1 (by simpa using a1) (by rw [← b1, e1])
    (by norm_num) h0
  rw [d2] at a2 b2
  obtain ⟨-, -, c3⟩ := spec 48423 96845 9323 427911214 1 a2 (by rw [← b2, e2]) (by norm_num) h0
  have h2 : 500 ≤ Nat.count (fun x => C x = true) 3572 := by decide +kernel
  intro n _ _
  unfold prime
  have hq := Nat.prime_nth_prime (n - 1)
  have hlt : Nat.nth Nat.Prime (n - 1) < 3572 := Nat.nth_lt_of_lt_count (by rw [cnt _ (by norm_num)]; omega)
  have hw : W (Nat.nth Nat.Prime (n - 1)) := by
    have := List.all_eq_true.1 f1 _ (List.mem_range.2 hlt)
    simp only [cP hq (by omega), Bool.not_true, Bool.false_or, Bool.or_eq_true, decide_eq_true_eq,
      beq_iff_eq] at this
    rcases this with h | h
    · have := List.all_eq_true.1 f2 _ h
      simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at this
      rcases this with h' | h'
      · exact c3 _ hq (Nat.dvd_of_mod_eq_zero (by simpa using List.all_eq_true.1 K3 _ h'))
      · exact c2 _ hq (Nat.dvd_of_mod_eq_zero h')
    · exact c1 _ hq (Nat.dvd_of_mod_eq_zero h)
  obtain ⟨k, hk, h3, h4⟩ := hw
  exact ⟨k, hk, h4, by omega⟩
