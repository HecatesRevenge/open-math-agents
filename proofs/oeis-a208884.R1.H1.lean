import OMAReductions.R_oeis_a208884_R1

/-! One walk along the recurrence from `a 1 = 1` erases each value it meets from the list of the odd
`m ≤ 303`; the kernel checks the list is empty within 74217 steps. -/

open OMA.S_oeis_a208884

private def oddF : ℕ → ℕ → ℕ
  | 0, x => x
  | f+1, x => if x % 2 = 0 ∧ 0 < x then oddF f (x / 2) else x

private theorem oddF_eq : ∀ f x, x ≤ f → oddF f x = oddPart x := by
  intro f
  induction f with
  | zero =>
    intro x hx
    have : x = 0 := by omega
    subst this
    simp [oddF, oddPart]
  | succ f ih =>
    intro x hx
    unfold oddF
    split_ifs with h
    · rw [ih (x / 2) (by omega)]
      obtain ⟨y, rfl⟩ : ∃ y, x = 2 * y := ⟨x / 2, by omega⟩
      have hy : y ≠ 0 := by omega
      simp only [oddPart]
      rw [Nat.mul_div_cancel_left y (by norm_num : 0 < 2),
        padicValNat.mul (by norm_num) hy, padicValNat.self (by norm_num), pow_add, pow_one,
        Nat.mul_div_mul_left _ _ (by norm_num : 0 < 2)]
    · simp only [oddPart]
      by_cases hx0 : x = 0
      · subst hx0; simp
      · have hodd : ¬ 2 ∣ x := by omega
        rw [padicValNat.eq_zero_of_not_dvd hodd]; simp

private theorem a_succ (n : ℕ) (hn : 1 ≤ n) : a (n + 1) = oddF (a n + n + 1) (a n + n + 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [oddF_eq _ _ le_rfl]
  simp only [a]
  congr 1

private def go : ℕ → ℕ → ℕ → List ℕ → Bool
  | _, _, _, [] => true
  | 0, _, _, _ :: _ => false
  | f + 1, n, v, x :: l => go f (n + 1) (oddF (v + n + 1) (v + n + 1)) (if v ≤ 303 then (x :: l).erase v else x :: l)

private theorem spec : ∀ f n v L, go f n v L → 1 ≤ n → a n = v → ∀ m ∈ L, ∃ k, 1 ≤ k ∧ a k = m := by
  intro f
  induction f with
  | zero => rintro n v (_ | ⟨x, l⟩) h - - m hm <;> simp [go] at h hm
  | succ f ih =>
    rintro n v (_ | ⟨x, l⟩) h hn hv m hm
    · simp at hm
    by_cases e : m = v
    · exact ⟨n, hn, hv.trans e.symm⟩
    refine ih _ _ _ h (by omega) (by rw [a_succ n hn, hv]) m ?_
    split_ifs
    · exact (List.mem_erase_of_ne e).2 hm
    · exact hm

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_oeis_a208884_R1.H1 := by
  rintro m hm ⟨k, rfl⟩
  exact spec 74217 1 1 (List.range' 1 152 2) (by decide +kernel) le_rfl rfl _ (List.mem_range'.2 ⟨k, by omega, by omega⟩)
