import OMAReductions.R_oeis_a299439_R1

/-!
For every `n` from 445 through 4353 the kernel finds five entries `a ≤ b ≤ c ≤ e` and
`d = (a + b + c + e + n - 5) / (a b c e - 1)`, all below `n`, whose product equals their sum plus
`n - 5` ones. `row_sound` (from the earlier proof) turns such a row into a representation by `n - 1`.
-/

namespace A299439

open OMA.S_oeis_a299439

/-- The row gives the entries greater than one. The other entries are ones. -/
private def rowChecks (n : ℕ) (xs : List ℕ) : Bool :=
  decide (2 ≤ n ∧ xs.length ≤ n ∧ xs.prod = xs.sum + (n - xs.length)) &&
    xs.all (fun x => decide (1 ≤ x ∧ x < n))

private theorem row_sound {n : ℕ} {xs : List ℕ} (h : rowChecks n xs = true) :
    ¬ IsLeast {k | Represents k n} n := by
  obtain ⟨count, entries⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨two, len, product⟩ := of_decide_eq_true count
  intro least
  let full := xs ++ List.replicate (n - xs.length) 1
  have fullLength : full.length = n := by simp [full, Nat.add_sub_of_le len]
  let v : Fin n → ℕ := fun i => full[i.val]'(by rw [fullLength]; exact i.isLt)
  have encode : List.ofFn v = full := by
    apply List.ext_getElem
    · simp [fullLength]
    · intro j j1 j2
      simp [v]
  have rep : Represents (n-1) n := by
    refine ⟨v, ?_, ?_⟩
    · intro i
      have mem : v i ∈ full := List.getElem_mem (l := full) _
      rw [List.mem_append] at mem
      rcases mem with hm | hm
      · have bounds := of_decide_eq_true (List.all_eq_true.mp entries _ hm)
        omega
      · have eq := List.eq_of_mem_replicate hm
        omega
    · rw [← List.prod_ofFn, ← List.sum_ofFn, encode]
      simpa [full, List.prod_append, List.sum_append] using product
  have lower := least.2 (show n-1 ∈ {k | Represents k n} from rep)
  omega

def T (lo len : ℕ) : Bool := (List.range' lo len).all fun n =>
  (List.range' 1 2).any fun a => (List.range' a (12 - a)).any fun b =>
    (List.range' b (40 - b)).any fun c => (List.range' c (40 - c)).any fun e =>
      rowChecks n [a, b, c, e, (a + b + c + e + n - 5) / (a * b * c * e - 1)]

set_option maxRecDepth 100000 in
theorem h0 : T 445 977 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h1 : T 1422 1466 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h2 : T 2888 1466 = true := by decide +kernel

theorem key {lo len n : ℕ} (hT : T lo len = true) (hl : lo ≤ n) (hn : n < lo + len) :
    ¬ IsLeast {k | Represents k n} n := by
  obtain ⟨a, -, h⟩ := List.any_eq_true.1 (List.all_eq_true.1 hT n (List.mem_range'_1.2 ⟨hl, hn⟩))
  obtain ⟨b, -, h⟩ := List.any_eq_true.1 h
  obtain ⟨c, -, h⟩ := List.any_eq_true.1 h
  obtain ⟨e, -, h⟩ := List.any_eq_true.1 h
  exact row_sound h

end A299439

open A299439 in
theorem OMA.solution : OMA.R_oeis_a299439_R1.H3 := by
  intro n hn1 hn2
  by_cases c1 : n < 1422
  · exact key h0 (by omega) c1
  by_cases c2 : n < 2888
  · exact key h1 (by omega) c2
  exact key h2 (by omega) (by omega)
