import OMAReductions.R_oeis_a004000_R2
import Mathlib

/-!
Finite part of RATS for `1 ≤ m ≤ 1000`. Within 31 steps the orbit of every such `m` reaches `r^[19] 1 = 556667777`
or one of the cycle points `111, 117, 1223, 78` (periods 8, 2, 18, 2); the kernel finds the step.
`r` is the kernel-computable form of a RATS step, through `rats_eq_insertionSort` proved in the reduction file.
-/

namespace OMA.A004000H1

/-- Kernel-computable form of one RATS step. -/
def r (n : ℕ) : ℕ :=
  Nat.ofDigits 10 (((Nat.digits 10 (n + OMA.S_oeis_a004000.rev n)).insertionSort
    (· ≤ ·))).reverse

theorem rats_eq : OMA.S_oeis_a004000.rats = r :=
  funext fun n => (OMA.R_oeis_a004000_R2.rats_eq_insertionSort n).symm

def go : ℕ → ℕ → Bool
  | _, 0 => false
  | x, f + 1 => x == 556667777 || x == 111 || x == 117 || x == 1223 || x == 78 || go (r x) f

theorem go_sound : ∀ f x, go x f = true → ∃ i, r^[i] x = 556667777 ∨ r^[i] x = 111 ∨ r^[i] x = 117 ∨
    r^[i] x = 1223 ∨ r^[i] x = 78
  | 0, x, h => by simp [go] at h
  | f + 1, x, h => by
    simp only [go, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with ((((h | h) | h) | h) | h) | h
    iterate 5 exact ⟨0, by simp [h]⟩
    obtain ⟨i, hi⟩ := go_sound f _ h
    exact ⟨i + 1, hi⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem allok : (r^[19] 1 == 556667777 && r^[8] 111 == 111 && r^[2] 117 == 117 && r^[18] 1223 == 1223 &&
    r^[2] 78 == 78 && (List.range 1000).all fun m => go (m + 1) 31) = true := by decide +kernel

end OMA.A004000H1

open OMA.A004000H1 in
theorem OMA.solution : OMA.R_oeis_a004000_R2.H1 := by
  intro m h1 h2
  have h := allok
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨⟨⟨hA, c1⟩, c2⟩, c3⟩, c4⟩, h⟩ := h
  have hm := h (m - 1) (by omega)
  rw [Nat.sub_add_cancel h1] at hm
  obtain ⟨i, hi⟩ := go_sound _ _ hm
  rw [rats_eq]
  have cyc : ∀ z p, r^[p] z = z → r^[i] m = z → 0 < p → ∃ i p : ℕ, 0 < p ∧ r^[i + p] m = r^[i] m :=
    fun z p hz hm hp => ⟨i, p, hp, by rw [add_comm, Function.iterate_add_apply, hm, hz]⟩
  rcases hi with hi | hi | hi | hi | hi
  · exact Or.inl ⟨i, 19, hi.trans hA.symm⟩
  · exact Or.inr (cyc _ _ c1 hi (by norm_num))
  · exact Or.inr (cyc _ _ c2 hi (by norm_num))
  · exact Or.inr (cyc _ _ c3 hi (by norm_num))
  · exact Or.inr (cyc _ _ c4 hi (by norm_num))
