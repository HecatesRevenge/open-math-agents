import OMAReductions.R_oeis_a191858_R1_H2_R1_H2_R1
import Mathlib

theorem OMA.A191858.w (m j : ℕ) (hp : (m ^ 2 + j).Prime) (h1 : m ^ 2 < m ^ 2 + j)
    (h2 : m ^ 2 + j < (m + 1) ^ 2) : ∃ p : ℕ, p.Prime ∧ m ^ 2 < p ∧ p < (m + 1) ^ 2 :=
  ⟨_, hp, h1, h2⟩

set_option maxHeartbeats 8000000 in
theorem OMA.solution : OMA.R_oeis_a191858_R1_H2_R1_H2_R1.H2 := by
  intro m h1 h2
  interval_cases m <;> first | (refine OMA.A191858.w _ 1423 ?_ ?_ ?_ <;> norm_num <;> done) | (refine OMA.A191858.w _ 652 ?_ ?_ ?_ <;> norm_num <;> done) | (refine OMA.A191858.w _ 163 ?_ ?_ ?_ <;> norm_num <;> done) | (refine OMA.A191858.w _ 2608 ?_ ?_ ?_ <;> norm_num <;> done) | (refine OMA.A191858.w _ 742 ?_ ?_ ?_ <;> norm_num <;> done) | (refine OMA.A191858.w _ 193 ?_ ?_ ?_ <;> norm_num <;> done) | (refine OMA.A191858.w _ 2062 ?_ ?_ ?_ <;> norm_num <;> done) | (refine OMA.A191858.w _ 343 ?_ ?_ ?_ <;> norm_num <;> done) | (refine OMA.A191858.w _ 487 ?_ ?_ ?_ <;> norm_num <;> done) | (refine OMA.A191858.w _ 1738 ?_ ?_ ?_ <;> norm_num <;> done) | (refine OMA.A191858.w _ 49 ?_ ?_ ?_ <;> norm_num <;> done) | (refine OMA.A191858.w _ 142 ?_ ?_ ?_ <;> norm_num <;> done)
