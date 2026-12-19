import OMAReductions.R_oeis_a159805_R1
import Mathlib

theorem OMA.A159805.w (m j : ℕ) (h1 : (2 * m) ^ 2 - (2 * m - 1) ≤ (2 * m) ^ 2 - j)
    (h2 : (2 * m) ^ 2 - j < (2 * m) ^ 2) (hp : ((2 * m) ^ 2 - j).Prime) : 1 ≤ OMA.S_oeis_a159805.a m :=
  Finset.card_pos.mpr ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨h1, h2⟩, hp⟩⟩

set_option maxHeartbeats 1000000 in
theorem OMA.solution : OMA.R_oeis_a159805_R1.H1 := by
  intro m h1 h2
  interval_cases m <;> first | (refine OMA.A159805.w _ 17 ?_ ?_ ?_ <;> norm_num <;> done) | (refine OMA.A159805.w _ 5 ?_ ?_ ?_ <;> norm_num <;> done) | (refine OMA.A159805.w _ 41 ?_ ?_ ?_ <;> norm_num <;> done) | (refine OMA.A159805.w _ 143 ?_ ?_ ?_ <;> norm_num <;> done) | (refine OMA.A159805.w _ 3 ?_ ?_ ?_ <;> norm_num <;> done) | (refine OMA.A159805.w _ 125 ?_ ?_ ?_ <;> norm_num <;> done) | (refine OMA.A159805.w _ 59 ?_ ?_ ?_ <;> norm_num <;> done) | (refine OMA.A159805.w _ 7 ?_ ?_ ?_ <;> norm_num <;> done) | (refine OMA.A159805.w _ 11 ?_ ?_ ?_ <;> norm_num <;> done) | (refine OMA.A159805.w _ 1 ?_ ?_ ?_ <;> norm_num <;> done) | (refine OMA.A159805.w _ 27 ?_ ?_ ?_ <;> norm_num <;> done)
