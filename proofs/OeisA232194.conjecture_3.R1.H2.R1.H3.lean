import OMAReductions.R_OeisA232194_conjecture_3_R1_H2_R1
import Mathlib

theorem OMA.A232194.w (n x : ℕ) (h0 : 0 < x) (h1 : 0 < n - x) (h2 : x + (n - x) = n)
    (h3 : (n * x + (n - x)).Prime) (h4 : (n * (n - x) + x).Prime) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ (n * x + y).Prime ∧ (n * y + x).Prime :=
  ⟨x, n - x, h0, h1, h2, h3, h4⟩

set_option maxHeartbeats 8000000 in
theorem OMA.solution : OMA.R_OeisA232194_conjecture_3_R1_H2_R1.H3 := by
  intro n h1 h2
  interval_cases n <;> first | (refine OMA.A232194.w _ 1805 ?_ ?_ ?_ ?_ ?_ <;> norm_num <;> done) | (refine OMA.A232194.w _ 1385 ?_ ?_ ?_ ?_ ?_ <;> norm_num <;> done) | (refine OMA.A232194.w _ 1091 ?_ ?_ ?_ ?_ ?_ <;> norm_num <;> done) | (refine OMA.A232194.w _ 689 ?_ ?_ ?_ ?_ ?_ <;> norm_num <;> done) | (refine OMA.A232194.w _ 539 ?_ ?_ ?_ ?_ ?_ <;> norm_num <;> done) | (refine OMA.A232194.w _ 671 ?_ ?_ ?_ ?_ ?_ <;> norm_num <;> done) | (refine OMA.A232194.w _ 233 ?_ ?_ ?_ ?_ ?_ <;> norm_num <;> done) | (refine OMA.A232194.w _ 1013 ?_ ?_ ?_ ?_ ?_ <;> norm_num <;> done) | (refine OMA.A232194.w _ 785 ?_ ?_ ?_ ?_ ?_ <;> norm_num <;> done) | (refine OMA.A232194.w _ 1349 ?_ ?_ ?_ ?_ ?_ <;> norm_num <;> done) | (refine OMA.A232194.w _ 1811 ?_ ?_ ?_ ?_ ?_ <;> norm_num <;> done) | (refine OMA.A232194.w _ 965 ?_ ?_ ?_ ?_ ?_ <;> norm_num <;> done) | (refine OMA.A232194.w _ 779 ?_ ?_ ?_ ?_ ?_ <;> norm_num <;> done) | (refine OMA.A232194.w _ 825 ?_ ?_ ?_ ?_ ?_ <;> norm_num <;> done) | (refine OMA.A232194.w _ 257 ?_ ?_ ?_ ?_ ?_ <;> norm_num <;> done) | (refine OMA.A232194.w _ 1757 ?_ ?_ ?_ ?_ ?_ <;> norm_num <;> done) | (refine OMA.A232194.w _ 1751 ?_ ?_ ?_ ?_ ?_ <;> norm_num <;> done) | (refine OMA.A232194.w _ 359 ?_ ?_ ?_ ?_ ?_ <;> norm_num <;> done) | (refine OMA.A232194.w _ 173 ?_ ?_ ?_ ?_ ?_ <;> norm_num <;> done) | (refine OMA.A232194.w _ 741 ?_ ?_ ?_ ?_ ?_ <;> norm_num <;> done) | (refine OMA.A232194.w _ 101 ?_ ?_ ?_ ?_ ?_ <;> norm_num <;> done) | (refine OMA.A232194.w _ 831 ?_ ?_ ?_ ?_ ?_ <;> norm_num <;> done) | (refine OMA.A232194.w _ 175 ?_ ?_ ?_ ?_ ?_ <;> norm_num <;> done) | (refine OMA.A232194.w _ 203 ?_ ?_ ?_ ?_ ?_ <;> norm_num <;> done) | (refine OMA.A232194.w _ 311 ?_ ?_ ?_ ?_ ?_ <;> norm_num <;> done) | (refine OMA.A232194.w _ 1793 ?_ ?_ ?_ ?_ ?_ <;> norm_num <;> done) | (refine OMA.A232194.w _ 45 ?_ ?_ ?_ ?_ ?_ <;> norm_num <;> done)
