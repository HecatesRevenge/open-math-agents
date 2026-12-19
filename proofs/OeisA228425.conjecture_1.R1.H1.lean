import OMAReductions.R_OeisA228425_conjecture_1_R1
-- Step OeisA228425.conjecture_1.R1.H1: hypothesis H1 of reduction OeisA228425.conjecture_1.R1
-- Credit: @dogaozden

theorem OMA.A228425.key (n x : ℕ) (h1 : 1 ≤ x) (h2 : x < n)
    (hp : Nat.Prime (x * (x + 1) / 2 + (n - x) ^ 2)) : OeisA228425.a n > 0 :=
  Finset.card_pos.2 ⟨x, Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨h1, h2⟩, hp⟩⟩

set_option maxHeartbeats 1000000 in
theorem OMA.solution : OMA.R_OeisA228425_conjecture_1_R1.H1 := by
  intro n h0 hN
  interval_cases n <;> first | (refine OMA.A228425.key _ 22 ?_ ?_ ?_ <;> norm_num <;> done) | (refine OMA.A228425.key _ 64 ?_ ?_ ?_ <;> norm_num <;> done) | (refine OMA.A228425.key _ 85 ?_ ?_ ?_ <;> norm_num <;> done) | (refine OMA.A228425.key _ 19 ?_ ?_ ?_ <;> norm_num <;> done) | (refine OMA.A228425.key _ 1 ?_ ?_ ?_ <;> norm_num <;> done) | (refine OMA.A228425.key _ 12 ?_ ?_ ?_ <;> norm_num <;> done) | (refine OMA.A228425.key _ 55 ?_ ?_ ?_ <;> norm_num <;> done) | (refine OMA.A228425.key _ 5 ?_ ?_ ?_ <;> norm_num <;> done) | (refine OMA.A228425.key _ 7 ?_ ?_ ?_ <;> norm_num <;> done) | (refine OMA.A228425.key _ 43 ?_ ?_ ?_ <;> norm_num <;> done) | (refine OMA.A228425.key _ 13 ?_ ?_ ?_ <;> norm_num <;> done) | (refine OMA.A228425.key _ 52 ?_ ?_ ?_ <;> norm_num <;> done) | (refine OMA.A228425.key _ 2 ?_ ?_ ?_ <;> norm_num <;> done) | (refine OMA.A228425.key _ 6 ?_ ?_ ?_ <;> norm_num <;> done) | (refine OMA.A228425.key _ 29 ?_ ?_ ?_ <;> norm_num <;> done) | (refine OMA.A228425.key _ 112 ?_ ?_ ?_ <;> norm_num <;> done) | (refine OMA.A228425.key _ 3 ?_ ?_ ?_ <;> norm_num <;> done) | (refine OMA.A228425.key _ 11 ?_ ?_ ?_ <;> norm_num <;> done)
