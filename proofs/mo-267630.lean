import OMAStatements.S_mo_267630

open OMA.S_mo_267630

/-! `comm x` is a derivation of `A`. Expanding `comm g C_J`, for each generator `g`, down to brackets of
generators, replacing those by the defining relations (read both ways) and moving the central `Z`
to the left of `P` and `Q` leaves an identity of noncommutative polynomials. -/

theorem OMA.solution : type_of% @OMA.S_mo_267630.main := by
  intro A _ _ r
  have K (x y : A) : comm x y = x*y-y*x := rfl
  have M (x y z : A) : comm x (y*z) = comm x y*z+y*comm x z := by simp only [K]; noncomm_ring
  have D (x y z : A) : comm x (y+z) = comm x y+comm x z := by simp only [K]; noncomm_ring
  have B (x y z : A) : comm x (y-z) = comm x y-comm x z := by simp only [K]; noncomm_ring
  have T (x : A) : comm x 2 = 0 := by simp only [K]; noncomm_ring
  have S (x : A) : comm x x = 0 := sub_self _
  have U {x y v : A} (h : comm y x = v) : comm x y = -v := by rw [← h]; simp only [K]; noncomm_ring
  obtain ⟨H, E, F, P, Q, Z, a, b, c, d, e, f, g, h, i, j, k, l, n, o, p⟩ := r
  refine ⟨⟨g, h, i, e, f, S Z⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [jacobiCasimir, shiftedH, shiftedE, shiftedF, M, D, B, T, S, a, b, c, d, e, f, g, h, i, j, k,
      l, n, o, p, U a, U b, U c, U d, U e, U f, U g, U h, U i, U j, U k, U l, U n, U o, U p,
      sub_eq_zero.1 e, sub_eq_zero.1 f, mul_neg, neg_mul, neg_zero, mul_zero, zero_mul] <;>
    noncomm_ring
