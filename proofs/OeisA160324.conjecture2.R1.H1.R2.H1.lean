-- Credit: @MBimrose
import OMAReductions.R_OeisA160324_conjecture2_R1_H1_R2
import Mathlib.Tactic

/-! Step H1 of the merged reduction OeisA160324.conjecture2.R1.H1.R2.

With `r = 6*y-1`, `s = 4*z-1`, a signed representation of `n` reads `24*x^2+r^2+3*s^2 = 24*n+4`.
* `L`: a dilation by 169 of the form `24*a^2+r^2+3*s^2` (`a = |x|`) reaching natural coordinates for
  `169*n+28`. In each class of `(y+2*z) % 4` one of a few integral similarities `(A, R, S)` has
  `R, S ≥ 0` and `A ≡ 0 (mod 2)`, `R ≡ -2 (mod 12)`, `S ≡ -2 (mod 8)` (the sector cover of
  reductions/OeisA160324.conjecture2.R1.H1.R3.lean); then `(A/2, (R+2)/12, (S+2)/8)` are the square,
  pentagonal and hexagonal coordinates.
* the dilation by 49 `(5*x+r, 24*x-5*r, -7*s)` is integral on signed coordinates.
`8281*n+1380 = 169*(49*n+8)+28` and `28561*n+4760 = 169*(169*n+28)+28`. -/

open OeisA160324 OMA.R_OeisA160324_conjecture2_R1_H1_R2

abbrev O (A R S : ℤ) : Prop := 0≤R ∧ 0≤S ∧ A%2=0 ∧ (R+2)%12=0 ∧ (S+2)%8=0

theorem OMA.solution : OMA.R_OeisA160324_conjecture2_R1_H1_R2.H1 := by
  have L (n : ℕ) (x y z : ℤ) (t : 2*(n:ℤ) = 2*x^2+(3*y^2-y)+2*(2*z^2-z)) :
      ∃ w : Fin 3 → ℕ, 169*n+28 = ∑ i : Fin 3, polygonalNumber (3+(i:ℕ)+1) (w i) := by
    obtain ⟨a, r, s, ha, hr, hs, N⟩ : ∃ a r s : ℤ, 0≤a ∧ r=6*y-1 ∧ s=4*z-1 ∧ 24*a^2+r^2+3*s^2 = 24*n+4 :=
      ⟨|x|, _, _, abs_nonneg x, rfl, rfl, by rw [sq_abs]; linear_combination -12*t⟩
    obtain ⟨A, R, S, p, h⟩ : ∃ A R S : ℤ, O A R S ∧ 24*A^2+R^2+3*S^2 = 676*(24*n+4) := by
      rcases (by omega : (y+2*z)%4=0 ∨ (y+2*z)%4=1 ∨ (y+2*z)%4=2 ∨ (y+2*z)%4=3) with k|k|k|k
      on_goal 1 =>
        obtain h|h|h|h : O (-2*a+r+9*s) (96*a+17*r-3*s) (48*a-11*r+5*s) ∨
          O (2*a+r+9*s) (120*a+8*r-6*s) (-24*a+14*r-4*s) ∨ O (2*a+4*r+6*s) (120*a-7*r+9*s) (-24*a-9*r+19*s) ∨
          O (26*a) (-r-45*s) (-15*r+s) := by omega
      on_goal 5 =>
        obtain h|h|h|h|h : O (-2*a+r-9*s) (96*a+17*r+3*s) (48*a-11*r-5*s) ∨
          O (-2*a+5*r-3*s) (-24*a+8*r+42*s) (72*a+2*r+4*s) ∨ O (-2*a+5*r-3*s) (120*a-r-15*s) (-24*a-5*r-23*s) ∨
          O (26*a) (-r+45*s) (-15*r-s) ∨ O (-2*a+5*r+3*s) (-24*a+8*r-42*s) (72*a+2*r-4*s) := by omega
      on_goal 10 =>
        obtain h|h|h|h|h : O (-2*a+4*r+6*s) (96*a-10*r+24*s) (48*a+8*r-14*s) ∨
          O (-2*a-4*r+6*s) (-24*a+17*r+33*s) (72*a+r+5*s) ∨ O (-2*a+4*r-6*s) (96*a-10*r-24*s) (-48*a-8*r-14*s) ∨
          O (26*a) (-r-45*s) (15*r-s) ∨ O (26*a) (-13*r+39*s) (-13*r-13*s) := by omega
      on_goal 15 =>
        obtain h|h|h|h : O (-2*a+4*r+6*s) (96*a-10*r+24*s) (48*a+8*r-14*s) ∨
          O (2*a+r+9*s) (-24*a-25*r+9*s) (72*a-3*r-s) ∨ O (2*a+4*r+6*s) (-24*a+17*r-33*s) (72*a+r-5*s) ∨
          O (-2*a+5*r-3*s) (-24*a+8*r+42*s) (72*a+2*r+4*s) := by omega
      all_goals exact ⟨_, _, _, h, by linear_combination 676*N⟩
    obtain ⟨u, hu⟩ : ∃ u : ℕ, A = 2*u ∨ A = -(2*u) := ⟨(A/2).natAbs, by omega⟩
    obtain ⟨v, rfl⟩ : ∃ v : ℕ, R = 12*v-2 := ⟨((R+2)/12).toNat, by omega⟩
    obtain ⟨w, rfl⟩ : ∃ w : ℕ, S = 8*w-2 := ⟨((S+2)/8).toNat, by omega⟩
    refine ⟨![u, v, w], ?_⟩
    rw [Fin.sum_univ_three]
    change 169*n+28 = polygonalNumber 4 u+polygonalNumber 5 v+polygonalNumber 6 w
    have h4 := twice_cast 2 u
    have h5 := twice_cast 3 v
    have h6 := twice_cast 4 w
    norm_num1 at h4 h5 h6
    zify
    rcases hu with rfl|rfl <;> linarith
  intro n x y z t
  obtain ⟨a, b, c, h⟩ := positive_to_signed (L n x y z t)
  rw [show 8281*n+1380 = 169*(49*n+8)+28 by ring, show 28561*n+4760 = 169*(169*n+28)+28 by ring]
  exact ⟨L _ (5*x+6*y-1) (4*x-5*y+1) (-7*z+2) (by push_cast; linear_combination 49*t), L _ a b c h⟩
