import OMAReductions.R_OeisA223086_conjecture_R1
/-! Step `OeisA223086.conjecture.R1.H1`. -/

namespace Racer223
open OeisA223086

def safe (x : ℕ) : ℕ := let y := step x; if y = 64 then 0 else y

def block : ℕ → ℕ → ℕ
  | 0, x => safe x
  | d+1, x => block d (block d x)

theorem block_eq (d x : ℕ) : block d x = safe^[2^d] x := by
  induction d generalizing x with
  | zero => rfl
  | succ d ih =>
    simp only [block,ih,pow_succ,Nat.mul_two,Function.iterate_add_apply]

def inverse (y : ℕ) := if y%3 = 0 then 2*(y/3) else if y%3 = 1 then 4*(y/3)+1 else 4*(y/3)+3

theorem inj : Function.Injective step := by
  have hleft (a : ℕ) : inverse (step a) = a := by
    let q := a/4
    have e : a=4*q ∨ a=4*q+1 ∨ a=4*q+2 ∨ a=4*q+3 := by dsimp [q]; omega
    rcases e with e | e | e | e <;> rw [e] <;> unfold step inverse <;> split_ifs <;> omega
  exact Function.LeftInverse.injective hleft

theorem noReturn (x n : ℕ) (h : safe^[n] x ≠ 0) :
    safe^[n] x = step^[n] x ∧ ∀ j<n, step^[j+1] x ≠ 64 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply'] at h
    have hp : safe^[n] x ≠ 0 := by
      rintro z
      rw [z] at h
      exact h rfl
    obtain ⟨he,hh⟩ := ih hp
    have hy : step (safe^[n] x) ≠ 64 := by
      intro hy
      exact h (by simp [safe,hy])
    refine ⟨?_, ?_⟩
    · rw [Function.iterate_succ_apply' safe, Function.iterate_succ_apply' step, safe, if_neg hy, he]
    · intro j hj
      by_cases hje : j = n
      · subst j
        rwa [Function.iterate_succ_apply', ← he]
      · exact hh j (by omega)

theorem unique (N : ℕ) (h : ∀ j<N, step^[j+1] 64 ≠ 64) (i j : ℕ)
    (hi : i≤N) (hj : j≤N) (he : step^[i] 64 = step^[j] 64) : i=j := by
  wlog hl : i ≤ j generalizing i j
  · exact (this j i hj hi he.symm (by omega)).symm
  by_contra hn
  obtain ⟨t,ht⟩ : ∃ t, j = i+(t+1) := ⟨j-i-1,by omega⟩
  rw [ht,Function.iterate_add_apply] at he
  exact h t (by omega) ((inj.iterate i) he).symm
def Reach (k v : ℕ) := safe^[k] 64 = v
theorem extend {k x y : ℕ} (h : Reach k x) (b : block 11 x = y) :
    Reach (2048+k) y := by
  unfold Reach at h ⊢
  rw [Function.iterate_add_apply,h]
  exact (block_eq 11 x).symm.trans b
/-- The state after `2048 * k` steps (the earlier proof of this step listed the states as numerals and
checked each block of 2048 steps; here the kernel runs all 200704 steps once). -/
def st : ℕ → ℕ
  | 0 => 64
  | k + 1 => match st k with
    | 0 => block 11 0
    | x + 1 => block 11 (x + 1)

theorem st_succ (k : ℕ) : st (k + 1) = block 11 (st k) := by
  rw [st]; split <;> rename_i h <;> rw [h]

theorem reach : ∀ k, Reach (2048 * k) (st k)
  | 0 => rfl
  | k + 1 => by
    rw [show 2048 * (k + 1) = 2048 + 2048 * k by omega]; exact extend (reach k) (st_succ k).symm
end Racer223
open Racer223
set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_OeisA223086_conjecture_R1.H1 := by
  intro i j hi hj hik hjk h
  have endval : safe^[200704] 64 = st 98 := reach 98
  have hp : safe^[200704] 64 ≠ 0 := by rw [endval]; decide +kernel
  have h' := unique 200704 (noReturn 64 200704 hp).2 (i-1) (j-1) (by omega) (by omega) h
  omega
