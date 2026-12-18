import OMAReductions.R_Erdos562_erdos_562_R1_H2_R1_H1_R1
import Mathlib

/-! Finite 2-colour Ramsey theorem for `k`-subsets, by induction on `k` and then on the two sizes:
remove a vertex `v`, colour each `k`-subset `p` of the rest by `c (insert v p)`, take a large
monochromatic set `T` for that colouring, and recurse inside `T` with one size lowered; adding `v`
back restores it (`oma_ins`). The step uses `k = 3`. -/

theorem oma_ins {V : Type} [DecidableEq V] {k : ℕ} {c : Finset V → Bool} {b : Bool} {v : V}
    {S : Finset V} (h1 : ∀ p ⊆ S, p.card = k → c (insert v p) = b)
    (h2 : ∀ e ⊆ S, e.card = k + 1 → c e = b) : ∀ e ⊆ insert v S, e.card = k + 1 → c e = b := by
  intro e he hc
  by_cases hv : v ∈ e
  · rw [← Finset.insert_erase hv]
    exact h1 _ (Finset.subset_insert_iff.1 he) (by simp [Finset.card_erase_of_mem hv, hc])
  · exact h2 e (Finset.erase_eq_of_notMem hv ▸ Finset.subset_insert_iff.1 he) hc

theorem oma_ramsey (k : ℕ) : ∀ a b : ℕ, ∃ K : ℕ, ∀ {V : Type} [DecidableEq V] (U : Finset V), K ≤ U.card →
    ∀ c : Finset V → Bool, (∃ S ⊆ U, S.card = a ∧ ∀ e ⊆ S, e.card = k → c e = true) ∨
      (∃ S ⊆ U, S.card = b ∧ ∀ e ⊆ S, e.card = k → c e = false) := by
  induction k with
  | zero =>
    intro a b
    refine ⟨a + b, fun U hU c => ?_⟩
    obtain ⟨S, hS, hc⟩ := Finset.exists_subset_card_eq (show a ≤ U.card by omega)
    obtain ⟨T, hT, hd⟩ := Finset.exists_subset_card_eq (show b ≤ U.card by omega)
    cases h : c ∅
    · exact .inr ⟨T, hT, hd, fun e _ he => by rwa [Finset.card_eq_zero.1 he]⟩
    · exact .inl ⟨S, hS, hc, fun e _ he => by rwa [Finset.card_eq_zero.1 he]⟩
  | succ k ih =>
    have E {V : Type} (e : Finset V) (he : e ⊆ ∅) (h : e.card = k + 1) : False := by
      rw [Finset.subset_empty.1 he, Finset.card_empty] at h; omega
    intro a
    induction a with
    | zero => exact fun b => ⟨0, fun U _ c => .inl ⟨∅, Finset.empty_subset _, rfl, fun e he h => (E e he h).elim⟩⟩
    | succ a iha =>
      intro b
      induction b with
      | zero => exact ⟨0, fun U _ c => .inr ⟨∅, Finset.empty_subset _, rfl, fun e he h => (E e he h).elim⟩⟩
      | succ b ihb =>
        obtain ⟨K₁, h₁⟩ := iha (b + 1)
        obtain ⟨K₂, h₂⟩ := ihb
        obtain ⟨K, hK⟩ := ih K₁ K₂
        refine ⟨K + 1, fun U hU c => ?_⟩
        obtain ⟨v, hv⟩ := Finset.card_pos.1 (show 0 < U.card by omega)
        have hU := Finset.erase_subset v U
        rcases hK (U.erase v) (by rw [Finset.card_erase_of_mem hv]; omega) (fun p => c (insert v p)) with
          ⟨T, hT, hTc, hTe⟩ | ⟨T, hT, hTc, hTe⟩
        · rcases h₁ T hTc.ge c with ⟨S, hS, hSc, hSe⟩ | ⟨S, hS, hSc, hSe⟩
          · exact .inl ⟨insert v S, Finset.insert_subset hv (hS.trans (hT.trans hU)),
              by rw [Finset.card_insert_of_notMem fun h => (Finset.mem_erase.1 (hT (hS h))).1 rfl, hSc],
              oma_ins (fun p hp => hTe p (hp.trans hS)) hSe⟩
          · exact .inr ⟨S, hS.trans (hT.trans hU), hSc, hSe⟩
        · rcases h₂ T hTc.ge c with ⟨S, hS, hSc, hSe⟩ | ⟨S, hS, hSc, hSe⟩
          · exact .inl ⟨S, hS.trans (hT.trans hU), hSc, hSe⟩
          · exact .inr ⟨insert v S, Finset.insert_subset hv (hS.trans (hT.trans hU)),
              by rw [Finset.card_insert_of_notMem fun h => (Finset.mem_erase.1 (hT (hS h))).1 rfl, hSc],
              oma_ins (fun p hp => hTe p (hp.trans hS)) hSe⟩

theorem OMA.solution : OMA.R_Erdos562_erdos_562_R1_H2_R1_H1_R1.H2 := by
  intro n
  obtain ⟨K, hK⟩ := oma_ramsey 3 n n
  refine ⟨K, fun c => ?_⟩
  rcases hK Finset.univ (by simp) c with ⟨S, -, hS, he⟩ | ⟨S, -, hS, he⟩ <;> exact ⟨S, hS, _, he⟩
