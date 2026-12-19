import OMAReductions.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R1
-- Credit: @LordMike. Shortened from the proof by @iskamag.
import Mathlib.Tactic
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
Reid-Wormald (1983) for near-regular tournaments: every oriented tree on `n ≥ 2` vertices embeds in
every near-regular tournament on `2n - 2` vertices. `oma_rooted`: a tree on `m ≤ d + 1` vertices
embeds in any loopless digraph whose in- and out-degrees are all `≥ d`, with its root sent to any
vertex (remove a leaf, embed the rest, put the leaf at an unused neighbour: `oma_leaf`, `oma_pick`,
`oma_attach`). For the tournament (`d = n - 2`), remove a leaf `l` with neighbour `p` and root the
rest at a vertex of out-degree `n - 1` (if `p → l`) or in-degree `n - 1` (if `l → p`); both exist
because the out-degrees and the in-degrees have the same sum.
-/

open Finset SimpleGraph Digraph SumnerUniversalTournamentConjecture

lemma oma_leaf {W : Type} [Fintype W] [DecidableEq W] {D : Digraph W} {T : SimpleGraph W}
    [DecidableRel T.Adj] (hT : T.IsTree) (hO : D.IsOrientation T) {l : W} (hl : T.degree l = 1) :
    ∃ p, T.Adj l p ∧ (∀ z, T.Adj l z → z = p) ∧
      IsOrientedTree (⟨fun a b => D.Adj a.1 b.1⟩ : Digraph ({l}ᶜ : Set W)) ∧
      Fintype.card ({l}ᶜ : Set W) = Fintype.card W - 1 := by
  obtain ⟨p, hlp, hu⟩ := degree_eq_one_iff_existsUnique_adj.1 hl
  exact ⟨p, hlp, hu, ⟨_, ⟨hT.connected.induce_compl_singleton_of_degree_eq_one hl, hT.isAcyclic.induce _⟩,
    fun a b h => hO.1 _ _ h, fun a b h => hO.2 _ _ h⟩, by rw [Fintype.card_compl_set, Set.card_singleton]⟩

lemma oma_or {W : Type} {D : Digraph W} {T : SimpleGraph W} (hO : D.IsOrientation T) {u v : W}
    (h : T.Adj u v) : D.Adj u v ∨ D.Adj v u :=
  or_iff_not_imp_left.2 fun h' => by_contra fun h'' => h' ((hO.2 _ _ h).2 h'')

lemma oma_pick {V : Type} [Fintype V] [DecidableEq V] {G : Digraph V} [DecidableRel G.Adj]
    (hirr : ∀ v, ¬ G.Adj v v) {A : Finset V} {x : V} (hx : x ∈ A) {P Q : Prop} (hPQ : P ∨ Q)
    (hn : P → ¬ Q) (h1 : P → A.card ≤ (univ.filter fun u => G.Adj x u).card)
    (h2 : Q → A.card ≤ (univ.filter fun u => G.Adj u x).card) :
    ∃ z ∉ A, (P → G.Adj x z) ∧ (Q → G.Adj z x) := by
  have F (s : Finset V) (hs : x ∉ s) (h : A.card ≤ s.card) : ∃ z ∈ s, z ∉ A := by
    by_contra! H
    have := card_le_card (show s ⊆ A.erase x from fun z hz => mem_erase.2 ⟨fun e => hs (e ▸ hz), H z hz⟩)
    rw [card_erase_of_mem hx] at this; have := card_pos.2 ⟨x, hx⟩; omega
  rcases hPQ with hP | hQ
  · obtain ⟨z, hz, hzA⟩ := F _ (by simp [hirr]) (h1 hP)
    exact ⟨z, hzA, fun _ => (mem_filter.1 hz).2, fun hQ => absurd hQ (hn hP)⟩
  · obtain ⟨z, hz, hzA⟩ := F _ (by simp [hirr]) (h2 hQ)
    exact ⟨z, hzA, fun hP => absurd hQ (hn hP), fun _ => (mem_filter.1 hz).2⟩

lemma oma_attach {W V : Type} [DecidableEq W] {D : Digraph W} {T : SimpleGraph W}
    (hO : D.IsOrientation T) {l p : W} (hu : ∀ z, T.Adj l z → z = p) (hp : p ≠ l) {G : Digraph V}
    (f' : (⟨fun a b => D.Adj a.1 b.1⟩ : Digraph ({l}ᶜ : Set W)) →g G) (hf' : Function.Injective f')
    {z : V} (hz : ∀ y, f' y ≠ z) (h1 : D.Adj p l → G.Adj (f' ⟨p, hp⟩) z)
    (h2 : D.Adj l p → G.Adj z (f' ⟨p, hp⟩)) :
    ∃ f : D →g G, Function.Injective f ∧ ∀ w (hw : w ≠ l), f w = f' ⟨w, hw⟩ := by
  refine ⟨⟨fun w => if hw : w = l then z else f' ⟨w, hw⟩, fun {a b} hab => ?_⟩, fun a b e => ?_,
    fun w hw => dif_neg hw⟩
  · by_cases ha : a = l <;> by_cases hb : b = l
    · exact absurd (ha.trans hb.symm) (T.ne_of_adj (hO.1 a b hab))
    · subst ha; obtain rfl := hu b (hO.1 _ _ hab); simpa [hb] using h2 hab
    · subst hb; obtain rfl := hu a (hO.1 _ _ hab).symm; simpa [ha] using h1 hab
    · simp only [ha, hb, ↓reduceDIte]; exact f'.map_adj' hab
  · by_cases ha : a = l <;> by_cases hb : b = l <;> simp only [ha, hb, ↓reduceDIte] at e
    · exact ha.trans hb.symm
    · exact absurd e.symm (hz _)
    · exact absurd e (hz _)
    · exact congrArg Subtype.val (hf' e)

lemma oma_rooted : ∀ m, 1 ≤ m → ∀ {W : Type} [Fintype W] [DecidableEq W] (D : Digraph W),
    Fintype.card W = m → IsOrientedTree D → ∀ (r : W) {V : Type} [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj], (∀ v, ¬ G.Adj v v) → ∀ d, m ≤ d + 1 →
    (∀ v, d ≤ (univ.filter fun u => G.Adj v u).card ∧ d ≤ (univ.filter fun u => G.Adj u v).card) →
    ∀ v0, ∃ f : D →g G, Function.Injective f ∧ f r = v0 := by
  intro m
  induction m with
  | zero => intro h; omega
  | succ m ih =>
    intro _ W _ _ D hW ⟨T, hT, hO⟩ r V _ _ G _ hirr d hmd hdeg v0
    classical
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · have := Fintype.card_le_one_iff.1 hW.le
      exact ⟨⟨fun _ => v0, fun {a b} h => absurd (this a b) (T.ne_of_adj (hO.1 a b h))⟩,
        fun a b _ => this a b, rfl⟩
    have : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
    obtain ⟨l1, l2, h12, h1, h2⟩ := hT.exists_ne_and_degree_eq_one
    obtain ⟨l, hlr, hl⟩ : ∃ l, l ≠ r ∧ T.degree l = 1 :=
      if h : l1 = r then ⟨l2, fun e => h12 (h.trans e.symm), h2⟩ else ⟨l1, h, h1⟩
    obtain ⟨p, hlp, hu, hD', hc⟩ := oma_leaf hT hO hl
    have hp : p ≠ l := (T.ne_of_adj hlp).symm
    obtain ⟨f', hf', hr⟩ := ih (by omega) _ (by omega) hD' ⟨r, hlr.symm⟩ G hirr d (by omega) hdeg v0
    have hA := card_image_of_injective univ hf'
    rw [card_univ, hc] at hA
    obtain ⟨z, hz, h1, h2⟩ := oma_pick hirr (mem_image_of_mem f' (mem_univ ⟨p, hp⟩))
      (oma_or hO hlp.symm) (fun a b => (hO.2 _ _ (hO.1 _ _ a)).1 a b)
      (fun _ => by have := (hdeg (f' ⟨p, hp⟩)).1; omega) (fun _ => by have := (hdeg (f' ⟨p, hp⟩)).2; omega)
    obtain ⟨f, hf, he⟩ := oma_attach hO hu hp f' hf' (z := z) (fun y e => hz (e ▸ mem_image_of_mem f' (mem_univ y))) h1 h2
    exact ⟨f, hf, (he r hlr.symm).trans hr⟩

theorem OMA.solution : OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_R1.H2 := by
  rintro n hn W _ _ D _ hW ⟨T, hT, hO⟩ - - - - V _ _ G _ hV hG - hNR
  classical
  have E (v : V) : (univ.filter fun u => G.Adj v u).card + (univ.filter fun u => G.Adj u v).card =
      2 * n - 3 := by
    have : univ.filter (fun u => G.Adj v u) ∪ univ.filter (fun u => G.Adj u v) = univ.erase v := by
      ext u; simp only [mem_union, mem_filter, mem_univ, true_and, mem_erase, and_true]
      by_cases e : u = v
      · subst e; simp [hG.1]
      · have := hG.2 v u (Ne.symm e); tauto
    rw [← card_union_of_disjoint (disjoint_filter.2 fun u _ h h' =>
      (hG.2 v u fun e => by subst e; exact hG.1 _ h).1 h h'), this, card_erase_of_mem (mem_univ v),
      card_univ, hV]
    omega
  have hs : ∑ v, (univ.filter fun u => G.Adj v u).card = ∑ v, (univ.filter fun u => G.Adj u v).card := by
    simp only [card_filter]; exact sum_comm
  have K {f g : V → ℕ} (hfg : ∑ v, f v = ∑ v, g v) (h : ∀ v, f v ≠ n - 1 → f v = n - 2 ∧ g v = n - 1) :
      ∃ v, f v = n - 1 := by
    by_contra! H
    rw [sum_const_nat fun v _ => (h v (H v)).1, sum_const_nat fun v _ => (h v (H v)).2, card_univ, hV] at hfg
    have := Nat.eq_of_mul_eq_mul_left (by omega) hfg; omega
  obtain ⟨vp, hvp⟩ := K hs fun v h => by have := E v; have := (hNR v).resolve_left h; omega
  obtain ⟨vm, hvm⟩ := K hs.symm fun v h => by have := E v; rcases hNR v with h' | h' <;> omega
  have : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  obtain ⟨l, hl⟩ := hT.exists_vert_degree_one_of_nontrivial
  obtain ⟨p, hlp, hu, hD', hc⟩ := oma_leaf hT hO hl
  have hp : p ≠ l := (T.ne_of_adj hlp).symm
  obtain ⟨f', hf', hr⟩ := oma_rooted (n - 1) (by omega) _ (by omega) hD' ⟨p, hp⟩ G hG.1 (n - 2) (by omega)
    (fun v => by have := E v; rcases hNR v with h | h <;> omega) (if D.Adj p l then vp else vm)
  have hA := card_image_of_injective univ hf'
  rw [card_univ, hc] at hA
  obtain ⟨z, hz, h1, h2⟩ := oma_pick hG.1 (mem_image_of_mem f' (mem_univ ⟨p, hp⟩))
    (oma_or hO hlp.symm) (fun a b => (hO.2 _ _ (hO.1 _ _ a)).1 a b)
    (fun h => by rw [hr, if_pos h]; omega) (fun h => by rw [hr, if_neg ((hO.2 _ _ (hO.1 _ _ h)).1 h)]; omega)
  obtain ⟨f, hf, -⟩ := oma_attach hO hu hp f' hf' (z := z) (fun y e => hz (e ▸ mem_image_of_mem f' (mem_univ y))) h1 h2
  exact ⟨f, hf⟩
