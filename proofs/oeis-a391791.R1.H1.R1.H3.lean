import OMAReductions.R_oeis_a391791_R1_H1_R1

-- Step oeis-a391791.R1.H1.R1.H3: hypothesis H3 of reduction oeis-a391791.R1.H1.R1
-- Credit: @lennyRug

/-! Upper bound for `U` from a table. By `U_norm` the value `U k S x y` is determined by `S` and
`|x - y|`, so it suffices to bound `U |S| S d 0` for every set `S` of unused coins and every
reachable difference `d` (those with `d + ΣS ≤ 66` of the right parity). The table `T` stores a bound
`B S d` for each such pair (one packed row per `S`, in a binary trie indexed by the bit mask of
`S`). `chk` verifies in the kernel that the table is closed under one step of the recursion of
`U`, and `sound` turns this into `U |S| S d 0 ≤ B S d` by induction on `|S|`. -/

namespace OMA.A391791UB

open OMA.S_oeis_a391791 OMA.R_oeis_a391791_R1_H1_R1

/-- A binary trie of packed rows. -/
inductive Tr where
  | lf : ℕ → Tr
  | nd : Tr → Tr → Tr

open Tr

/-- Looks up the row of a bit mask (lowest bit first). -/
def get : Tr → ℕ → ℕ
  | lf v, _ => v
  | nd l r, m => if m % 2 = 0 then get l (m / 2) else get r (m / 2)

/-- The bit mask of a set of coins. -/
def maskOf (S : Finset ℕ) : ℕ := S.sum (fun c => 2 ^ (c - 1))

/-- The sum of a set of coins. -/
def sumS (S : Finset ℕ) : ℕ := S.sum id

/-- The tabulated bound for the state `(S, d)`. -/
def B (T : Tr) (W : ℕ) (S : Finset ℕ) (d : ℕ) : ℕ :=
  (get T (maskOf S) >>> (W * (d / 2))) % 2 ^ W

/-- One step of the recursion of `U`, evaluated on the table. -/
def stepV (T : Tr) (W : ℕ) (S : Finset ℕ) (d : ℕ) : ℕ :=
  if S.card = 0 then d
  else S.sup (fun c => B T W (S.erase c) (d + c)) +
    S.sup (fun c => 2 ^ (S.card - 1) * min d c + B T W (S.erase c) (max d c - min d c))

/-- The table is closed at `S`. -/
def chk (T : Tr) (W N : ℕ) (S : Finset ℕ) : Bool :=
  (List.range (N + 1)).all fun d =>
    !(decide (d + sumS S ≤ N ∧ (d + sumS S) % 2 = N % 2)) || decide (stepV T W S d ≤ B T W S d)

theorem sound (T : Tr) (W N n : ℕ)
    (h : ∀ S ∈ (Finset.Icc 1 n).powerset, chk T W N S = true) :
    ∀ (k : ℕ) (S : Finset ℕ), S ⊆ Finset.Icc 1 n → S.card = k → ∀ d : ℕ, d + sumS S ≤ N →
      (d + sumS S) % 2 = N % 2 → U k S d 0 ≤ B T W S d := by
  intro k
  induction k with
  | zero =>
    intro S hS hc d hd hp
    have h1 := h S (Finset.mem_powerset.mpr hS)
    rw [chk, List.all_eq_true] at h1
    have h2 := h1 d (List.mem_range.mpr (by omega))
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      decide_eq_true_eq] at h2
    rcases h2 with h2 | h2
    · exact absurd ⟨hd, hp⟩ h2
    · simp only [stepV, if_pos hc] at h2
      simpa [U] using h2
  | succ k ih =>
    intro S hS hc d hd hp
    have h1 := h S (Finset.mem_powerset.mpr hS)
    rw [chk, List.all_eq_true] at h1
    have h2 := h1 d (List.mem_range.mpr (by omega))
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      decide_eq_true_eq] at h2
    rcases h2 with h2 | h2
    · exact absurd ⟨hd, hp⟩ h2
    · simp only [stepV, hc, Nat.add_sub_cancel] at h2
      refine le_trans ?_ h2
      rw [U]
      have key : ∀ c ∈ S, (S.erase c).card = k ∧ S.erase c ⊆ Finset.Icc 1 n ∧
          c + sumS (S.erase c) = sumS S := by
        intro c hc'
        refine ⟨?_, (Finset.erase_subset _ _).trans hS, Finset.add_sum_erase S id hc'⟩
        have := Finset.card_erase_of_mem hc'
        omega
      refine Nat.add_le_add (Finset.sup_mono_fun fun c hc' => ?_)
        (Finset.sup_mono_fun fun c hc' => ?_)
      · obtain ⟨a1, a2, a3⟩ := key c hc'
        exact ih (S.erase c) a2 a1 (d + c) (by omega) (by omega)
      · obtain ⟨a1, a2, a3⟩ := key c hc'
        rw [Nat.zero_add, U_norm k (S.erase c) d c a1]
        have hm : max d c - min d c + sumS (S.erase c) ≤ N ∧
            (max d c - min d c + sumS (S.erase c)) % 2 = N % 2 := by
          rcases le_total d c with q | q
          · rw [max_eq_right q, min_eq_left q]
            constructor <;> omega
          · rw [max_eq_left q, min_eq_right q]
            constructor <;> omega
        exact Nat.add_le_add_left (ih (S.erase c) a2 a1 _ hm.1 hm.2) _

/-- The sum of the coins of the mask `m` (bit `i` for coin `i + 1`) among the first `j`. -/
def sm (m : ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => sm m i + if m.testBit i then i + 1 else 0

/-- The number of coins of the mask `m` among the first `j`. -/
def pc (m : ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => pc m i + if m.testBit i then 1 else 0

/-- Field `a` (of width `w`) of `r`. -/
def fd (w r a : ℕ) : ℕ := (r >>> (w * a)) % 2 ^ w

/-- The fields `0, ..., j - 1` (of width `w`) all equal to 1. -/
def ones (w j : ℕ) : ℕ := (2 ^ (w * j) - 1) / (2 ^ w - 1)

/-- Fieldwise maximum (`j` fields of width `w`, entries below `2 ^ (w - 1)`). -/
def vmax (w j a b : ℕ) : ℕ :=
  let H := ones w j <<< (w - 1)
  let M := ((((a ||| H) - b) &&& H) >>> (w - 1)) * (2 ^ w - 1)
  (a &&& M) ||| (b &&& ((2 ^ (w * j) - 1) ^^^ M))

/-- The row of the mask `m`, in fields of width `w` (one bit more than the table), from the rows of
its subsets in `R`: the fieldwise maxima over the coins of the two terms of `stepV`, added. -/
def row (R : Tr) (n w N m : ℕ) : ℕ :=
  let s := sm m n
  let k := pc m n
  let p := (N - s) % 2
  let j := (N - s) / 2 + 1
  let F := 2 ^ (w * j) - 1
  if N < s then 0
  else if k = 0 then (List.range j).foldr (fun a x => x ||| (2 * a + p) <<< (w * a)) 0
  else
    let u := (List.range n).foldr (fun i (u : ℕ × ℕ) =>
      if m.testBit i then
        let r := get R (m - 2 ^ i)
        let o := (i + 2 - p) / 2
        let lo := (List.range o).foldr (fun a x => if a < j then
          x ||| (2 ^ (k - 1) * (2 * a + p) + fd w r ((i + 1 - (2 * a + p)) / 2)) <<< (w * a) else x) 0
        (vmax w j u.1 ((r >>> (w * ((p + i + 1) / 2))) &&& F),
          vmax w j u.2 (lo ||| ((((r <<< (w * o)) + 2 ^ (k - 1) * (i + 1) * ones w j) &&& F) &&&
            (F ^^^ (2 ^ (w * o) - 1)))))
      else u) (0, 0)
    u.1 + u.2

/-- The trie of depth `k` with all rows `0`. -/
def full : ℕ → Tr
  | 0 => lf 0
  | k + 1 => nd (full k) (full k)

/-- Puts the row `v` at the mask `m` of a trie of depth `k`. -/
def ins : ℕ → Tr → ℕ → ℕ → Tr
  | k + 1, nd l r, m, v => if m % 2 = 0 then nd (ins k l (m / 2) v) r else nd l (ins k r (m / 2) v)
  | _, _, _, v => lf v

/-- Fills in the rows of the masks `m, m + 1, ...` in turn. -/
def bld (n w N : ℕ) : ℕ → ℕ → Tr → Tr
  | 0, _, R => R
  | f + 1, m, R => bld n w N f (m + 1) (ins n R m (row R n w N m))

/-- The first `j` fields of a row, in fields of width `W`. -/
def cv (W j r : ℕ) : ℕ := (List.range j).foldr (fun a x => x ||| fd (W + 1) r a <<< (W * a)) 0

/-- The trie of depth `k` of the converted rows of `R` at the masks `b, b + s, b + 2 s, ...`. -/
def mk (R : Tr) (W j : ℕ) : ℕ → ℕ → ℕ → Tr
  | 0, b, _ => lf (cv W j (get R b))
  | k + 1, b, s => nd (mk R W j k b (2 * s)) (mk R W j k (b + s) (2 * s))

/-- The rows with one bit more per field, built by the kernel. -/
def R : Tr := bld 11 18 66 2048 0 (full 11)

/-- The table: for each set of coins, the packed row of bounds (17 bits per entry), built by the
kernel from the rows `R` (the earlier proof of this step listed it; the checks and the soundness
argument are that proof's). -/
def T : Tr := mk R 17 34 11 0 1

set_option maxHeartbeats 4000000 in
lemma closed : ∀ S ∈ (Finset.Icc 1 11).powerset, chk T 17 66 S = true := by decide +kernel

lemma top : ∀ c ∈ Finset.Icc 1 11, B T 17 ((Finset.Icc 1 11).erase c) c ≤ 52204 := by
  decide +kernel

end OMA.A391791UB

open OMA.A391791UB OMA.S_oeis_a391791 in
theorem OMA.solution : OMA.R_oeis_a391791_R1_H1_R1.H3 := by
  intro c hc
  have hk : ((Finset.Icc 1 11).erase c).card = 10 := by
    rw [Finset.card_erase_of_mem hc, Nat.card_Icc]
  have hsum : c + sumS ((Finset.Icc 1 11).erase c) = 66 :=
    (Finset.add_sum_erase (Finset.Icc 1 11) id hc).trans (by decide)
  exact le_trans (sound T 17 66 11 closed 10 _ (Finset.erase_subset _ _) hk c (by omega)
    (by omega)) (top c hc)
