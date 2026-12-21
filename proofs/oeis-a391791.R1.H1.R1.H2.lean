import OMAReductions.R_oeis_a391791_R1_H1_R1

-- Step oeis-a391791.R1.H1.R1.H2: hypothesis H2 of reduction oeis-a391791.R1.H1.R1
-- Credit: @lennyRug

/-! Upper bound for `U` from a table. By `U_norm` the value `U k S x y` is determined by `S` and
`|x - y|`, so it suffices to bound `U |S| S d 0` for every set `S` of unused coins and every
reachable difference `d` (those with `d + ΣS ≤ 55` of the right parity). The table `T` stores a bound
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

/-- The entry for `d` of a packed row. -/
def rd (r W d : ℕ) : ℕ := (r >>> (W * (d / 2))) % 2 ^ W

/-- The first maximum of `stepV`, over the coins `c ≤ j` of `m`. -/
def mx1 (T : Tr) (W m d : ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => max (mx1 T W m d i) (if m.testBit i then rd (get T (m - 2 ^ i)) W (d + (i + 1)) else 0)

/-- The second maximum of `stepV`, over the coins `c ≤ j` of `m`. -/
def mx2 (T : Tr) (W m d k : ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => max (mx2 T W m d k i) (if m.testBit i then
      2 ^ (k - 1) * min d (i + 1) + rd (get T (m - 2 ^ i)) W (max d (i + 1) - min d (i + 1)) else 0)

/-- The packed row of the mask `m`, computed from the rows of its subsets in `T`. -/
def row (T : Tr) (n W N m : ℕ) : ℕ := (List.range (N + 1)).foldr (fun d a =>
  if d + sm m n ≤ N ∧ (d + sm m n) % 2 = N % 2 then
    a ||| (if m = 0 then d else mx1 T W m d n + mx2 T W m d (pc m n) n) <<< (W * (d / 2))
  else a) 0

/-- The trie of depth `k` with all rows `0`. -/
def full : ℕ → Tr
  | 0 => lf 0
  | k + 1 => nd (full k) (full k)

/-- Puts the row `v` at the mask `m` of a trie of depth `k`. -/
def ins : ℕ → Tr → ℕ → ℕ → Tr
  | k + 1, nd l r, m, v => if m % 2 = 0 then nd (ins k l (m / 2) v) r else nd l (ins k r (m / 2) v)
  | _, _, _, v => lf v

/-- Fills in the rows of the masks `m, m + 1, ...` in turn. -/
def bld (n W N : ℕ) : ℕ → ℕ → Tr → Tr
  | 0, _, T => T
  | f + 1, m, T => bld n W N f (m + 1) (ins n T m (row T n W N m))

/-- The table, built by the kernel: for each set of coins, the packed row of bounds (16 bits per entry). -/
def T : Tr := bld 10 16 55 1024 0 (full 10)

set_option maxHeartbeats 4000000 in
lemma closed : ∀ S ∈ (Finset.Icc 1 10).powerset, chk T 16 55 S = true := by decide +kernel

lemma top : ∀ c ∈ Finset.Icc 1 10, B T 16 ((Finset.Icc 1 10).erase c) c ≤ 21819 := by
  decide +kernel

end OMA.A391791UB

open OMA.A391791UB OMA.S_oeis_a391791 in
theorem OMA.solution : OMA.R_oeis_a391791_R1_H1_R1.H2 := by
  intro c hc
  have hk : ((Finset.Icc 1 10).erase c).card = 9 := by
    rw [Finset.card_erase_of_mem hc, Nat.card_Icc]
  have hsum : c + sumS ((Finset.Icc 1 10).erase c) = 55 :=
    (Finset.add_sum_erase (Finset.Icc 1 10) id hc).trans (by decide)
  exact le_trans (sound T 16 55 10 closed 9 _ (Finset.erase_subset _ _) hk c (by omega)
    (by omega)) (top c hc)
