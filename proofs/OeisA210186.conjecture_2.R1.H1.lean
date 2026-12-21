import OMAReductions.R_OeisA210186_conjecture_2_R1

/-!
For each range, an explicit modulus below its lower endpoint squared divides no sum
of two primorials through the upper endpoint. We compute the successive products
modulo the witness and mark their residues in a bitmask. A set bit may never occur
opposite another set bit. The prime table is computed with bounded trial division (the earlier
proof of this step listed it and checked it in pieces).
-/

namespace FinitePrimorial

/-- Check for factors from 2 through `count + 1`, by structural recursion. -/
def trialGood (n : ℕ) : ℕ → Bool
  | 0 => true
  | count + 1 => (n % (count + 2) != 0) && trialGood n count

theorem trialGood_eq (n count : ℕ) :
    trialGood n count = true ↔ ∀ d, 2 ≤ d → d ≤ count + 1 → ¬ d ∣ n := by
  induction count with
  | zero =>
    constructor
    · intro _ d hd hle
      omega
    · intro _
      rfl
  | succ count ih =>
    simp only [trialGood, Bool.and_eq_true, bne_iff_ne, ih, Nat.dvd_iff_mod_eq_zero]
    constructor
    · rintro ⟨h, hs⟩ d hd hle
      by_cases he : d = count + 2
      · exact he ▸ h
      · exact hs d hd (by omega)
    · intro h
      exact ⟨h _ (by omega) (by omega), fun d hd hle => h d hd (by omega)⟩

def primeBool (n : ℕ) : Bool :=
  decide (2 ≤ n) && trialGood n (Nat.sqrt n - 1)

theorem primeBool_eq (n : ℕ) : primeBool n = true ↔ Nat.Prime n := by
  simp only [primeBool, Bool.and_eq_true, decide_eq_true_eq, trialGood_eq,
    Nat.prime_def_le_sqrt]
  constructor <;> rintro ⟨h, hs⟩ <;> exact ⟨h, fun d hd hle => hs d hd (by omega)⟩

def trialFactorial : ℕ :=
  54239106661315887749844950142128418438215720379413698342567269131165730172604765680403290849565015553604650354393935095487058155225915554489271207416431263907819225703574088519286376487014046409943976621391856730220500349076942933314077895545443758280540160000000000000000000000000000000000000000

theorem trialFactorial_eq : trialFactorial = Nat.factorial 165 := by decide +kernel

theorem prime_not_dvd_factorial {p : ℕ} (hp : p.Prime) {m : ℕ} (hm : m < p) :
    ¬ p ∣ Nat.factorial m := by
  induction m with
  | zero => simpa using hp.not_dvd_one
  | succ m ih =>
    rw [Nat.factorial_succ, hp.dvd_mul]
    push Not
    exact ⟨fun hd => (Nat.not_le_of_lt hm) (Nat.le_of_dvd (by omega) hd),
      ih (by omega)⟩

def primeTest (n : ℕ) : Bool :=
  if 165 < n && n < 27556 then Nat.gcd n trialFactorial == 1 else primeBool n

theorem primeTest_eq (n : ℕ) : primeTest n = true ↔ Nat.Prime n := by
  unfold primeTest
  split
  · rename_i h
    have h' : 165 < n ∧ n < 27556 := by simpa using h
    rw [beq_iff_eq]
    constructor
    · intro hg
      by_contra hn
      have hfac := Nat.minFac_prime (n := n) (by omega)
      have hsq : Nat.minFac n ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hn
      have hle : Nat.minFac n ≤ 165 := by
        have h1 := Nat.le_sqrt'.2 hsq
        have h2 : Nat.sqrt n < 166 := Nat.sqrt_lt'.2 (by simpa using h'.2)
        omega
      have hd : Nat.minFac n ∣ trialFactorial := by
        rw [trialFactorial_eq]
        exact Nat.dvd_factorial hfac.pos hle
      exact hfac.not_dvd_one (hg ▸ Nat.dvd_gcd (Nat.minFac_dvd n) hd)
    · intro hp
      rw [← Nat.coprime_iff_gcd_eq_one]
      exact (hp.coprime_iff_not_dvd).2 (trialFactorial_eq.symm ▸ prime_not_dvd_factorial hp h'.1)
  · exact primeBool_eq n

/-- Primes strictly below the bound, in increasing order. -/
def primesBelow (n : ℕ) : List ℕ :=
  (List.range n).filter fun p => primeTest p

theorem primesBelow_succ (n : ℕ) :
    primesBelow (n + 1) = primesBelow n ++ if Nat.Prime n then [n] else [] := by
  by_cases h : Nat.Prime n
  · have hh := (primeTest_eq n).2 h
    simp [primesBelow, List.range_succ, h, hh]
  · have hh : primeTest n = false := Bool.eq_false_iff.2 (mt (primeTest_eq n).1 h)
    simp [primesBelow, List.range_succ, h, hh]

theorem primesBelow_length (n : ℕ) : (primesBelow n).length = Nat.count Nat.Prime n := by
  induction n with
  | zero => simp [primesBelow]
  | succ n ih =>
    rw [primesBelow_succ, List.length_append, ih, Nat.count_succ]
    split <;> rfl

theorem primesBelow_getD {n k : ℕ} (hk : k < (primesBelow n).length) :
    (primesBelow n)[k]?.getD 0 = Nat.nth Nat.Prime k := by
  induction n with
  | zero => simp [primesBelow] at hk
  | succ n ih =>
    by_cases h : Nat.Prime n
    · rw [primesBelow_succ, if_pos h] at hk ⊢
      by_cases hl : k < (primesBelow n).length
      · rw [List.getElem?_append_left hl]
        exact ih hl
      · have he : k = (primesBelow n).length := by simp at hk; omega
        rw [List.getElem?_append_right (Nat.le_of_not_gt hl), he, Nat.sub_self]
        change n = Nat.nth Nat.Prime (primesBelow n).length
        rw [primesBelow_length, Nat.nth_count h]
    · rw [primesBelow_succ, if_neg h, List.append_nil] at hk ⊢
      exact ih hk

/-- The first 3000 primes (and a few more), computed with the test above. -/
def primeTable : List ℕ := primesBelow 27450
theorem primeTable_eq : primeTable = primesBelow 27450 := rfl
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem primeTable_length : primeTable.length = 3000 := by decide +kernel

theorem primeTable_getD (k : ℕ) (hk : k < 3000) :
    primeTable[k]?.getD 0 = Nat.nth Nat.Prime k := by
  have h : k < primeTable.length := primeTable_length.symm ▸ hk
  rw [primeTable_eq] at h ⊢
  exact primesBelow_getD h

theorem table_prod_eq (n : ℕ) (hn : n ≤ 3000) :
    (primeTable.take n).prod = Nat.kthPrimorial n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hn' : n < 3000 := by omega
    have hl : n < primeTable.length := primeTable_length.symm ▸ hn'
    have hp := primeTable_getD n hn'
    rw [List.getElem?_eq_getElem hl] at hp
    rw [List.take_succ_eq_append_getElem hl, List.prod_append, ih (by omega),
      Nat.kthPrimorial_succ]
    simpa using congrArg (Nat.kthPrimorial n * ·) hp

def residues (m : ℕ) : ℕ → List ℕ → List ℕ
  | _, [] => []
  | r, p :: ps => let s := r * p % m; s :: residues m s ps

theorem mem_residues (m r : ℕ) (ps : List ℕ) (i : ℕ) (hi : i < ps.length) :
    (r * (ps.take (i + 1)).prod) % m ∈ residues m r ps := by
  induction ps generalizing r i with
  | nil => simp at hi
  | cons p ps ih =>
    cases i with
    | zero => simp [residues]
    | succ i =>
      have h := ih (r * p % m) i (by simpa using hi)
      apply List.mem_cons_of_mem
      simpa only [List.take_succ_cons, List.prod_cons, ← Nat.mul_assoc,
        Nat.mod_mul_mod] using h

theorem mem_prefix_residues (ps : List ℕ) {m j u : ℕ} (hu : u ≤ ps.length)
    (hj : 0 < j) (hju : j ≤ u) :
    (ps.take j).prod % m ∈ residues m 1 (ps.take u) := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  have hlen : i < (ps.take u).length := by simp [List.length_take,hu]; omega
  simpa only [one_mul, List.take_take, Nat.min_eq_left hju] using
    mem_residues m 1 (ps.take u) i hlen

theorem a_le_of_residues (ps : List ℕ) (m u : ℕ) (hu : u ≤ ps.length) (hm : 1 < m)
    (hpr : ∀ j ≤ u, (ps.take j).prod = Nat.kthPrimorial j)
    (hfree : ∀ r ∈ residues m 1 (ps.take u), ∀ s ∈ residues m 1 (ps.take u), ¬ m ∣ r + s)
    {n : ℕ} (hn : n ≤ u) : OeisA210186.a n ≤ m := by
  apply Nat.sInf_le
  refine ⟨hm, ?_⟩
  intro i j hi hij hj hd
  have know (b : ℕ) (hb : 0 < b) (hbu : b ≤ u) :
      Nat.kthPrimorial b % m ∈ residues m 1 (ps.take u) := by
    rw [← hpr b hbu]
    exact mem_prefix_residues ps hu hb hbu
  apply hfree _ (know i hi (by omega)) _ (know j (by omega) (by omega))
  rw [Nat.dvd_iff_mod_eq_zero] at hd ⊢
  rwa [← Nat.add_mod]

/-- Sets precisely the bits indexed by entries of the list. -/
def residueMask (rs : List ℕ) : ℕ :=
  rs.foldl (fun mask r => mask ||| (1 <<< r)) 0

private theorem testBit_fold (rs : List ℕ) (mask k : ℕ) :
    (rs.foldl (fun mask r => mask ||| (1 <<< r)) mask).testBit k = true ↔
      mask.testBit k = true ∨ k ∈ rs := by
  induction rs generalizing mask with
  | nil => simp
  | cons r rs ih =>
    rw [List.foldl_cons, ih]
    simp only [Nat.testBit_or, Bool.or_eq_true, Nat.one_shiftLeft, Nat.testBit_two_pow,
      decide_eq_true_eq, List.mem_cons]
    rw [eq_comm (a := r) (b := k), or_assoc]

@[simp] theorem testBit_residueMask (rs : List ℕ) (k : ℕ) :
    (residueMask rs).testBit k = true ↔ k ∈ rs := by
  simpa [residueMask] using testBit_fold rs 0 k

private def complement (m r : ℕ) : ℕ :=
  if r = 0 then 0 else m - r

/-- Returns true when no pair of list entries sums to zero modulo `m`.
The same entry is allowed at both positions. -/
def noZeroSum (m : ℕ) (values : List ℕ) : Bool :=
  let residues := values.map (· % m)
  let mask := residueMask residues
  residues.all fun r => !(mask.testBit (complement m r))

/-- A successful check rules out zero sums even if the two entries are equal. -/
theorem noZeroSum_sound {m : ℕ} {values : List ℕ} (hm : 0 < m)
    (checked : noZeroSum m values = true) {a b : ℕ}
    (ha : a ∈ values) (hb : b ∈ values) : ¬ m ∣ a + b := by
  let residues := values.map (· % m)
  have ha' : a % m ∈ residues := List.mem_map.mpr ⟨a, ha, rfl⟩
  have hb' : b % m ∈ residues := List.mem_map.mpr ⟨b, hb, rfl⟩
  have h := List.all_eq_true.mp checked _ ha'
  intro hd
  have hs := Nat.dvd_iff_mod_eq_zero.mp hd
  rw [Nat.add_mod_eq_sub] at hs
  have hal := Nat.mod_lt a hm
  have hbl := Nat.mod_lt b hm
  have hc : complement m (a % m) = b % m := by
    unfold complement
    split_ifs <;> split at hs <;> omega
  rw [hc, (testBit_residueMask residues _).mpr hb'] at h
  contradiction

theorem block_bound {m u n : ℕ} (hu : u ≤ 3000) (hm : 1 < m)
    (hfree : noZeroSum m (residues m 1 (primeTable.take u)) = true)
    (hn : n ≤ u) (small : m < n ^ 2) : OeisA210186.a n < n ^ 2 := by
  apply lt_of_le_of_lt _ small
  refine a_le_of_residues primeTable m u (by simpa only [primeTable_length] using hu) hm
    (fun j hj => table_prod_eq j (hj.trans hu)) ?_ hn
  intro r hr s hs
  exact noZeroSum_sound (by omega) hfree hr hs

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem block8 (n : ℕ) (lo : 5 ≤ n) (hi : n ≤ 8) : OeisA210186.a n < n ^ 2 := by
  apply block_bound (m := 23) (u := 8) (by decide) (by decide) (by decide +kernel) hi
  exact lt_of_lt_of_le (by decide : 23 < 5 ^ 2) (Nat.pow_le_pow_left lo 2)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem block14 (n : ℕ) (lo : 9 ≤ n) (hi : n ≤ 14) : OeisA210186.a n < n ^ 2 := by
  apply block_bound (m := 71) (u := 14) (by decide) (by decide) (by decide +kernel) hi
  exact lt_of_lt_of_le (by decide : 71 < 9 ^ 2) (Nat.pow_le_pow_left lo 2)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem block22 (n : ℕ) (lo : 15 ≤ n) (hi : n ≤ 22) : OeisA210186.a n < n ^ 2 := by
  apply block_bound (m := 223) (u := 22) (by decide) (by decide) (by decide +kernel) hi
  exact lt_of_lt_of_le (by decide : 223 < 15 ^ 2) (Nat.pow_le_pow_left lo 2)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem block48 (n : ℕ) (lo : 23 ≤ n) (hi : n ≤ 48) : OeisA210186.a n < n ^ 2 := by
  apply block_bound (m := 487) (u := 48) (by decide) (by decide) (by decide +kernel) hi
  exact lt_of_lt_of_le (by decide : 487 < 23 ^ 2) (Nat.pow_le_pow_left lo 2)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem block126 (n : ℕ) (lo : 49 ≤ n) (hi : n ≤ 126) : OeisA210186.a n < n ^ 2 := by
  apply block_bound (m := 2381) (u := 126) (by decide) (by decide) (by decide +kernel) hi
  exact lt_of_lt_of_le (by decide : 2381 < 49 ^ 2) (Nat.pow_le_pow_left lo 2)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem block381 (n : ℕ) (lo : 127 ≤ n) (hi : n ≤ 381) : OeisA210186.a n < n ^ 2 := by
  apply block_bound (m := 16069) (u := 381) (by decide) (by decide) (by decide +kernel) hi
  exact lt_of_lt_of_le (by decide : 16069 < 127 ^ 2) (Nat.pow_le_pow_left lo 2)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem block703 (n : ℕ) (lo : 382 ≤ n) (hi : n ≤ 703) : OeisA210186.a n < n ^ 2 := by
  apply block_bound (m := 145361) (u := 703) (by decide) (by decide) (by decide +kernel) hi
  exact lt_of_lt_of_le (by decide : 145361 < 382 ^ 2) (Nat.pow_le_pow_left lo 2)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem block3000 (n : ℕ) (lo : 704 ≤ n) (hi : n ≤ 3000) : OeisA210186.a n < n ^ 2 := by
  apply block_bound (m := 494699) (u := 3000) (by decide) (by decide) (by decide +kernel) hi
  exact lt_of_lt_of_le (by decide : 494699 < 704 ^ 2) (Nat.pow_le_pow_left lo 2)

end FinitePrimorial

open FinitePrimorial in
theorem OMA.solution : OMA.R_OeisA210186_conjecture_2_R1.H1 := by
  intro n hn hmax
  by_cases h : n ≤ 4
  · interval_cases n <;> norm_num [OeisA210186.a_2, OeisA210186.a_3, OeisA210186.a_4]
  by_cases h8 : n ≤ 8
  · exact block8 n (by omega) h8
  by_cases h14 : n ≤ 14
  · exact block14 n (by omega) h14
  by_cases h22 : n ≤ 22
  · exact block22 n (by omega) h22
  by_cases h48 : n ≤ 48
  · exact block48 n (by omega) h48
  by_cases h126 : n ≤ 126
  · exact block126 n (by omega) h126
  by_cases h381 : n ≤ 381
  · exact block381 n (by omega) h381
  by_cases h703 : n ≤ 703
  · exact block703 n (by omega) h703
  exact block3000 n (by omega) hmax
