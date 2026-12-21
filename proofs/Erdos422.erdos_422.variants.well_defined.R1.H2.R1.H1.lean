import OMAReductions.R_Erdos422_erdos_422_variants_well_defined_R1_H2_R1

/-!
Hofstadter's Q-sequence stays well defined up to 30000: any function satisfying the guarded recurrence has
q n at most n for 512 <= n <= 30000.
The values Q(1), ..., Q(30000) are packed in blocks of 1024 values (15 bits each), which the kernel builds by
running the recurrence; it then checks that the table satisfies the recurrence with valid references and that each value is
at most its index, and strong induction identifies any solution of the recurrence with the table. The checking
part and the induction are from the earlier proof of this step, which gave the table as a numeral.
A verified range of an open problem, not progress on the general statement.
-/

namespace OMA.E422

/-- The value at index `k` while the value at index `n` is being computed: the blocks of 1024 values
(15 bits each) below the block of `n` are in `D` (newest first), the block of `n` is `c`. -/
def rd (D : List ℕ) (c n k : ℕ) : ℕ :=
  ((if k / 1024 = n / 1024 then c else D.getD (n / 1024 - 1 - k / 1024) 0) >>> (15 * (k % 1024))) % 32768

/-- Adds the values at `n, n + 1, ...` by the recurrence; returns the blocks, oldest first. -/
def bld : ℕ → ℕ → List ℕ → ℕ → List ℕ
  | 0, _, D, c => (c :: D).reverse
  | f + 1, n, D, c =>
    let c' := c ||| (rd D c n (n - rd D c n (n - 1)) + rd D c n (n - rd D c n (n - 2))) <<< (15 * (n % 1024))
    if (n + 1) % 1024 = 0 then bld f (n + 1) (c' :: D) 0 else bld f (n + 1) D c'

/-- The blocks of the table of values. -/
def L : List ℕ := bld 29998 3 [] (2 ^ 15 + 2 ^ 30)

/-- The table value at index `n`. -/
def T (n : ℕ) : ℕ := (L.getD (n / 1024) 0 >>> (15 * (n % 1024))) % 32768

/-- The table satisfies the guarded recurrence at `n`, with value at most `n`. -/
def ok (n : ℕ) : Bool :=
  decide (0 < T (n - 1)) && decide (T (n - 1) < n) && decide (0 < T (n - 2)) &&
    decide (T (n - 2) < n) && (T n == T (n - T (n - 1)) + T (n - T (n - 2))) && decide (T n ≤ n)

def loop : ℕ → ℕ → Bool
  | 0, _ => true
  | f + 1, n => ok n && loop f (n + 1)

lemma loop_spec : ∀ (f n : ℕ), loop f n = true → ∀ m, n ≤ m → m < n + f → ok m = true := by
  intro f
  induction f with
  | zero => intro n _ m h1 h2; omega
  | succ f ih =>
    intro n h m h1 h2
    rw [loop, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
    · exact h.1
    · exact ih (n + 1) h.2 m hlt (by omega)

/-- The checks in chunks of 1000 indices (one long loop is much slower in the kernel). -/
def loop2 : ℕ → ℕ → Bool
  | 0, _ => true
  | g + 1, k => loop 1000 (3 + 1000 * k) && loop2 g (k + 1)

set_option maxRecDepth 10000 in
lemma loop2_spec : ∀ (g k : ℕ), loop2 g k = true →
    ∀ m, 3 + 1000 * k ≤ m → m < 3 + 1000 * (k + g) → ok m = true := by
  intro g
  induction g with
  | zero => intro k _ m h1 h2; omega
  | succ g ih =>
    intro k h m h1 h2
    rw [loop2, Bool.and_eq_true] at h
    by_cases hm : m < 3 + 1000 * (k + 1)
    · exact loop_spec 1000 _ h.1 m h1 (by omega)
    · exact ih (k + 1) h.2 m (by omega) (by omega)

set_option maxRecDepth 100000 in
theorem c : (loop2 29 0 && loop 998 29003 && T 1 == 1 && T 2 == 1) = true := by decide +kernel

lemma ok_all (m : ℕ) (h3 : 3 ≤ m) (hN : m ≤ 30000) : ok m = true := by
  have h := c
  simp only [Bool.and_eq_true] at h
  by_cases hm : m < 29003
  · exact loop2_spec _ _ h.1.1.1 m (by omega) (by omega)
  · exact loop_spec _ _ h.1.1.2 m (by omega) (by omega)

lemma T1 : T 1 = 1 := by
  have h := c
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.2

lemma T2 : T 2 = 1 := by
  have h := c
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h.2

theorem eq_table (q : ℕ → ℕ) (h1 : q 1 = 1) (h2 : q 2 = 1)
    (hrec : ∀ n : ℕ, 2 < n → q n =
      if 0 < q (n - 1) ∧ q (n - 1) < n ∧ 0 < q (n - 2) ∧ q (n - 2) < n then
        q (n - q (n - 1)) + q (n - q (n - 2)) else 0) :
    ∀ n : ℕ, 1 ≤ n → n ≤ 30000 → q n = T n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn1 hnN
    by_cases c1 : n = 1
    · subst c1; rw [h1, T1]
    by_cases c2 : n = 2
    · subst c2; rw [h2, T2]
    have hok := ok_all n (by omega) hnN
    simp only [ok, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
    obtain ⟨⟨⟨⟨⟨a0, a1⟩, b0⟩, b1⟩, e⟩, -⟩ := hok
    have i1 := ih (n - 1) (by omega) (by omega) (by omega)
    have i2 := ih (n - 2) (by omega) (by omega) (by omega)
    have i3 := ih (n - T (n - 1)) (by omega) (by omega) (by omega)
    have i4 := ih (n - T (n - 2)) (by omega) (by omega) (by omega)
    rw [hrec n (by omega), i1, i2, if_pos ⟨a0, a1, b0, b1⟩, i3, i4]
    exact e.symm

theorem range_bound (q : ℕ → ℕ) (h1 : q 1 = 1) (h2 : q 2 = 1)
    (hrec : ∀ n : ℕ, 2 < n → q n =
      if 0 < q (n - 1) ∧ q (n - 1) < n ∧ 0 < q (n - 2) ∧ q (n - 2) < n then
        q (n - q (n - 1)) + q (n - q (n - 2)) else 0)
    (n : ℕ) (hn : 512 ≤ n) (hN : n ≤ 30000) : q n ≤ n := by
  rw [eq_table q h1 h2 hrec n (by omega) hN]
  have hok := ok_all n (by omega) hN
  simp only [ok, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
  exact hok.2

end OMA.E422

theorem OMA.solution : OMA.R_Erdos422_erdos_422_variants_well_defined_R1_H2_R1.H1 := by
  intro q h1 h2 hrec n hn hN
  exact OMA.E422.range_bound q h1 h2 hrec n hn hN
