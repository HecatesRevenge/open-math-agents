import OMAReductions.R_OeisA229969_conjecture_5b_R2

/-! For `x ∈ {1, 2, 6}` the mask `M x` has the bits `y` and `10008 - y` for each `y < 5004` with
`x y + 1` prime. For each `n` the kernel walks, from the top, the bits `y` of
`M x &&& M x >>> (10008 - n + x)` (the `y` with `x y + 1` and `x (n - x - y) + 1` prime) until
`y (n - x - y) + 1` is prime. `C q` certifies `q` prime by a gcd with a factorial. -/

namespace A229969s

def F : ℕ := Nat.factorial 2502

def G : ℕ := Nat.factorial 173

def C (q : ℕ) : Bool := 2 ≤ q && q < 6265009 &&
  Nat.gcd q (if q ≤ 174 then (q - 1).factorial else if q < 30276 then G else F) == 1

theorem pr {n m : ℕ} (h : 2 ≤ n) (h' : n < (m + 1) ^ 2) (hc : Nat.gcd n m.factorial = 1) :
    n.Prime := by
  by_contra hp
  have := Nat.minFac_sq_le_self (by omega) hp
  have h2 := Nat.minFac_prime (show n ≠ 1 by omega)
  have h3 : n.minFac ≤ m := by nlinarith [h2.two_le]
  have := Nat.dvd_gcd (Nat.minFac_dvd n) (Nat.dvd_factorial h2.pos h3)
  rw [hc] at this
  exact h2.one_lt.ne' (Nat.dvd_one.mp this)

theorem pC {q : ℕ} (h : C q = true) : q.Prime := by
  simp only [C, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  split_ifs at h3 with h4 h5
  · exact pr h1 (by rw [Nat.sub_add_cancel (by omega)]; nlinarith) h3
  · exact pr (m := 173) h1 (by norm_num; omega) h3
  · exact pr (m := 2502) h1 (by norm_num; omega) h3

def U (f : ℕ → ℕ) : List ℕ → ℕ
  | [] => 0
  | a :: l => f a ||| U f l

theorem U_bit (f : ℕ → ℕ) (i : ℕ) : ∀ l, (U f l).testBit i = true → ∃ a ∈ l, (f a).testBit i = true
  | [] => by simp [U]
  | a :: l => by
    rw [U, Nat.testBit_or, Bool.or_eq_true]
    rintro (h | h)
    · exact ⟨a, by simp, h⟩
    · obtain ⟨b, hb, h⟩ := U_bit f i l h
      exact ⟨b, by simp [hb], h⟩

def A (x : ℕ) : ℕ := U (fun y => bif C (x * y + 1) then 2 ^ y else 0) (List.range 5004)

theorem A_bit {x i : ℕ} (h : (A x).testBit i = true) : i ≠ 0 ∧ C (x * i + 1) = true := by
  obtain ⟨y, -, h⟩ := U_bit _ _ _ h
  cases e : C (x * y + 1)
  · simp [e] at h
  rw [e, cond_true, Nat.testBit_two_pow, decide_eq_true_eq] at h
  subst h
  refine ⟨?_, e⟩
  rintro rfl
  simp [C] at e

def A1 : ℕ := A 1

def A2 : ℕ := A 2

def A6 : ℕ := A 6

def ok (n x y m : ℕ) : Bool := m.testBit y && m.testBit (n - x - y) && C (y * (n - x - y) + 1)

def walk (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, y => ok n 1 y A1 || ok n 2 y A2 || ok n 6 y A6 || walk n f (y + 1)

theorem walk_ok {n : ℕ} : ∀ f y, walk n f y = true →
    ∃ x y', (x = 1 ∨ x = 2 ∨ x = 6) ∧ ok n x y' (A x) = true
  | 0, y, h => by simp [walk] at h
  | f + 1, y, h => by
    simp only [walk, Bool.or_eq_true] at h
    rcases h with ((h | h) | h) | h
    · exact ⟨1, y, by simp, h⟩
    · exact ⟨2, y, by simp, h⟩
    · exact ⟨6, y, by simp, h⟩
    · exact walk_ok f _ h

def T (lo len : ℕ) : Bool := (List.range' lo len).all fun n => n == 16 || walk n 1400 1

set_option maxRecDepth 100000 in
theorem h0 : T 3 5002 = true := by decide +kernel

end A229969s

open A229969s in
theorem OMA.solution : OMA.R_OeisA229969_conjecture_5b_R2.H1 := by
  intro n h2 h16 hN
  have h := List.all_eq_true.1 h0 n (List.mem_range'_1.2 ⟨by omega, by omega⟩)
  rw [Bool.or_eq_true, beq_iff_eq] at h
  obtain ⟨x, y, hx, h⟩ := walk_ok _ _ (h.resolve_left h16)
  simp only [ok, Bool.and_eq_true] at h
  obtain ⟨⟨h1, h3⟩, hc⟩ := h
  obtain ⟨y0, c1⟩ := A_bit h1
  obtain ⟨z0, c2⟩ := A_bit h3
  exact ⟨x, y, n - x - y, by omega, by omega, by omega, by omega, by simpa using hx, pC c1, pC c2,
    pC hc⟩
