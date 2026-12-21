import OMAReductions.R_oeis_a243164_R1

/-!
Kernel-checked range. For each `n` the kernel finds `q = prime(n - 1)` (0-indexed `nth`) as the next
prime after the previous one, factors `q - 1` by trial division and searches a prime `p < n` such that
`g p n mod q` has order `q - 1`. `walk` checks that consecutive values are consecutive primes (counting
primes in each gap with a trial-division test proved equal to `Nat.Prime`) and the order certificate
(power `q - 1` is 1, power `(q - 1) / r` is not 1 for each prime `r` of the factorization, whose product
is `q - 1`). The checks, the certificate and their soundness proofs are from the earlier proof of this
step, which listed the primes, witnesses and factorizations in a table.
Prime-test helpers copied from the filed proof `proofs/oeis-a252477.R1.H1.lean`.
-/

namespace KitPR

def go (n : ℕ) : ℕ → ℕ → Bool
  | _, 0 => true
  | d, f+1 => if n < d*d then true else if n % d = 0 then false else go n (d+1) f

lemma go_spec (n : ℕ) : ∀ f d, 1 ≤ d → n < (d+f)*(d+f) →
    (go n d f = true ↔ ∀ m, d ≤ m → m*m ≤ n → ¬ m ∣ n) := by
  intro f
  induction f with
  | zero =>
    intro d hd h
    simp only [Nat.add_zero] at h
    simp only [go, true_iff]
    intro m hm hmm
    have : d*d ≤ m*m := Nat.mul_le_mul hm hm
    omega
  | succ f ih =>
    intro d hd h
    simp only [go]
    by_cases h1 : n < d*d
    · simp only [h1, if_true, true_iff]
      intro m hm hmm
      have : d*d ≤ m*m := Nat.mul_le_mul hm hm
      omega
    · simp only [h1, if_false]
      by_cases h2 : n % d = 0
      · simp only [h2, if_true]
        simp only [Bool.false_eq_true, false_iff, not_forall, not_not]
        exact ⟨d, le_rfl, by omega, Nat.dvd_of_mod_eq_zero h2⟩
      · simp only [h2, if_false]
        rw [ih (d+1) (by omega) (by rw [show d+1+f = d+(f+1) by omega]; exact h)]
        constructor
        · intro H m hm hmm
          rcases Nat.eq_or_lt_of_le hm with e | e
          · subst e; intro hd'; exact h2 (Nat.mod_eq_zero_of_dvd hd')
          · exact H m e hmm
        · intro H m hm hmm
          exact H m (by omega) hmm

def ptest (n : ℕ) : Bool := 2 ≤ n && go n 2 n

lemma ptest_iff (n : ℕ) : ptest n = true ↔ n.Prime := by
  rw [Nat.prime_def_le_sqrt, ptest, Bool.and_eq_true, decide_eq_true_iff,
    go_spec n n 2 (by norm_num) (by nlinarith)]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun m hm hs => h2 m hm (Nat.le_sqrt.mp hs)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun m hm hs => h2 m hm (Nat.le_sqrt.mpr hs)⟩

def cr (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | d+1 => cr a d + if ptest (a+d) then 1 else 0

lemma count_eq (a d : ℕ) : Nat.count Nat.Prime (a+d) = Nat.count Nat.Prime a + cr a d := by
  induction d with
  | zero => simp [cr]
  | succ d ih =>
    rw [← add_assoc, Nat.count_succ, ih, cr, add_assoc]
    congr 2
    by_cases h : Nat.Prime (a+d)
    · simp [h, (ptest_iff _).mpr h]
    · have : ptest (a+d) = false := by
        cases e : ptest (a+d)
        · rfl
        · exact absurd ((ptest_iff _).mp e) h
      simp [h, this]

/-- The residue whose primitive-root property is asserted. -/
def g (p n : ℕ) : ℕ := p * n

/-- `x` has order `q - 1` modulo `q`, certified by the factorization `L` of `q - 1`. -/
def prc (q x : ℕ) (L : List ℕ) : Bool :=
  Nat.ble 2 q && (L.prod == q - 1) && L.all ptest && (Nat.pow x (q - 1) % q == 1) &&
    L.all (fun r => Nat.pow x ((q - 1) / r) % q != 1)

lemma prc_sound (q x : ℕ) (L : List ℕ) (h : prc q x L = true) :
    IsPrimitiveRoot ((x : ℕ) : ZMod q) (q - 1) := by
  simp only [prc, Bool.and_eq_true, Nat.ble_eq, beq_iff_eq, List.all_eq_true, bne_iff_ne,
    ne_eq] at h
  obtain ⟨⟨⟨⟨hq, hprod⟩, hL⟩, h1⟩, h2⟩ := h
  rw [IsPrimitiveRoot.iff_orderOf]
  apply orderOf_eq_of_pow_and_pow_div_prime (by omega)
  · rw [← Nat.cast_pow, ← ZMod.natCast_mod (x ^ (q - 1)) q, ← Nat.pow_eq, h1, Nat.cast_one]
  · intro r hr hrd heq
    rw [← hprod] at hrd
    obtain ⟨a, ha, hra⟩ := (Prime.dvd_prod_iff hr.prime).mp hrd
    have hra' : r = a := (Nat.prime_dvd_prime_iff_eq hr ((ptest_iff a).mp (hL a ha))).mp hra
    subst hra'
    apply h2 r ha
    have heq' : ((x ^ ((q - 1) / r) : ℕ) : ZMod q) = ((1 : ℕ) : ZMod q) := by
      rw [Nat.cast_pow, Nat.cast_one]
      exact heq
    rw [ZMod.natCast_eq_natCast_iff'] at heq'
    rw [Nat.pow_eq, heq']
    exact Nat.mod_eq_of_lt (by omega)

/-- The target property at `n`. -/
def Good (n : ℕ) : Prop := ∃ p : ℕ, p.Prime ∧ p < n ∧
  IsPrimitiveRoot ((g p n : ℕ) : ZMod (Nat.nth Nat.Prime (n - 1))) (Nat.nth Nat.Prime (n - 1) - 1)

/-- The next prime after `q` (searching `f` numbers). -/
def nx : ℕ → ℕ → ℕ
  | 0, q => q
  | f + 1, q => if ptest (q + 1) then q + 1 else nx f (q + 1)

/-- The prime factors of `n` with multiplicity, by trial division from `d`. -/
def fac : ℕ → ℕ → ℕ → List ℕ
  | 0, _, _ => []
  | f + 1, n, d => if n < 2 then [] else if n < d * d then [n] else
      if n % d = 0 then d :: fac f (n / d) d else fac f n (d + 1)

/-- Walk `f` steps from the state `q = Nat.nth Nat.Prime k`. -/
def walk : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | f + 1, k, q =>
      Nat.blt q (nx 100 q) && (cr q (nx 100 q - q) == 1) && ptest (nx 100 q) &&
      (Nat.blt (k + 2) 7 || (List.range' 2 k).any fun p =>
        ptest p && prc (nx 100 q) (g p (k + 2) % nx 100 q) (fac 300 (nx 100 q - 1) 2)) &&
      walk f (k + 1) (nx 100 q)

lemma walk_sound : ∀ (f k q : ℕ), walk f k q = true → Nat.count Nat.Prime q = k → q.Prime →
    ∀ n, k + 2 ≤ n → n < k + 2 + f → 7 ≤ n → Good n
  | 0, k, q, _, _, _, n, h1, h2, _ => by omega
  | f + 1, k, q, hw, hc, hq, n, h1, h2, h7 => by
    simp only [walk, Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq, beq_iff_eq, List.any_eq_true,
      List.mem_range'_1] at hw
    obtain ⟨⟨⟨⟨hlt, hcr⟩, hq'⟩, hp⟩, hrest⟩ := hw
    have hc' : Nat.count Nat.Prime (nx 100 q) = k + 1 := by
      have h := count_eq q (nx 100 q - q)
      rw [Nat.add_sub_cancel' hlt.le, hc, hcr] at h
      exact h
    have hq'p : (nx 100 q).Prime := (ptest_iff _).mp hq'
    rcases Nat.eq_or_lt_of_le h1 with e | e
    · subst e
      rcases hp with hp | ⟨p, ⟨-, hpn⟩, hpp, hpr⟩
      · omega
      · have hnth : Nat.nth Nat.Prime (k + 2 - 1) = nx 100 q := by
          rw [show k + 2 - 1 = k + 1 by omega, ← hc']
          exact Nat.nth_count hq'p
        refine ⟨p, (ptest_iff _).mp hpp, by omega, ?_⟩
        rw [hnth, ← ZMod.natCast_mod (g p (k + 2)) _]
        exact prc_sound _ _ _ hpr
    · exact walk_sound f (k + 1) _ hrest hc' hq'p n (by omega) (by omega) h7

set_option maxRecDepth 100000 in
theorem bigcheck : walk 1999 0 2 = true := by decide +kernel

lemma count2 : Nat.count Nat.Prime 2 = 0 := by
  simp [Nat.count_succ, Nat.not_prime_zero, Nat.not_prime_one]

end KitPR

theorem OMA.solution : OMA.R_oeis_a243164_R1.H1 := by
  intro n h6 hN
  exact KitPR.walk_sound 1999 0 2 KitPR.bigcheck KitPR.count2 Nat.prime_two n (by omega) (by omega)
    (by omega)
