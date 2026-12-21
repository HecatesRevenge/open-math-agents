import OMAReductions.R_oeis_a237594_R1
import Mathlib

/-! For each `3 < p ≤ 1000` the kernel finds and checks either a proper divisor of `p`, or a prime `q` with
`2 q < p`, the factorization `p - 1 = ∏ r ^ e`, and `B ^ ((p - 1) / r) mod p ≠ 1` for each prime `r`,
where `B = bell q mod p`; so `bell q` has order `p - 1` modulo `p`. Bell numbers up to `bell 43`
come from a structural list proved equal to `Nat.bell` via `Nat.bell_succ`. The checks and their
soundness are from the earlier proof of this step, which listed the witnesses; here the kernel searches
them and factors `p - 1` by trial division (repeated primes listed with exponent 1). -/

namespace OMA.Helpers.A237594H1

/-- Trial division by `d, d + 2, d + 4, ...` with fuel `f`; `true` means no divisor was found
below the square root. -/
def td (n f : ℕ) : ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false)
    (fun _ ih d => cond (Nat.blt n (d * d)) true (cond (Nat.beq (n % d) 0) false (ih (d + 2)))) f

/-- A kernel-friendly primality test. -/
def isP (n : ℕ) : Bool := Nat.beq n 2 || (Nat.ble 2 n && !Nat.beq (n % 2) 0 && td n n 3)

theorem td_zero (n d : ℕ) : td n 0 d = false := rfl

theorem td_succ (n f d : ℕ) : td n (f + 1) d =
    cond (Nat.blt n (d * d)) true (cond (Nat.beq (n % d) 0) false (td n f (d + 2))) := rfl

theorem beq_false_of_ne {a b : ℕ} (h : a ≠ b) : Nat.beq a b = false := by
  cases hc : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true hc) h

theorem ne_of_beq_false {a b : ℕ} (h : Nat.beq a b = false) : a ≠ b := by
  intro e
  rw [e, Nat.beq_refl] at h
  exact Bool.noConfusion h

theorem blt_false_of_not {a b : ℕ} (h : ¬ a < b) : Nat.blt a b = false := by
  cases hc : Nat.blt a b
  · rfl
  · exact absurd (Nat.le_of_ble_eq_true hc) h

theorem td_sound (n : ℕ) : ∀ f d, td n f d = true →
    ∀ m, d ≤ m → m * m ≤ n → m % 2 = d % 2 → ¬ m ∣ n := by
  intro f
  induction f with
  | zero => intro d h; simp [td_zero] at h
  | succ f ih =>
    intro d h m hdm hmm hpar hdvd
    rw [td_succ] at h
    by_cases h1 : n < d * d
    · have : d * d ≤ m * m := Nat.mul_le_mul hdm hdm
      omega
    · rw [blt_false_of_not h1] at h
      by_cases h2 : n % d = 0
      · have hb2 : Nat.beq (n % d) 0 = true := by rw [h2]; rfl
        rw [hb2] at h
        exact Bool.noConfusion h
      · rw [beq_false_of_ne h2] at h
        simp only [cond_false] at h
        rcases Nat.eq_or_lt_of_le hdm with rfl | hlt
        · exact h2 (Nat.mod_eq_zero_of_dvd hdvd)
        · exact ih (d + 2) h m (by omega) hmm (by omega) hdvd

theorem isP_sound (n : ℕ) (h : isP n = true) : n.Prime := by
  unfold isP at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h
  rcases h with h | ⟨⟨h2, hodd⟩, htd⟩
  · have : n = 2 := Nat.eq_of_beq_eq_true h
    subst this
    exact Nat.prime_two
  · have h2' : 2 ≤ n := Nat.le_of_ble_eq_true h2
    have hodd' : n % 2 ≠ 0 := ne_of_beq_false hodd
    rw [Nat.prime_def_le_sqrt]
    refine ⟨h2', fun m hm hms hdvd => ?_⟩
    rw [Nat.le_sqrt] at hms
    rcases Nat.mod_two_eq_zero_or_one m with he | ho
    · exact hodd' (Nat.mod_eq_zero_of_dvd ((Nat.dvd_of_mod_eq_zero he).trans hdvd))
    · have hm3 : 3 ≤ m := by omega
      exact td_sound n n 3 htd m hm3 hms (by omega) hdvd


/-- `[bell 0, ..., bell n]`, built with the binomial recurrence. -/
def bl : ℕ → List ℕ
  | 0 => [1]
  | n + 1 => bl n ++ [∑ i ∈ Finset.range (n + 1), Nat.choose n i * (bl n).getD (n - i) 0]

theorem bl_length : ∀ n, (bl n).length = n + 1 := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih => simp [bl, ih]

theorem bl_getD_of_lt : ∀ n k, k ≤ n → (bl (n + 1)).getD k 0 = (bl n).getD k 0 := by
  intro n k hk
  simp only [bl]
  rw [List.getD_append _ _ _ _ (by rw [bl_length]; omega)]

theorem bell_eq : ∀ n k, k ≤ n → Nat.bell k = (bl n).getD k 0 := by
  intro n
  induction n with
  | zero => intro k hk; interval_cases k; simp [bl]
  | succ n ih =>
    intro k hk
    rcases Nat.lt_or_ge k (n + 1) with h | h
    · rw [bl_getD_of_lt n k (by omega)]; exact ih k (by omega)
    · have hk' : k = n + 1 := by omega
      subst hk'
      simp only [bl]
      rw [List.getD_append_right _ _ _ _ (by rw [bl_length]),
        bl_length, Nat.sub_self, List.getD_cons_zero, Nat.bell_succ,
        ← Nat.range_succ_eq_Iic]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mem_range] at hi
      rw [ih (n - i) (by omega)]

/-- The Bell numbers `bell 0, ..., bell 43`. -/
def BT : List ℕ := [1, 1, 2, 5, 15, 52, 203, 877, 4140, 21147, 115975, 678570, 4213597, 27644437, 190899322, 1382958545, 10480142147, 82864869804, 682076806159, 5832742205057, 51724158235372, 474869816156751, 4506715738447323, 44152005855084346, 445958869294805289, 4638590332229999353, 49631246523618756274, 545717047936059989389, 6160539404599934652455, 71339801938860275191172, 846749014511809332450147, 10293358946226376485095653, 128064670049908713818925644, 1629595892846007606764728147, 21195039388640360462388656799, 281600203019560266563340426570, 3819714729894818339975525681317, 52868366208550447901945575624941, 746289892095625330523099540639146, 10738823330774692832768857986425209, 157450588391204931289324344702531067, 2351152507740617628200694077243788988, 35742549198872617291353508656626642567, 552950118797165484321714693280737767385]

theorem bl_BT : bl 43 = BT := by decide +kernel

theorem bell_BT (q : ℕ) (hq : q ≤ 43) : Nat.bell q = BT.getD q 0 := by
  rw [bell_eq 43 q hq, bl_BT]

/-- `∏ q ^ e` over the list. -/
def prodF (F : List (ℕ × ℕ)) : ℕ := F.foldr (fun qe acc => qe.1 ^ qe.2 * acc) 1

theorem mem_of_dvd_prodF (r : ℕ) (hr : r.Prime) : ∀ F : List (ℕ × ℕ),
    F.all (fun qe => isP qe.1) = true → r ∣ prodF F → ∃ qe ∈ F, r = qe.1 := by
  intro F
  induction F with
  | nil => intro _ h; simp [prodF] at h; exact absurd h hr.one_lt.ne'
  | cons qe F ih =>
    intro hall h
    simp only [List.all_cons, Bool.and_eq_true] at hall
    have h' : r ∣ qe.1 ^ qe.2 * prodF F := h
    rcases (Nat.Prime.dvd_mul hr).mp h' with h1 | h1
    · refine ⟨qe, List.mem_cons_self, ?_⟩
      exact (Nat.prime_dvd_prime_iff_eq hr (isP_sound _ hall.1)).mp (hr.dvd_of_dvd_pow h1)
    · obtain ⟨x, hx, e⟩ := ih hall.2 h1
      exact ⟨x, List.mem_cons_of_mem _ hx, e⟩

/-- The check of a witness `(d, q, F)` for `n`. -/
def good (n : ℕ) (w : ℕ × ℕ × List (ℕ × ℕ)) : Bool :=
  (Nat.blt 1 w.1 && Nat.blt w.1 n && Nat.beq (n % w.1) 0) ||
  (isP w.2.1 && Nat.blt (2 * w.2.1) n && Nat.ble w.2.1 43 &&
    Nat.blt 0 (BT.getD w.2.1 0 % n) && Nat.beq (n - 1) (prodF w.2.2) &&
    w.2.2.all (fun qe => isP qe.1) &&
    w.2.2.all (fun qe => !Nat.beq ((BT.getD w.2.1 0 % n) ^ ((n - 1) / qe.1) % n) 1))

/-- The prime factors of `n` by trial division from `d`, each with exponent 1. -/
def fl : ℕ → ℕ → ℕ → List (ℕ × ℕ)
  | 0, _, _ => []
  | f + 1, n, d => if n < 2 then [] else if n % d = 0 then (d, 1) :: fl f (n / d) d else fl f n (d + 1)

/-- A witness for `n` exists among the divisors `d < n` and the indices `q ≤ 43`. -/
def chk (n : ℕ) : Bool :=
  (List.range n).any (fun d => good n (d, 0, [])) ||
    (List.range 44).any (fun q => good n (0, q, fl 1000 (n - 1) 2))

set_option maxRecDepth 100000 in
theorem chk_all : (List.range 997).all (fun i => chk (i + 4)) = true := by decide +kernel

theorem order_of (p g : ℕ) (hp : p.Prime) (hg0 : 0 < g) (hgp : g < p) (F : List (ℕ × ℕ))
    (hF : p - 1 = prodF F) (hFp : F.all (fun qe => isP qe.1) = true)
    (hq : F.all (fun qe => !Nat.beq (g ^ ((p - 1) / qe.1) % p) 1) = true) :
    orderOf ((g : ℕ) : ZMod p) = p - 1 := by
  have := Fact.mk hp
  have hx : ((g : ℕ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro h
    exact absurd (Nat.le_of_dvd hg0 h) (by omega)
  apply orderOf_eq_of_pow_and_pow_div_prime (by have := hp.two_le; omega)
    (ZMod.pow_card_sub_one_eq_one hx)
  intro r hr hrd
  obtain ⟨qe, hqe, e⟩ := mem_of_dvd_prodF r hr F hFp (hF ▸ hrd)
  have h1 := List.all_eq_true.mp hq qe hqe
  simp only [Bool.not_eq_true'] at h1
  rw [← e] at h1
  have h1' : g ^ ((p - 1) / r) % p ≠ 1 := fun h => by rw [h] at h1; simp at h1
  intro hpow
  apply h1'
  have h2 : ((g ^ ((p - 1) / r) : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
    push_cast; exact hpow
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hp.one_lt] at h2
  exact h2

end OMA.Helpers.A237594H1

open OMA.Helpers.A237594H1 in
theorem OMA.solution : OMA.R_oeis_a237594_R1.H1 := by
  intro p h1000 hp h3
  have hc := List.all_eq_true.mp chk_all (p - 4) (List.mem_range.mpr (by omega))
  rw [show p - 4 + 4 = p by omega] at hc
  obtain ⟨w, hw⟩ : ∃ w, good p w = true := by
    simp only [chk, Bool.or_eq_true, List.any_eq_true] at hc
    rcases hc with ⟨_, -, h⟩ | ⟨_, -, h⟩
    exacts [⟨_, h⟩, ⟨_, h⟩]
  unfold good at hw
  rcases Bool.or_eq_true _ _ |>.mp hw with h | h
  · simp only [Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h3) with e | e <;> omega
  · simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, Nat.beq_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨hq, h2q⟩, hq43⟩, hg0⟩, hF⟩, hFp⟩, hpow⟩ := h
    refine ⟨w.2.1, isP_sound _ hq, h2q, ?_⟩
    unfold OMA.S_oeis_a237594.IsPrimitiveRootMod
    rw [bell_BT _ hq43, ← ZMod.natCast_mod]
    exact order_of p _ hp hg0 (Nat.mod_lt _ hp.pos) w.2.2 hF hFp hpow
