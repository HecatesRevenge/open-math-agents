import OMAReductions.R_oeis_a241658_R1
import Mathlib

/-! For `0 < n ≤ 1000` not in the list, the kernel finds `a < n` with `a = p (a / p)` and `n - a = q ((n - a) / q)`,
`p, q < 32` and the quotients prime (the primality test is from the earlier proof of this step),
and `Ω (p q) = 2`. For the listed `n ≤ 33`, the semiprimes up to `33` are computed exactly and no
two of them add up to `n`. -/

namespace OMA.Helpers.A241658H1

open OMA.S_oeis_a241658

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


theorem semi_mul {p q : ℕ} (hp : p.Prime) (hq : q.Prime) : IsSemiprime (p * q) := by
  unfold IsSemiprime
  rw [ArithmeticFunction.cardFactors_mul hp.ne_zero hq.ne_zero,
    ArithmeticFunction.cardFactors_apply_prime hp, ArithmeticFunction.cardFactors_apply_prime hq]

/-- `a` is `p * (a / p)` with `p < 32` and `a / p` prime. -/
def semi (a : ℕ) : Bool := (List.range 32).any fun p => isP p && a % p == 0 && isP (a / p)

theorem semi_sound {a : ℕ} (h : semi a = true) : IsSemiprime a := by
  simp only [semi, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨p, -, ⟨hp, hd⟩, hq⟩ := h
  rw [← Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hd)]
  exact semi_mul (isP_sound _ hp) (isP_sound _ hq)

/-- `n` is listed, or the kernel finds `a < n` with `a` and `n - a` semiprimes. -/
def good (n : ℕ) : Bool :=
  (n == 1 || n == 2 || n == 3 || n == 4 || n == 5 || n == 6 || n == 7 || n == 9 || n == 11 ||
    n == 17 || n == 22 || n == 33) || (List.range n).any fun a => semi a && semi (n - a)

set_option maxRecDepth 100000 in
theorem all_good : ((List.range 1000).all fun n => good (n + 1)) = true := by decide +kernel

theorem semi_small (m : ℕ) (hm : m ≤ 33) :
    IsSemiprime m ↔ m ∈ ({4, 6, 9, 10, 14, 15, 21, 22, 25, 26, 33} : Finset ℕ) := by
  unfold IsSemiprime
  interval_cases m <;> simp [ArithmeticFunction.cardFactors_apply, Nat.primeFactorsList_ofNat]

theorem no_rep : ∀ a ≤ 33, ∀ b ≤ 33,
    a ∈ ({4, 6, 9, 10, 14, 15, 21, 22, 25, 26, 33} : Finset ℕ) →
    b ∈ ({4, 6, 9, 10, 14, 15, 21, 22, 25, 26, 33} : Finset ℕ) →
    a + b ∉ ({1, 2, 3, 4, 5, 6, 7, 9, 11, 17, 22, 33} : Finset ℕ) := by decide

end OMA.Helpers.A241658H1

open OMA.Helpers.A241658H1 in
theorem OMA.solution : OMA.R_oeis_a241658_R1.H1 := by
  intro n hn h1000
  have hw := List.all_eq_true.1 all_good (n - 1) (List.mem_range.2 (by omega))
  rw [Nat.sub_add_cancel hn] at hw
  unfold good at hw
  by_cases hL : n ∈ ({1, 2, 3, 4, 5, 6, 7, 9, 11, 17, 22, 33} : Finset ℕ)
  · refine ⟨fun _ => hL, fun _ => ?_⟩
    rintro ⟨a, b, ha, hb, e⟩
    have hn33 : n ≤ 33 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hL; omega
    have ha' := (semi_small a (by omega)).mp ha
    have hb' := (semi_small b (by omega)).mp hb
    exact no_rep a (by omega) b (by omega) ha' hb' (e ▸ hL)
  · have hnot : (n == 1 || n == 2 || n == 3 || n == 4 || n == 5 || n == 6 || n == 7 || n == 9 ||
        n == 11 || n == 17 || n == 22 || n == 33) = false := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hL
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]
      omega
    rw [hnot, Bool.false_or] at hw
    simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true] at hw
    obtain ⟨a, ha, h1, h2⟩ := hw
    exact ⟨fun h => absurd ⟨a, n - a, semi_sound h1, semi_sound h2, by omega⟩ h, fun h => absurd h hL⟩
