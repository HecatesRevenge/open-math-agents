import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H3_R3_H2_R4
import Mathlib

open scoped BigOperators

/-! With `c = 2k+1`, `u = (1 + 2^a) * U` where `U` is the core product. Since the primes of `S` are
distinct, `v_t(2b * ∏ S) ≤ v_t(2b) + 1` for every `t` (`F`). For `t ∈ S` dividing `2^a + 1` we have
`v_t(2b) = 0`, so `t^2` cannot divide `u * ∏ (1 + q)`; this gives the squarefree and core claims.
For `t = 3`, every `s ≡ 2 (mod 3)` puts a factor `3` into `∏ (1 + q)`, which gives the count bound. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H3_R3_H2_R4.H3 := by
  rintro c a p r S ⟨k, rfl⟩ ha
  dsimp only
  intro hS hbal hpS hrS hpr
  have e2 : 2 ∉ (2 * k + 1).primeFactors := fun h => by have := Nat.dvd_of_mem_primeFactors h; omega
  set U := ∏ q ∈ (2 * k + 1).primeFactors, (1 + q ^ (2 * k + 1).factorization q)
  have hu : ∏ q ∈ (2 ^ a * (2 * k + 1)).primeFactors, (1 + q ^ (2 ^ a * (2 * k + 1)).factorization q) =
      (1 + 2 ^ a) * U := by
    rw [Nat.primeFactors_mul (by positivity) (by omega), Nat.primeFactors_pow _ (by omega),
      Nat.prime_two.primeFactors, Finset.singleton_union, Finset.prod_insert e2,
      Nat.factorization_mul (by positivity) (by omega), Nat.prime_two.factorization_pow]
    refine congr_arg₂ _ (by simp [Nat.factorization_eq_zero_of_not_dvd (by omega : ¬ 2 ∣ 2 * k + 1)])
      (Finset.prod_congr rfl fun q hq => ?_)
    simp [Finsupp.single_eq_of_ne (ne_of_mem_of_not_mem hq e2)]
  rw [hu] at hbal
  have P0 : ∏ q ∈ S, q ≠ 0 := Finset.prod_ne_zero_iff.2 fun q h => (hS q h).1.ne_zero
  have N0 : (1 + 2 ^ a) * U * ∏ q ∈ S, (1 + q) ≠ 0 := by rw [hbal]; exact mul_ne_zero (by positivity) P0
  have F (t : ℕ) : ((1 + 2 ^ a) * U * ∏ q ∈ S, (1 + q)).factorization t ≤
      (2 * (2 ^ a * (2 * k + 1))).factorization t + 1 := by
    have : ∑ q ∈ S, q.factorization t = ∑ q ∈ S, if q = t then 1 else 0 :=
      Finset.sum_congr rfl fun q h => by rw [(hS q h).1.factorization, Finsupp.single_apply]
    rw [hbal, Nat.factorization_mul (by positivity) P0, Finsupp.add_apply,
      Nat.factorization_prod fun q h => (hS q h).1.ne_zero, Finsupp.finsetSum_apply, this, Finset.sum_ite_eq']
    split_ifs <;> omega
  have G {t} (ht : t ∈ S) (hd : t ∣ 2 ^ a + 1) : ¬ t ^ 2 ∣ 2 ^ a + 1 ∧ ¬ t ∣ U := by
    have tp := (hS t ht).1
    have h0 : (2 * (2 ^ a * (2 * k + 1))).factorization t = 0 := Nat.factorization_eq_zero_of_not_dvd fun h => by
      rcases tp.dvd_mul.1 h with h | h
      · obtain rfl := (Nat.prime_dvd_prime_iff_eq tp Nat.prime_two).1 h
        exact (hS 2 ht).2 (dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _)
      · exact (hS t ht).2 h
    have K : ¬ t ^ 2 ∣ (1 + 2 ^ a) * U * ∏ q ∈ S, (1 + q) := fun h => by
      have := (tp.pow_dvd_iff_le_factorization N0).1 h; have := F t; omega
    rw [add_comm] at hd ⊢
    exact ⟨fun h => K (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h U) _),
      fun h => K (dvd_mul_of_dvd_left (by rw [sq]; exact mul_dvd_mul hd h) _)⟩
  obtain ⟨h1, h2⟩ := G hpS ((dvd_mul_right p r).trans hpr)
  obtain ⟨h3, h4⟩ := G hrS ((dvd_mul_left r p).trans hpr)
  refine ⟨h1, h3, h2, h4, ?_⟩
  have D : 3 ^ (S.filter fun s => s % 3 = 2).card ∣ ∏ q ∈ S, (1 + q) := by
    rw [← Finset.prod_const]
    exact (Finset.prod_dvd_prod_of_dvd (fun _ => 3) (1 + ·) fun q hq =>
      Nat.dvd_of_mod_eq_zero (by have : q % 3 = 2 := (Finset.mem_filter.1 hq).2; show (1 + q) % 3 = 0; omega)).trans
      (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _))
  have := (Nat.prime_three.pow_dvd_iff_le_factorization N0).1 (dvd_mul_of_dvd_right D _)
  have := F 3
  rw [Nat.factorization_mul two_ne_zero (by positivity : 2 ^ a * (2 * k + 1) ≠ 0),
    Nat.factorization_mul (by positivity : 2 ^ a ≠ 0) (by omega : 2 * k + 1 ≠ 0)] at this
  simp [Nat.prime_two.factorization, Nat.prime_two.factorization_pow] at this
  omega
