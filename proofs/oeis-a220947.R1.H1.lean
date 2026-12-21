-- Credit: @Qwer2077

import OMAReductions.R_oeis_a220947_R1

/-!
# Proof of oeis-a220947.R1.H1

Certifies for every `1 ≤ n ≤ 100` a prime `p ≤ n ^ 2 + 12` such that
`f p n = ∑ k ∈ range (n + 1), Nat.fib (k + 1) * X ^ (n - k)` is irreducible in `(ZMod p)[X]`.
Uses base-`2^36` Kronecker-packed polynomials over `ZMod p`, Frobenius matrix iteration,
and 12-bit packed inverse witnesses for Rabin coprimality.
-/

namespace OMAProofA220947

open Finset Polynomial

private def B : ℕ := 68719476736 -- 2 ^ 36

private theorem hB_pos : 0 < B := by decide

private def powB : ℕ → ℕ
  | 0 => 1
  | k + 1 => powB k * B

private theorem powB_eq : ∀ k : ℕ, powB k = B ^ k
  | 0 => rfl
  | k + 1 => by simp [powB, powB_eq k, pow_succ]

private theorem noDiv_sound {p : ℕ} :
    ∀ {qs : List ℕ},
      (qs.foldr (fun q acc => if q * q ≤ p then (p % q != 0) && acc else acc) true) = true →
      ∀ q ∈ qs, q * q ≤ p → p % q ≠ 0
  | [], _, _, h, _ => by cases h
  | r :: rs, h, q, hmem, hsq => by
    simp only [List.foldr_cons] at h
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · rw [if_pos hsq] at h
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h
      exact h.1
    · split_ifs at h with hr
      · simp only [Bool.and_eq_true] at h
        exact noDiv_sound h.2 q hmem' hsq
      · exact noDiv_sound h q hmem' hsq

private def primesLt64 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61]

private def isPrime4096 (p : ℕ) : Bool :=
  2 ≤ p && primesLt64.foldr
    (fun q acc => if q * q ≤ p then (p % q != 0) && acc else acc) true

private theorem prime_lt64_mem : ∀ q < 64, q.Prime → q ∈ primesLt64 := by
  decide +kernel

private theorem isPrime4096_sound {p : ℕ} (hp : p < 4096) (h : isPrime4096 p = true) :
    p.Prime := by
  simp only [isPrime4096, Bool.and_eq_true, decide_eq_true_eq] at h
  by_contra hnp
  set q := p.minFac
  have hqp : q.Prime := Nat.minFac_prime (by omega)
  have hqd : q ∣ p := Nat.minFac_dvd p
  have hqsq : q * q ≤ p := by simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
  have hq64 : q < 64 := by nlinarith
  exact noDiv_sound h.2 q (prime_lt64_mem q hq64 hqp) hqsq (Nat.mod_eq_zero_of_dvd hqd)

private def Packed (n : ℕ) (c : ℕ → ℕ) (V : ℕ) : Prop :=
  V = ∑ i ∈ range n, c i * B ^ i ∧ ∀ i < n, c i < B

private noncomputable def polyOf (p n : ℕ) (c : ℕ → ℕ) : (ZMod p)[X] :=
  ∑ i ∈ range n, C ((c i : ℕ) : ZMod p) * X ^ i

private theorem sum_lt_powB (c : ℕ → ℕ) :
    ∀ k : ℕ, (∀ i < k, c i < B) → ∑ i ∈ range k, c i * B ^ i < B ^ k
  | 0, _ => by simp
  | k + 1, hc => by
    rw [sum_range_succ]
    have ih := sum_lt_powB c k (fun i hi => hc i (by omega))
    have hk : c k + 1 ≤ B := hc k (by omega)
    have hpow : B ^ (k + 1) = B * B ^ k := pow_succ' B k
    have : (c k + 1) * B ^ k ≤ B * B ^ k := Nat.mul_le_mul_right _ hk
    nlinarith

private theorem packed_split_top {m : ℕ} {c : ℕ → ℕ} {V : ℕ} (hP : Packed (m + 1) c V) :
    V / B ^ m = c m ∧ Packed m c (V % B ^ m) := by
  rcases hP with ⟨rfl, hc⟩
  rw [sum_range_succ]
  set lo := ∑ i ∈ range m, c i * B ^ i
  have hlo : lo < B ^ m := sum_lt_powB c m (fun i hi => hc i (by omega))
  have hpos : 0 < B ^ m := pow_pos hB_pos m
  refine ⟨?_, ?_, fun i hi => hc i (by omega)⟩
  · rw [Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hlo, zero_add]
  · rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlo]

private theorem packed_split_bot {m : ℕ} {c : ℕ → ℕ} {V : ℕ} (hP : Packed (m + 1) c V) :
    V % B = c 0 ∧ Packed m (fun i => c (i + 1)) (V / B) := by
  rcases hP with ⟨rfl, hc⟩
  rw [sum_range_succ']
  have hfac : ∑ i ∈ range m, c (i + 1) * B ^ (i + 1) =
      (∑ i ∈ range m, c (i + 1) * B ^ i) * B := by
    rw [Finset.sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [pow_succ, mul_assoc]
  rw [hfac, pow_zero, mul_one, add_comm]
  refine ⟨?_, ?_, fun i hi => hc (i + 1) (by omega)⟩
  · rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (hc 0 (by omega))]
  · rw [Nat.add_mul_div_right _ _ hB_pos, Nat.div_eq_of_lt (hc 0 (by omega)), zero_add]

private theorem packed_add {n : ℕ} {a b : ℕ → ℕ} {A U : ℕ}
    (ha : Packed n a A) (hb : Packed n b U) (hbd : ∀ i < n, a i + b i < B) :
    Packed n (fun i => a i + b i) (A + U) := by
  refine ⟨?_, hbd⟩
  rw [ha.1, hb.1, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => by ring

private theorem packed_smul_shift {n k s : ℕ} {a : ℕ → ℕ} {A : ℕ}
    (ha : Packed n a A) (hbd : ∀ i < n, s * a i < B) :
    Packed (n + k) (fun i => if k ≤ i then s * a (i - k) else 0) (s * A * B ^ k) := by
  refine ⟨?_, ?_⟩
  · rw [ha.1, mul_sum, sum_mul, add_comm n k, sum_range_add]
    have h0 : ∑ i ∈ range k, (if k ≤ i then s * a (i - k) else 0) * B ^ i = 0 := by
      apply sum_eq_zero; intro i hi; rw [mem_range] at hi; simp [show ¬ k ≤ i by omega]
    rw [h0, zero_add]
    refine sum_congr rfl fun i _ => ?_
    simp only [show k ≤ k + i by omega, ↓reduceIte, Nat.add_sub_cancel_left]
    rw [pow_add]; ring
  · intro i hi
    dsimp only
    split_ifs with hki
    · exact hbd (i - k) (by omega)
    · exact hB_pos

private def convFn (n : ℕ) (a b : ℕ → ℕ) (t : ℕ) : ℕ :=
  ∑ i ∈ range n, if i ≤ t ∧ t - i < n then a i * b (t - i) else 0

private theorem convFn_le {n p : ℕ} {a b : ℕ → ℕ}
    (ha : ∀ i < n, a i < p) (hb : ∀ j < n, b j < p) (t : ℕ) :
    convFn n a b t ≤ n * (p * p) := by
  unfold convFn
  calc ∑ i ∈ range n, (if i ≤ t ∧ t - i < n then a i * b (t - i) else 0)
      ≤ ∑ _i ∈ range n, (p * p) := by
        apply sum_le_sum; intro i hi; rw [mem_range] at hi
        split_ifs with h
        · exact Nat.mul_le_mul (le_of_lt (ha i hi)) (le_of_lt (hb (t - i) h.2))
        · exact Nat.zero_le _
    _ = n * (p * p) := by rw [sum_const, card_range, smul_eq_mul]

private theorem packed_mul {n : ℕ} {a b : ℕ → ℕ} {A U : ℕ}
    (ha : Packed n a A) (hb : Packed n b U)
    (hbd : ∀ t < 2 * n, convFn n a b t < B) :
    Packed (2 * n) (convFn n a b) (A * U) := by
  refine ⟨?_, hbd⟩
  rw [ha.1, hb.1, sum_mul_sum]
  symm
  calc ∑ t ∈ range (2 * n), convFn n a b t * B ^ t
      = ∑ t ∈ range (2 * n), ∑ i ∈ range n,
          (if i ≤ t ∧ t - i < n then a i * b (t - i) * B ^ t else 0) := by
        refine sum_congr rfl fun t _ => ?_
        unfold convFn; rw [sum_mul]
        refine sum_congr rfl fun i _ => by split_ifs <;> simp
    _ = ∑ i ∈ range n, ∑ t ∈ range (2 * n),
          (if i ≤ t ∧ t - i < n then a i * b (t - i) * B ^ t else 0) := sum_comm
    _ = ∑ i ∈ range n, ∑ j ∈ range n, a i * B ^ i * (b j * B ^ j) := by
        refine sum_congr rfl fun i hi => ?_
        rw [mem_range] at hi
        rw [show ∑ t ∈ range (2 * n),
              (if i ≤ t ∧ t - i < n then a i * b (t - i) * B ^ t else 0) =
            ∑ t ∈ Ico i (i + n), a i * b (t - i) * B ^ t by
          rw [← sum_filter]; refine sum_congr ?_ (fun _ _ => rfl)
          ext t; simp only [mem_filter, mem_range, mem_Ico]; omega]
        refine sum_nbij' (fun t => t - i) (fun j => i + j) ?_ ?_ ?_ ?_ ?_
        · intro t ht; rw [mem_Ico] at ht; rw [mem_range]; omega
        · intro j hj; rw [mem_range] at hj; rw [mem_Ico]; omega
        · intro t ht; rw [mem_Ico] at ht; omega
        · intro j _; omega
        · intro t ht; rw [mem_Ico] at ht
          have hp : B ^ t = B ^ i * B ^ (t - i) := by rw [← pow_add, Nat.add_sub_cancel' ht.1]
          rw [hp]; ring

private theorem polyOf_mul {p n : ℕ} (a b : ℕ → ℕ) :
    polyOf p (2 * n) (convFn n a b) = polyOf p n a * polyOf p n b := by
  unfold polyOf
  rw [sum_mul_sum]
  calc ∑ t ∈ range (2 * n), C ((convFn n a b t : ℕ) : ZMod p) * X ^ t
      = ∑ t ∈ range (2 * n), ∑ i ∈ range n,
          (if i ≤ t ∧ t - i < n then C (((a i * b (t - i) : ℕ) : ZMod p)) * X ^ t else 0) := by
        refine sum_congr rfl fun t _ => ?_
        unfold convFn; rw [Nat.cast_sum, map_sum, sum_mul]
        refine sum_congr rfl fun i _ => by split_ifs <;> simp
    _ = ∑ i ∈ range n, ∑ t ∈ range (2 * n),
          (if i ≤ t ∧ t - i < n then C (((a i * b (t - i) : ℕ) : ZMod p)) * X ^ t else 0) :=
        sum_comm
    _ = ∑ i ∈ range n, ∑ j ∈ range n,
          C ((a i : ℕ) : ZMod p) * X ^ i * (C ((b j : ℕ) : ZMod p) * X ^ j) := by
        refine sum_congr rfl fun i hi => ?_
        rw [mem_range] at hi
        rw [show ∑ t ∈ range (2 * n),
              (if i ≤ t ∧ t - i < n then C (((a i * b (t - i) : ℕ) : ZMod p)) * X ^ t else 0) =
            ∑ t ∈ Ico i (i + n), C (((a i * b (t - i) : ℕ) : ZMod p)) * X ^ t by
          rw [← sum_filter]; refine sum_congr ?_ (fun _ _ => rfl)
          ext t; simp only [mem_filter, mem_range, mem_Ico]; omega]
        refine sum_nbij' (fun t => t - i) (fun j => i + j) ?_ ?_ ?_ ?_ ?_
        · intro t ht; rw [mem_Ico] at ht; rw [mem_range]; omega
        · intro j hj; rw [mem_range] at hj; rw [mem_Ico]; omega
        · intro t ht; rw [mem_Ico] at ht; omega
        · intro j _; omega
        · intro t ht; rw [mem_Ico] at ht
          have hp : (X : (ZMod p)[X]) ^ t = X ^ i * X ^ (t - i) := by
            rw [← pow_add, Nat.add_sub_cancel' ht.1]
          rw [hp, Nat.cast_mul, map_mul]; ring

private theorem polyOf_add {p n : ℕ} (a b : ℕ → ℕ) :
    polyOf p n (fun i => a i + b i) = polyOf p n a + polyOf p n b := by
  unfold polyOf; rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => by rw [Nat.cast_add, map_add, add_mul]

private theorem polyOf_smul_shift {p n k s : ℕ} (a : ℕ → ℕ) :
    polyOf p (n + k) (fun i => if k ≤ i then s * a (i - k) else 0) =
      C ((s : ℕ) : ZMod p) * polyOf p n a * X ^ k := by
  unfold polyOf
  rw [add_comm n k, sum_range_add]
  have h0 : ∑ i ∈ range k,
      C (((if k ≤ i then s * a (i - k) else 0 : ℕ) : ZMod p)) * X ^ i = 0 := by
    apply sum_eq_zero; intro i hi; rw [mem_range] at hi; simp [show ¬ k ≤ i by omega]
  rw [h0, zero_add, mul_sum, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  simp only [show k ≤ k + i by omega, ↓reduceIte, Nat.add_sub_cancel_left]
  rw [pow_add, Nat.cast_mul, map_mul]; ring

private theorem polyOf_mod {p n : ℕ} (a : ℕ → ℕ) :
    polyOf p n (fun i => a i % p) = polyOf p n a := by
  unfold polyOf
  refine sum_congr rfl fun i _ => by rw [ZMod.natCast_mod]

private def reduceLanes (p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, v => (v % B) % p + B * reduceLanes p k (v / B)

private theorem reduceLanes_spec {p : ℕ} (hp0 : 0 < p) (hpB : p < B) :
    ∀ (k : ℕ) (a : ℕ → ℕ) (v : ℕ), Packed k a v →
      Packed k (fun i => a i % p) (reduceLanes p k v) ∧ ∀ i < k, a i % p < p
  | 0, _, _, _ => ⟨⟨by simp [reduceLanes], fun _ h => by omega⟩, fun _ h => by omega⟩
  | k + 1, a, v, hP => by
    obtain ⟨hbot, hrest⟩ := packed_split_bot hP
    obtain ⟨⟨hsum, _⟩, _⟩ := reduceLanes_spec hp0 hpB k (fun i => a (i + 1)) (v / B) hrest
    refine ⟨⟨?_, fun i _ => lt_trans (Nat.mod_lt _ hp0) hpB⟩, fun i _ => Nat.mod_lt _ hp0⟩
    simp only [reduceLanes, hbot, hsum, mul_sum]
    rw [sum_range_succ', pow_zero, mul_one, add_comm]
    congr 1
    refine sum_congr rfl fun i _ => by rw [pow_succ]; ring

private def unpack12 (p : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, w => (w % 4096) % p + B * unpack12 p k (w / 4096)

private theorem unpack12_spec {p : ℕ} (hp0 : 0 < p) (hpB : p < B) :
    ∀ (k w : ℕ), ∃ c : ℕ → ℕ, Packed k c (unpack12 p k w) ∧ ∀ i < k, c i < p
  | 0, _ => ⟨fun _ => 0, ⟨by simp [unpack12], fun _ h => by omega⟩, fun _ h => by omega⟩
  | k + 1, w => by
    obtain ⟨c, ⟨hsum, _⟩, hcp⟩ := unpack12_spec hp0 hpB k (w / 4096)
    let c' : ℕ → ℕ := fun i => match i with | 0 => (w % 4096) % p | j + 1 => c j
    refine ⟨c', ⟨?_, ?_⟩, ?_⟩
    · simp only [unpack12, hsum, mul_sum]
      rw [sum_range_succ', pow_zero, mul_one, add_comm]
      congr 1
      refine sum_congr rfl fun i _ => by simp only [c']; rw [pow_succ]; ring
    · intro i hi
      cases i with
      | zero => exact lt_trans (Nat.mod_lt _ hp0) hpB
      | succ j => exact lt_trans (hcp j (by omega)) hpB
    · intro i hi
      cases i with
      | zero => exact Nat.mod_lt _ hp0
      | succ j => exact hcp j (by omega)

private def subPoly (p : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | k + 1, a, b => (a % B + p - b % B) % p + B * subPoly p k (a / B) (b / B)

private theorem subPoly_spec {p : ℕ} (hp0 : 0 < p) (hpB : p < B) :
    ∀ (k : ℕ) (a b : ℕ → ℕ) (A U : ℕ),
      Packed k a A → Packed k b U → (∀ i < k, b i < p) →
      ∃ c : ℕ → ℕ, Packed k c (subPoly p k A U) ∧ (∀ i < k, c i < p) ∧
        polyOf p k c = polyOf p k a - polyOf p k b
  | 0, _, _, _, _, _, _, _ =>
    ⟨fun _ => 0, ⟨by simp [subPoly], fun _ h => by omega⟩, fun _ h => by omega, by simp [polyOf]⟩
  | k + 1, a, b, A, U, hA, hU, hbp => by
    obtain ⟨ha0, hAr⟩ := packed_split_bot hA
    obtain ⟨hb0, hUr⟩ := packed_split_bot hU
    obtain ⟨c, ⟨hsum, _⟩, hcp, hpoly⟩ :=
      subPoly_spec hp0 hpB k (fun i => a (i + 1)) (fun i => b (i + 1)) (A / B) (U / B)
        hAr hUr (fun i hi => hbp (i + 1) (by omega))
    let c' : ℕ → ℕ := fun i => match i with | 0 => (a 0 + p - b 0) % p | j + 1 => c j
    refine ⟨c', ⟨?_, ?_⟩, ?_, ?_⟩
    · simp only [subPoly, ha0, hb0, hsum, mul_sum]
      rw [sum_range_succ', pow_zero, mul_one, add_comm]
      congr 1
      refine sum_congr rfl fun i _ => by simp only [c']; rw [pow_succ]; ring
    · intro i hi; cases i with
      | zero => exact lt_trans (Nat.mod_lt _ hp0) hpB
      | succ j => exact lt_trans (hcp j (by omega)) hpB
    · intro i hi; cases i with
      | zero => exact Nat.mod_lt _ hp0
      | succ j => exact hcp j (by omega)
    · have h0cast : (((a 0 + p - b 0) % p : ℕ) : ZMod p) = (a 0 : ZMod p) - (b 0 : ZMod p) := by
        rw [ZMod.natCast_mod]
        have hle : b 0 ≤ a 0 + p := by have := hbp 0 (by omega); omega
        rw [Nat.cast_sub hle, Nat.cast_add, ZMod.natCast_self, add_zero]
      have hshift : ∀ (d : ℕ → ℕ),
          polyOf p (k + 1) d = C ((d 0 : ℕ) : ZMod p) + X * polyOf p k (fun i => d (i + 1)) := by
        intro d; unfold polyOf; rw [sum_range_succ', pow_zero, mul_one, add_comm, mul_sum]
        congr 1; refine sum_congr rfl fun i _ => by rw [pow_succ']; ring
      rw [hshift c', hshift a, hshift b]
      change C (((a 0 + p - b 0) % p : ℕ) : ZMod p) + X * polyOf p k c = _
      rw [h0cast, hpoly, map_sub]; ring

private def remLoop (p g : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, c => c
  | k + 1, shHi, shLo, c =>
    let hi := c / shHi
    let lo := c % shHi
    let top := hi % p
    let c' := if top == 0 then lo else lo + top * g * shLo
    remLoop p g k (shHi / B) (shLo / B) c'

private theorem remLoop_spec {p n g : ℕ} {gc : ℕ → ℕ} {f : (ZMod p)[X]}
    (hn : 1 ≤ n) (hn100 : n ≤ 100) (hp0 : 0 < p) (hp4 : p < 4096)
    (hg : Packed n gc g) (hgp : ∀ i < n, gc i < p)
    (hf : f = X ^ n - polyOf p n gc) :
    ∀ (k : ℕ) (hk : k ≤ n) (a : ℕ → ℕ) (c : ℕ),
      Packed (n + k) a c →
      (∀ i < n + k, a i ≤ (2 * n - k) * (p * p)) →
      ∃ r : ℕ → ℕ, Packed n r (remLoop p g k (B ^ (n + k - 1)) (B ^ (k - 1)) c) ∧
        f ∣ polyOf p n r - polyOf p (n + k) a
  | 0, _, a, c, hP, _ => ⟨a, by simpa [remLoop] using hP, by simp⟩
  | k + 1, hk, a, c, hP, hbd => by
    have hshHi : B ^ (n + (k + 1) - 1) = B ^ (n + k) := rfl
    have hshLo : B ^ ((k + 1) - 1) = B ^ k := rfl
    have hdivHi : B ^ (n + k) / B = B ^ (n + k - 1) := by
      conv_lhs => rw [show n + k = (n + k - 1) + 1 by omega, pow_succ, Nat.mul_div_cancel _ hB_pos]
    have hdivLo : k = 0 ∨ B ^ k / B = B ^ (k - 1) := by
      cases k with
      | zero => left; rfl
      | succ k' => right; rw [pow_succ, Nat.mul_div_cancel _ hB_pos]; rfl
    have hP_assoc : Packed (n + k + 1) a c := by rwa [← add_assoc] at hP
    simp only [remLoop, hshHi, hshLo, hdivHi]
    rw [show n + (k + 1) = n + k + 1 by omega]
    obtain ⟨hhi, hlo⟩ := packed_split_top (m := n + k) hP_assoc
    rw [hhi]
    set top := a (n + k) % p
    have htop_lt : top < p := Nat.mod_lt _ hp0
    have hB_big : 2 * n * (p * p) < B := by
      have h1 : n * (p * p) ≤ 100 * (4096 * 4096) :=
        Nat.mul_le_mul hn100 (Nat.mul_le_mul (le_of_lt hp4) (le_of_lt hp4))
      have h2 : B = 68719476736 := rfl
      rw [h2, mul_assoc]; omega
    have hstep_poly : polyOf p (n + k + 1) a =
        polyOf p (n + k) a + C ((top : ℕ) : ZMod p) * X ^ (n + k) := by
      unfold polyOf; rw [sum_range_succ, ZMod.natCast_mod]
    by_cases ht0 : top == 0
    · rw [if_pos ht0]
      have ht0' : top = 0 := beq_iff_eq.mp ht0
      have hbd' : ∀ i < n + k, a i ≤ (2 * n - k) * (p * p) := fun i hi =>
        le_trans (hbd i (by omega)) (Nat.mul_le_mul_right _ (by omega))
      have hrec : ∃ r : ℕ → ℕ,
          Packed n r (remLoop p g k (B ^ (n + k - 1)) (B ^ k / B) (c % B ^ (n + k))) ∧
          f ∣ polyOf p n r - polyOf p (n + k) a := by
        rcases hdivLo with rfl | hdl
        · exact ⟨a, by simpa [remLoop] using hlo, by simp⟩
        · rw [hdl]; exact remLoop_spec hn hn100 hp0 hp4 hg hgp hf k (by omega) a _ hlo hbd'
      obtain ⟨r, hrP, hrd⟩ := hrec
      refine ⟨r, hrP, ?_⟩
      rw [hstep_poly, ht0', Nat.cast_zero, map_zero, zero_mul, add_zero]
      exact hrd
    · rw [if_neg ht0]
      let addc : ℕ → ℕ := fun i => if k ≤ i then top * gc (i - k) else 0
      have hsm : Packed (n + k) addc (top * g * B ^ k) :=
        packed_smul_shift hg (fun i hi => by
          have : top * gc i ≤ p * p := Nat.mul_le_mul (le_of_lt htop_lt) (le_of_lt (hgp i hi))
          nlinarith)
      have hbd' : ∀ i < n + k, a i + addc i ≤ (2 * n - k) * (p * p) := by
        intro i hi
        have h1 := hbd i (by omega)
        have h2 : addc i ≤ p * p := by
          dsimp only [addc]; split_ifs with hki
          · exact Nat.mul_le_mul (le_of_lt htop_lt) (le_of_lt (hgp (i - k) (by omega)))
          · exact Nat.zero_le _
        have hsub : (2 * n - (k + 1)) + 1 = 2 * n - k := by omega
        calc a i + addc i ≤ (2 * n - (k + 1)) * (p * p) + p * p := Nat.add_le_add h1 h2
          _ = (2 * n - (k + 1) + 1) * (p * p) := by ring
          _ = (2 * n - k) * (p * p) := by rw [hsub]
      have hP' : Packed (n + k) (fun i => a i + addc i) (c % B ^ (n + k) + top * g * B ^ k) :=
        packed_add hlo hsm (fun i hi => lt_of_le_of_lt (hbd' i hi)
          (lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) hB_big))
      have hrec : ∃ r : ℕ → ℕ,
          Packed n r (remLoop p g k (B ^ (n + k - 1)) (B ^ k / B)
            (c % B ^ (n + k) + top * g * B ^ k)) ∧
          f ∣ polyOf p n r - polyOf p (n + k) (fun i => a i + addc i) := by
        rcases hdivLo with rfl | hdl
        · exact ⟨fun i => a i + addc i, by simpa [remLoop] using hP', by simp⟩
        · rw [hdl]; exact remLoop_spec hn hn100 hp0 hp4 hg hgp hf k (by omega) _ _ hP' hbd'
      obtain ⟨r, hrP, hrd⟩ := hrec
      refine ⟨r, hrP, ?_⟩
      have hdiff : polyOf p (n + k) (fun i => a i + addc i) - polyOf p (n + k + 1) a =
          -(C ((top : ℕ) : ZMod p) * X ^ k * f) := by
        rw [polyOf_add, polyOf_smul_shift, hstep_poly, hf, pow_add]; ring
      have hd1 : f ∣ polyOf p (n + k) (fun i => a i + addc i) - polyOf p (n + k + 1) a := by
        rw [hdiff]; exact dvd_neg.mpr (dvd_mul_left f _)
      have hsum : polyOf p n r - polyOf p (n + k + 1) a =
          (polyOf p n r - polyOf p (n + k) (fun i => a i + addc i)) +
          (polyOf p (n + k) (fun i => a i + addc i) - polyOf p (n + k + 1) a) := by ring
      rw [hsum]; exact dvd_add hrd hd1

private def mulMod (p n g shHi shLo a b : ℕ) : ℕ :=
  reduceLanes p n (remLoop p g n shHi shLo (a * b))

private theorem mulMod_spec {p n g : ℕ} {gc a b : ℕ → ℕ} {A U : ℕ} {f : (ZMod p)[X]}
    (hn : 1 ≤ n) (hn100 : n ≤ 100) (hp0 : 0 < p) (hp4 : p < 4096)
    (hg : Packed n gc g) (hgp : ∀ i < n, gc i < p)
    (hf : f = X ^ n - polyOf p n gc)
    (hA : Packed n a A) (hap : ∀ i < n, a i < p)
    (hU : Packed n b U) (hbp : ∀ i < n, b i < p) :
    ∃ r : ℕ → ℕ, Packed n r (mulMod p n g (powB (2 * n - 1)) (powB (n - 1)) A U) ∧
      (∀ i < n, r i < p) ∧ f ∣ polyOf p n r - polyOf p n a * polyOf p n b := by
  have hpB : p < B := by have : B = 68719476736 := rfl; omega
  have hB_big : n * (p * p) < B := by
    have : n * (p * p) ≤ 100 * (4096 * 4096) :=
      Nat.mul_le_mul hn100 (Nat.mul_le_mul (le_of_lt hp4) (le_of_lt hp4))
    have : B = 68719476736 := rfl; omega
  have hmul : Packed (2 * n) (convFn n a b) (A * U) :=
    packed_mul hA hU (fun t _ => lt_of_le_of_lt (convFn_le hap hbp t) hB_big)
  have hbd : ∀ i < n + n, convFn n a b i ≤ (2 * n - n) * (p * p) := fun i _ => by
    rw [show 2 * n - n = n by omega]; exact convFn_le hap hbp i
  have hmul' : Packed (n + n) (convFn n a b) (A * U) := by
    simpa [two_mul] using hmul
  obtain ⟨r0, hr0P, hr0d⟩ :=
    remLoop_spec hn hn100 hp0 hp4 hg hgp hf n le_rfl (convFn n a b) (A * U) hmul' hbd
  obtain ⟨hrP, hrp⟩ := reduceLanes_spec hp0 hpB n r0 _ hr0P
  refine ⟨fun i => r0 i % p, ?_, hrp, ?_⟩
  · simpa [mulMod, powB_eq, two_mul] using hrP
  · rw [polyOf_mod, ← polyOf_mul]
    simpa [two_mul] using hr0d

private def powModAux (p n g shHi shLo : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | fuel + 1, base, e, acc =>
    if e == 0 then acc
    else
      let acc' := if e % 2 == 1 then mulMod p n g shHi shLo acc base else acc
      powModAux p n g shHi shLo fuel (mulMod p n g shHi shLo base base) (e / 2) acc'

private theorem packed_one {n : ℕ} (hn : 1 ≤ n) :
    Packed n (fun i => if i = 0 then 1 else 0) 1 := by
  refine ⟨?_, ?_⟩
  · cases n with
    | zero => omega
    | succ m =>
      rw [sum_range_succ']; simp
  · intro i _; dsimp only; split_ifs <;> decide

private theorem polyOf_one {p n : ℕ} (hn : 1 ≤ n) :
    polyOf p n (fun i => if i = 0 then 1 else 0) = 1 := by
  cases n with
  | zero => omega
  | succ m => unfold polyOf; rw [sum_range_succ']; simp

private theorem dvd_sub_mul {R : Type*} [CommRing R] {f a a' b b' : R}
    (ha : f ∣ a - a') (hb : f ∣ b - b') : f ∣ a * b - a' * b' := by
  have : a * b - a' * b' = (a - a') * b + a' * (b - b') := by ring
  rw [this]; exact dvd_add (dvd_mul_of_dvd_left ha b) (dvd_mul_of_dvd_right hb a')

private theorem powModAux_spec {p n g : ℕ} {gc : ℕ → ℕ} {f : (ZMod p)[X]}
    (hn : 1 ≤ n) (hn100 : n ≤ 100) (hp0 : 0 < p) (hp4 : p < 4096)
    (hg : Packed n gc g) (hgp : ∀ i < n, gc i < p)
    (hf : f = X ^ n - polyOf p n gc) :
    ∀ (fuel : ℕ) (bc ac : ℕ → ℕ) (base e acc : ℕ) (bP aP : (ZMod p)[X]),
      e < 2 ^ fuel →
      Packed n bc base → (∀ i < n, bc i < p) → f ∣ polyOf p n bc - bP →
      Packed n ac acc → (∀ i < n, ac i < p) → f ∣ polyOf p n ac - aP →
      ∃ rc : ℕ → ℕ, Packed n rc (powModAux p n g (powB (2 * n - 1)) (powB (n - 1)) fuel base e acc) ∧
        (∀ i < n, rc i < p) ∧ f ∣ polyOf p n rc - aP * bP ^ e
  | 0, _, ac, _, e, acc, _, aP, he, _, _, _, hA, hap, hAd => by
    have : e = 0 := by omega
    subst this; exact ⟨ac, by simpa [powModAux] using hA, hap, by simpa using hAd⟩
  | fuel + 1, bc, ac, base, e, acc, bP, aP, he, hB', hbp, hBd, hA, hap, hAd => by
    unfold powModAux
    by_cases he0 : e == 0
    · rw [if_pos he0]
      have : e = 0 := beq_iff_eq.mp he0
      subst this; exact ⟨ac, hA, hap, by simpa using hAd⟩
    · rw [if_neg he0]
      have he2 : e / 2 < 2 ^ fuel := by rw [pow_succ'] at he; omega
      obtain ⟨b2c, hB2, hb2p, hB2d⟩ :=
        mulMod_spec hn hn100 hp0 hp4 hg hgp hf hB' hbp hB' hbp
      have hB2d' : f ∣ polyOf p n b2c - bP ^ 2 := by
        have h1 : f ∣ polyOf p n bc * polyOf p n bc - bP * bP := dvd_sub_mul hBd hBd
        have h2 : polyOf p n b2c - bP ^ 2 =
            (polyOf p n b2c - polyOf p n bc * polyOf p n bc) +
            (polyOf p n bc * polyOf p n bc - bP * bP) := by ring
        rw [h2]; exact dvd_add hB2d h1
      by_cases hodd : e % 2 == 1
      · rw [if_pos hodd]
        have hodd' : e % 2 = 1 := beq_iff_eq.mp hodd
        obtain ⟨a'c, hA', ha'p, hA'd⟩ :=
          mulMod_spec hn hn100 hp0 hp4 hg hgp hf hA hap hB' hbp
        have hA'd' : f ∣ polyOf p n a'c - aP * bP := by
          have h1 : f ∣ polyOf p n ac * polyOf p n bc - aP * bP := dvd_sub_mul hAd hBd
          have h2 : polyOf p n a'c - aP * bP =
              (polyOf p n a'c - polyOf p n ac * polyOf p n bc) +
              (polyOf p n ac * polyOf p n bc - aP * bP) := by ring
          rw [h2]; exact dvd_add hA'd h1
        obtain ⟨rc, hR, hrp, hRd⟩ :=
          powModAux_spec hn hn100 hp0 hp4 hg hgp hf fuel b2c a'c _ (e / 2) _ (bP ^ 2) (aP * bP)
            he2 hB2 hb2p hB2d' hA' ha'p hA'd'
        refine ⟨rc, hR, hrp, ?_⟩
        have hexp : aP * bP * (bP ^ 2) ^ (e / 2) = aP * bP ^ e := by
          rw [← pow_mul, mul_assoc, ← pow_succ', show 2 * (e / 2) + 1 = e by omega]
        rwa [hexp] at hRd
      · rw [if_neg hodd]
        have heven : e % 2 = 0 := by have := beq_iff_eq.not.mp hodd; omega
        obtain ⟨rc, hR, hrp, hRd⟩ :=
          powModAux_spec hn hn100 hp0 hp4 hg hgp hf fuel b2c ac _ (e / 2) _ (bP ^ 2) aP
            he2 hB2 hb2p hB2d' hA hap hAd
        refine ⟨rc, hR, hrp, ?_⟩
        have hexp : aP * (bP ^ 2) ^ (e / 2) = aP * bP ^ e := by
          rw [← pow_mul, show 2 * (e / 2) = e by omega]
        rwa [hexp] at hRd

private def buildRows (p n g shHi shLo xp : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k + 1, cur => cur :: buildRows p n g shHi shLo xp k (mulMod p n g shHi shLo cur xp)

private theorem buildRows_spec {p n g xp : ℕ} {gc xpc : ℕ → ℕ} {f : (ZMod p)[X]}
    (hn : 1 ≤ n) (hn100 : n ≤ 100) (hp0 : 0 < p) (hp4 : p < 4096)
    (hg : Packed n gc g) (hgp : ∀ i < n, gc i < p)
    (hf : f = X ^ n - polyOf p n gc)
    (hxp : Packed n xpc xp) (hxpp : ∀ i < n, xpc i < p)
    (hxpd : f ∣ polyOf p n xpc - X ^ p) :
    ∀ (k j cur : ℕ) (cc : ℕ → ℕ),
      Packed n cc cur → (∀ i < n, cc i < p) → f ∣ polyOf p n cc - (X ^ p) ^ j →
      (buildRows p n g (powB (2 * n - 1)) (powB (n - 1)) xp k cur).length = k ∧
      ∀ t, t < k → ∃ rc : ℕ → ℕ,
        Packed n rc ((buildRows p n g (powB (2 * n - 1)) (powB (n - 1)) xp k cur).getD t 0) ∧
        (∀ i < n, rc i < p) ∧ f ∣ polyOf p n rc - (X ^ p) ^ (j + t)
  | 0, _, _, _, _, _, _ => ⟨rfl, fun _ ht => by omega⟩
  | k + 1, j, cur, cc, hC, hcp, hCd => by
    obtain ⟨nc, hN, hnp, hNd⟩ :=
      mulMod_spec hn hn100 hp0 hp4 hg hgp hf hC hcp hxp hxpp
    have hNd' : f ∣ polyOf p n nc - (X ^ p) ^ (j + 1) := by
      have h1 := dvd_sub_mul hCd hxpd
      have h2 : polyOf p n nc - (X ^ p) ^ (j + 1) =
          (polyOf p n nc - polyOf p n cc * polyOf p n xpc) +
          (polyOf p n cc * polyOf p n xpc - (X ^ p) ^ j * X ^ p) := by rw [pow_succ]; ring
      rw [h2]; exact dvd_add hNd h1
    obtain ⟨hlen, hget⟩ :=
      buildRows_spec hn hn100 hp0 hp4 hg hgp hf hxp hxpp hxpd k (j + 1) _ nc hN hnp hNd'
    refine ⟨by simp [buildRows, hlen], fun t ht => ?_⟩
    cases t with
    | zero => exact ⟨cc, by simpa [buildRows] using hC, hcp, by simpa using hCd⟩
    | succ t' =>
      obtain ⟨rc, hR, hrp, hRd⟩ := hget t' (by omega)
      refine ⟨rc, by simpa [buildRows] using hR, hrp, ?_⟩
      rwa [show j + 1 + t' = j + (t' + 1) by omega] at hRd

private def frobAccum : List ℕ → ℕ → ℕ → ℕ
  | [], _, acc => acc
  | row :: rows, h, acc =>
    let c := h % B
    let acc' := if c == 0 then acc else acc + c * row
    frobAccum rows (h / B) acc'

private theorem frobAccum_spec {p n : ℕ} {f : (ZMod p)[X]}
    (hn100 : n ≤ 100) (hp4 : p < 4096) :
    ∀ (rows : List ℕ) (m h acc j : ℕ) (hc ac : ℕ → ℕ),
      rows.length = m → m + j ≤ n →
      Packed m hc h → (∀ t < m, hc t < p) →
      Packed n ac acc → (∀ i < n, ac i ≤ j * (p * p)) →
      (∀ t < m, ∃ rc : ℕ → ℕ, Packed n rc (rows.getD t 0) ∧
        (∀ i < n, rc i < p) ∧ f ∣ polyOf p n rc - (X ^ p) ^ (j + t)) →
      ∃ out : ℕ → ℕ, Packed n out (frobAccum rows h acc) ∧
        f ∣ polyOf p n out - (polyOf p n ac +
          ∑ t ∈ range m, C ((hc t : ℕ) : ZMod p) * (X ^ p) ^ (j + t))
  | [], 0, _, acc, _, _, ac, _, _, _, _, hA, _, _ =>
    ⟨ac, by simpa [frobAccum] using hA, by simp⟩
  | [], _ + 1, _, _, _, _, _, hlen, _, _, _, _, _, _ => by simp at hlen
  | _ :: _, 0, _, _, _, _, _, hlen, _, _, _, _, _, _ => by simp at hlen
  | row :: rows, m + 1, h, acc, j, hc, ac, hlen, hmj, hH, hhp, hA, habd, hrows => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    obtain ⟨hh0, hHr⟩ := packed_split_bot hH
    obtain ⟨r0c, hR0, hr0p, hR0d⟩ := hrows 0 (by omega)
    simp only [List.getD_cons_zero, add_zero] at hR0 hR0d
    have hrows' : ∀ t < m, ∃ rc : ℕ → ℕ, Packed n rc (rows.getD t 0) ∧
        (∀ i < n, rc i < p) ∧ f ∣ polyOf p n rc - (X ^ p) ^ (j + 1 + t) := by
      intro t ht
      obtain ⟨rc, hR, hrp, hRd⟩ := hrows (t + 1) (by omega)
      exact ⟨rc, by simpa using hR, hrp, by rwa [show j + (t + 1) = j + 1 + t by omega] at hRd⟩
    have hsum_split : ∑ t ∈ range (m + 1), C ((hc t : ℕ) : ZMod p) * (X ^ p) ^ (j + t) =
        C ((hc 0 : ℕ) : ZMod p) * (X ^ p) ^ j +
        ∑ t ∈ range m, C ((hc (t + 1) : ℕ) : ZMod p) * (X ^ p) ^ (j + 1 + t) := by
      rw [sum_range_succ', add_zero, add_comm]
      congr 1; refine sum_congr rfl fun t _ => by rw [show j + (t + 1) = j + 1 + t by omega]
    simp only [frobAccum, hh0]
    have hB_big : n * (p * p) < B := by
      have : n * (p * p) ≤ 100 * (4096 * 4096) :=
        Nat.mul_le_mul hn100 (Nat.mul_le_mul (le_of_lt hp4) (le_of_lt hp4))
      have : B = 68719476736 := rfl; omega
    by_cases h0 : hc 0 == 0
    · rw [if_pos h0]
      have h0' : hc 0 = 0 := beq_iff_eq.mp h0
      obtain ⟨out, hO, hOd⟩ :=
        frobAccum_spec hn100 hp4 rows m (h / B) acc (j + 1) (fun t => hc (t + 1)) ac
          hlen (by omega) hHr (fun t ht => hhp (t + 1) (by omega)) hA
          (fun i hi => le_trans (habd i hi) (Nat.mul_le_mul_right _ (by omega))) hrows'
      refine ⟨out, hO, ?_⟩
      rw [hsum_split, h0', Nat.cast_zero, map_zero, zero_mul, zero_add]
      exact hOd
    · rw [if_neg h0]
      have hsm : Packed n (fun i => hc 0 * r0c i) (hc 0 * row) := by
        have := packed_smul_shift (k := 0) (s := hc 0) hR0 (fun i hi => by
          have : hc 0 * r0c i ≤ p * p :=
            Nat.mul_le_mul (le_of_lt (hhp 0 (by omega))) (le_of_lt (hr0p i hi))
          nlinarith)
        simpa using this
      have habd' : ∀ i < n, ac i + hc 0 * r0c i ≤ (j + 1) * (p * p) := by
        intro i hi
        have h1 := habd i hi
        have h2 : hc 0 * r0c i ≤ p * p :=
          Nat.mul_le_mul (le_of_lt (hhp 0 (by omega))) (le_of_lt (hr0p i hi))
        nlinarith
      have hA' : Packed n (fun i => ac i + hc 0 * r0c i) (acc + hc 0 * row) :=
        packed_add hA hsm (fun i hi => lt_of_le_of_lt (habd' i hi)
          (lt_of_le_of_lt (Nat.mul_le_mul_right _ (by omega)) hB_big))
      obtain ⟨out, hO, hOd⟩ :=
        frobAccum_spec hn100 hp4 rows m (h / B) (acc + hc 0 * row) (j + 1)
          (fun t => hc (t + 1)) (fun i => ac i + hc 0 * r0c i)
          hlen (by omega) hHr (fun t ht => hhp (t + 1) (by omega)) hA' habd' hrows'
      refine ⟨out, hO, ?_⟩
      have hpa' : polyOf p n (fun i => ac i + hc 0 * r0c i) =
          polyOf p n ac + C ((hc 0 : ℕ) : ZMod p) * polyOf p n r0c := by
        rw [polyOf_add]; congr 1
        have := polyOf_smul_shift (p := p) (n := n) (k := 0) (s := hc 0) r0c
        simpa using this
      rw [hpa'] at hOd
      rw [hsum_split]
      have hstep : f ∣ C ((hc 0 : ℕ) : ZMod p) * polyOf p n r0c -
          C ((hc 0 : ℕ) : ZMod p) * (X ^ p) ^ j := by
        rw [← mul_sub]; exact dvd_mul_of_dvd_right hR0d _
      have hcomb : polyOf p n out - (polyOf p n ac +
            (C ((hc 0 : ℕ) : ZMod p) * (X ^ p) ^ j +
             ∑ t ∈ range m, C ((hc (t + 1) : ℕ) : ZMod p) * (X ^ p) ^ (j + 1 + t))) =
          (polyOf p n out - (polyOf p n ac + C ((hc 0 : ℕ) : ZMod p) * polyOf p n r0c +
            ∑ t ∈ range m, C ((hc (t + 1) : ℕ) : ZMod p) * (X ^ p) ^ (j + 1 + t))) +
          (C ((hc 0 : ℕ) : ZMod p) * polyOf p n r0c -
            C ((hc 0 : ℕ) : ZMod p) * (X ^ p) ^ j) := by ring
      rw [hcomb]; exact dvd_add hOd hstep

private theorem polyOf_pow_prime {p n : ℕ} (hp : p.Prime) (c : ℕ → ℕ) :
    (polyOf p n c) ^ p = ∑ t ∈ range n, C ((c t : ℕ) : ZMod p) * (X ^ p) ^ t := by
  have : Fact p.Prime := ⟨hp⟩
  unfold polyOf
  induction n with
  | zero => simp [zero_pow hp.ne_zero]
  | succ m ih =>
    rw [sum_range_succ, sum_range_succ, add_pow_char, ih, mul_pow, ← map_pow,
      ZMod.pow_card, ← pow_mul, ← pow_mul, mul_comm m p]

private def applyFrob (p n : ℕ) (rows : List ℕ) (h : ℕ) : ℕ :=
  reduceLanes p n (frobAccum rows h 0)

private def buildFrobSeq (p n : ℕ) (rows : List ℕ) : ℕ → ℕ → List ℕ
  | 0, cur => [cur]
  | k + 1, cur => cur :: buildFrobSeq p n rows k (applyFrob p n rows cur)

private theorem buildFrobSeq_spec {p n : ℕ} {rows : List ℕ} {f : (ZMod p)[X]}
    (hn100 : n ≤ 100) (hp : p.Prime) (hp4 : p < 4096)
    (hrlen : rows.length = n)
    (hrows : ∀ t < n, ∃ rc : ℕ → ℕ, Packed n rc (rows.getD t 0) ∧
      (∀ i < n, rc i < p) ∧ f ∣ polyOf p n rc - (X ^ p) ^ t) :
    ∀ (k s cur : ℕ) (cc : ℕ → ℕ),
      Packed n cc cur → (∀ i < n, cc i < p) → f ∣ polyOf p n cc - X ^ (p ^ s) →
      ∀ t ≤ k, ∃ rc : ℕ → ℕ,
        Packed n rc ((buildFrobSeq p n rows k cur).getD t 0) ∧
        (∀ i < n, rc i < p) ∧ f ∣ polyOf p n rc - X ^ (p ^ (s + t))
  | 0, s, cur, cc, hC, hcp, hCd, t, ht => by
    have : t = 0 := by omega
    subst this; exact ⟨cc, by simpa [buildFrobSeq] using hC, hcp, by simpa using hCd⟩
  | k + 1, s, cur, cc, hC, hcp, hCd, t, ht => by
    have hpB : p < B := by have : B = 68719476736 := rfl; omega
    have hzero : Packed n (fun _ => 0) 0 := ⟨by simp, fun _ _ => hB_pos⟩
    obtain ⟨out, hO, hOd⟩ :=
      frobAccum_spec hn100 hp4 rows n cur 0 0 cc (fun _ => 0)
        hrlen (by omega) hC hcp hzero (fun _ _ => Nat.zero_le _)
        (by simpa using hrows)
    obtain ⟨hNP, hnp⟩ := reduceLanes_spec hp.pos hpB n out _ hO
    have hNd : f ∣ polyOf p n (fun i => out i % p) - X ^ (p ^ (s + 1)) := by
      rw [polyOf_mod]
      have h0p : polyOf p n (fun _ => 0) = 0 := by simp [polyOf]
      simp only [h0p, zero_add] at hOd
      rw [← polyOf_pow_prime hp cc] at hOd
      have hpowd : f ∣ (polyOf p n cc) ^ p - (X ^ (p ^ s)) ^ p :=
        dvd_trans hCd (sub_dvd_pow_sub_pow _ _ p)
      have heq : (X ^ (p ^ s) : (ZMod p)[X]) ^ p = X ^ (p ^ (s + 1)) := by
        rw [← pow_mul, pow_succ]
      rw [heq] at hpowd
      have hcomb : polyOf p n out - X ^ (p ^ (s + 1)) =
          (polyOf p n out - (polyOf p n cc) ^ p) + ((polyOf p n cc) ^ p - X ^ (p ^ (s + 1))) := by
        ring
      rw [hcomb]; exact dvd_add hOd hpowd
    cases t with
    | zero => exact ⟨cc, by simpa [buildFrobSeq] using hC, hcp, by simpa using hCd⟩
    | succ t' =>
      obtain ⟨rc, hR, hrp, hRd⟩ :=
        buildFrobSeq_spec hn100 hp hp4 hrlen hrows k (s + 1) _ (fun i => out i % p)
          hNP hnp hNd t' (by omega)
      refine ⟨rc, by simpa [buildFrobSeq, applyFrob] using hR, hrp, ?_⟩
      rwa [show s + 1 + t' = s + (t' + 1) by omega] at hRd

private def stripFactor (q : ℕ) : ℕ → ℕ → ℕ
  | 0, m => m
  | fuel + 1, m => if m % q == 0 then stripFactor q fuel (m / q) else m

private theorem stripFactor_prime_dvd {r q : ℕ} (hr : r.Prime) (hq : q.Prime) :
    ∀ fuel m : ℕ, r ∣ m → ¬ r ∣ stripFactor q fuel m → r = q
  | 0, _, hrm, hnr => absurd hrm hnr
  | fuel + 1, m, hrm, hnr => by
    unfold stripFactor at hnr
    split_ifs at hnr with hd
    · have hqm : q ∣ m := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hd)
      have hmul : q * (m / q) = m := Nat.mul_div_cancel' hqm
      rw [← hmul] at hrm
      rcases hr.dvd_mul.mp hrm with hrq | hrd
      · exact (Nat.prime_dvd_prime_iff_eq hr hq).mp hrq
      · exact stripFactor_prime_dvd hr hq fuel (m / q) hrd hnr
    · exact absurd hrm hnr

private def checkInvs (p n g shHi shLo x1 : ℕ) (hs : List ℕ) :
    List (ℕ × ℕ) → ℕ → Bool
  | [], rem => rem == 1
  | (q, inv12) :: rest, rem =>
    if isPrime4096 q && q ≤ n && n % q == 0 then
      let hm := hs.getD (n / q) 0
      let diff := subPoly p n hm x1
      let v := unpack12 p n inv12
      if mulMod p n g shHi shLo v diff == 1 then
        checkInvs p n g shHi shLo x1 hs rest (stripFactor q 8 rem)
      else false
    else false

private theorem rabin_irreducible {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n)
    {f : (ZMod p)[X]} (hmon : f.Monic) (hdeg : f.natDegree = n)
    (hdvd : f ∣ X ^ (p ^ n) - X)
    (hcop : ∀ q : ℕ, q.Prime → q ∣ n →
      ∃ v : (ZMod p)[X], f ∣ 1 - v * (X ^ (p ^ (n / q)) - X)) :
    Irreducible f := by
  have : Fact p.Prime := ⟨hp⟩
  have hcard : Nat.card (ZMod p) = p := by rw [Nat.card_eq_fintype_card, ZMod.card]
  have hf_nu : ¬ IsUnit f := by
    intro hu; have := natDegree_eq_zero_of_isUnit hu; omega
  obtain ⟨g, hgi, hgf⟩ := WfDvdMonoid.exists_irreducible_factor hf_nu hmon.ne_zero
  have hgd_pos : 0 < g.natDegree := hgi.natDegree_pos
  have hgd_dvd : g.natDegree ∣ n := by
    have h1 := hgi.natDegree_dvd_of_dvd_X_pow_card_pow_sub_X (n := n)
      (by rw [hcard]; exact dvd_trans hgf hdvd)
    exact h1
  have hgd_eq : g.natDegree = n := by
    by_contra hne
    have hgd_le : g.natDegree ≤ n := Nat.le_of_dvd (by omega) hgd_dvd
    have hquot_gt : 1 < n / g.natDegree := by
      have hm := Nat.mul_div_cancel' hgd_dvd
      by_contra hle
      have h1 : n / g.natDegree ≤ 1 := by omega
      have h2 := Nat.mul_le_mul_left g.natDegree h1
      omega
    obtain ⟨q, hqp, hqd⟩ := Nat.exists_prime_and_dvd (by omega : n / g.natDegree ≠ 1)
    have hqn : q ∣ n := dvd_trans hqd (Nat.div_dvd_of_dvd hgd_dvd)
    have hgd_nq : g.natDegree ∣ n / q := by
      obtain ⟨c, hc⟩ := hqd
      refine ⟨c, ?_⟩
      have h1 : g.natDegree * (q * c) = n := by rw [← hc]; exact Nat.mul_div_cancel' hgd_dvd
      have h2 : q * (g.natDegree * c) = q * (n / q) := by
        rw [Nat.mul_div_cancel' hqn]; linarith
      exact Nat.eq_of_mul_eq_mul_left hqp.pos h2.symm
    have hgx : g ∣ X ^ (p ^ (n / q)) - X := by
      have := hgi.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X (n := n / q) |>.mp hgd_nq
      rwa [hcard] at this
    obtain ⟨v, hv⟩ := hcop q hqp hqn
    have hg1 : g ∣ 1 := by
      have h1 : g ∣ 1 - v * (X ^ (p ^ (n / q)) - X) := dvd_trans hgf hv
      have h2 : g ∣ v * (X ^ (p ^ (n / q)) - X) := dvd_mul_of_dvd_right hgx v
      simpa using dvd_add h1 h2
    exact hgi.not_isUnit (isUnit_of_dvd_one hg1)
  obtain ⟨h, hfh⟩ := hgf
  have hh_ne : h ≠ 0 := by intro h0; rw [h0, mul_zero] at hfh; exact hmon.ne_zero hfh
  have hdeg_add : f.natDegree = g.natDegree + h.natDegree := by
    rw [hfh, natDegree_mul hgi.ne_zero hh_ne]
  have hh_deg : h.natDegree = 0 := by omega
  have hh_unit : IsUnit h := by
    rw [eq_C_of_natDegree_eq_zero hh_deg]
    exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by
      intro h0; apply hh_ne; rw [eq_C_of_natDegree_eq_zero hh_deg, h0, map_zero]))
  rw [hfh]; exact (associated_mul_unit_right g h hh_unit).irreducible hgi

private theorem checkInvs_sound {p n g x1 : ℕ} {gc x1c : ℕ → ℕ} {hs : List ℕ} {f : (ZMod p)[X]}
    (hn : 1 ≤ n) (hn100 : n ≤ 100) (hp : p.Prime) (hp4 : p < 4096)
    (hg : Packed n gc g) (hgp : ∀ i < n, gc i < p)
    (hf : f = X ^ n - polyOf p n gc)
    (hx1 : Packed n x1c x1) (hx1p : ∀ i < n, x1c i < p) (hx1d : f ∣ polyOf p n x1c - X)
    (hhs : ∀ t ≤ n, ∃ rc : ℕ → ℕ, Packed n rc (hs.getD t 0) ∧
      (∀ i < n, rc i < p) ∧ f ∣ polyOf p n rc - X ^ (p ^ t)) :
    ∀ (qs : List (ℕ × ℕ)) (rem : ℕ),
      checkInvs p n g (powB (2 * n - 1)) (powB (n - 1)) x1 hs qs rem = true →
      ∀ r : ℕ, r.Prime → r ∣ rem →
        ∃ v : (ZMod p)[X], f ∣ 1 - v * (X ^ (p ^ (n / r)) - X)
  | [], rem, h, r, hr, hrr => by
    simp only [checkInvs, beq_iff_eq] at h
    subst h; exact absurd (Nat.dvd_one.mp hrr) hr.ne_one
  | (q, inv12) :: rest, rem, h, r, hr, hrr => by
    have hpB : p < B := by have : B = 68719476736 := rfl; omega
    simp only [checkInvs] at h
    split_ifs at h with hcond hmul
    · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
      obtain ⟨⟨hqpB, hqn⟩, _⟩ := hcond
      have hqp : q.Prime := isPrime4096_sound (by omega) hqpB
      by_cases hrd : r ∣ stripFactor q 8 rem
      · exact checkInvs_sound hn hn100 hp hp4 hg hgp hf hx1 hx1p hx1d hhs rest _ h r hr hrd
      · have hrq : r = q := stripFactor_prime_dvd hr hqp 8 rem hrr hrd
        subst hrq
        have hnq_le : n / r ≤ n := Nat.div_le_self n r
        obtain ⟨hmc, hHM, hmp, hHMd⟩ := hhs (n / r) hnq_le
        obtain ⟨dc, hD, hdp, hDpoly⟩ := subPoly_spec hp.pos hpB n hmc x1c _ _ hHM hx1 hx1p
        obtain ⟨vc, hV, hvp⟩ := unpack12_spec hp.pos hpB n inv12
        obtain ⟨rc, hR, hrp, hRd⟩ :=
          mulMod_spec hn hn100 hp.pos hp4 hg hgp hf hV hvp hD hdp
        have hmul1 := beq_iff_eq.mp hmul
        rw [hmul1] at hR
        have hrc_eq : ∀ i < n, rc i = if i = 0 then 1 else 0 := by
          have h1 := packed_one hn
          have huniq : ∀ (k : ℕ) (a b : ℕ → ℕ) (V : ℕ),
              Packed k a V → Packed k b V → ∀ i < k, a i = b i := by
            intro k; induction k with
            | zero => intro _ _ _ _ _ _ hi; omega
            | succ k' ih =>
              intro a b V ha hb i hi
              obtain ⟨ha0, har⟩ := packed_split_bot ha
              obtain ⟨hb0, hbr⟩ := packed_split_bot hb
              cases i with
              | zero => omega
              | succ j => exact ih _ _ _ har hbr j (by omega)
          exact huniq n rc _ 1 hR h1
        have hpoly_one : polyOf p n rc = 1 := by
          rw [← polyOf_one (p := p) hn]
          unfold polyOf
          refine sum_congr rfl fun i hi => by rw [hrc_eq i (mem_range.mp hi)]
        rw [hpoly_one] at hRd
        refine ⟨polyOf p n vc, ?_⟩
        have hdd : f ∣ polyOf p n dc - (X ^ (p ^ (n / r)) - X) := by
          rw [hDpoly]
          have : polyOf p n hmc - polyOf p n x1c - (X ^ (p ^ (n / r)) - X) =
              (polyOf p n hmc - X ^ (p ^ (n / r))) - (polyOf p n x1c - X) := by ring
          rw [this]; exact dvd_sub hHMd hx1d
        have hcomb : 1 - polyOf p n vc * (X ^ (p ^ (n / r)) - X) =
            (1 - polyOf p n vc * polyOf p n dc) +
            polyOf p n vc * (polyOf p n dc - (X ^ (p ^ (n / r)) - X)) := by ring
        rw [hcomb]; exact dvd_add hRd (dvd_mul_of_dvd_right hdd _)

private def checkIrredG (p n g : ℕ) (qs : List (ℕ × ℕ)) : Bool :=
  let shHi := powB (2 * n - 1)
  let shLo := powB (n - 1)
  let x1 := if n == 1 then g else B
  let xp := powModAux p n g shHi shLo 12 x1 p 1
  let rows := buildRows p n g shHi shLo xp n 1
  let hs := buildFrobSeq p n rows n x1
  (hs.getD n 0 == x1) && checkInvs p n g shHi shLo x1 hs qs n

private theorem checkIrredG_sound {p n g : ℕ} {gc : ℕ → ℕ} {qs : List (ℕ × ℕ)}
    {f : (ZMod p)[X]}
    (hn : 1 ≤ n) (hn100 : n ≤ 100) (hp : p.Prime) (hp4 : p < 4096)
    (hg : Packed n gc g) (hgp : ∀ i < n, gc i < p)
    (hf : f = X ^ n - polyOf p n gc)
    (hchk : checkIrredG p n g qs = true) : Irreducible f := by
  have : Fact p.Prime := ⟨hp⟩
  have hpB : p < B := by have : B = 68719476736 := rfl; omega
  simp only [checkIrredG, Bool.and_eq_true, beq_iff_eq] at hchk
  set shHi := powB (2 * n - 1)
  set shLo := powB (n - 1)
  set x1 := if n = 1 then g else B
  have hx1_ex : ∃ x1c : ℕ → ℕ, Packed n x1c x1 ∧ (∀ i < n, x1c i < p) ∧
      f ∣ polyOf p n x1c - X := by
    by_cases hn1 : n = 1
    · subst hn1
      refine ⟨gc, by simpa [x1] using hg, hgp, ?_⟩
      rw [hf]; simp only [pow_one]
      have : polyOf p 1 gc - X = -(X - polyOf p 1 gc) := by ring
      rw [this]; exact dvd_neg.mpr dvd_rfl
    · have h1lt : 1 < n := by omega
      let x1c : ℕ → ℕ := fun i => if i = 1 then 1 else 0
      refine ⟨x1c, ⟨?_, ?_⟩, ?_, ?_⟩
      · simp only [x1, if_neg hn1]
        rw [Finset.sum_eq_single 1]
        · simp [x1c]
        · intro i _ hi; simp [x1c, hi]
        · intro h1; exact absurd (mem_range.mpr h1lt) h1
      · intro i _; dsimp only [x1c]; split_ifs <;> decide
      · intro i _; dsimp only [x1c]; split_ifs; exact hp.one_lt; exact hp.pos
      · have : polyOf p n x1c = X := by
          unfold polyOf
          rw [Finset.sum_eq_single 1]
          · simp [x1c]
          · intro i _ hi; simp [x1c, hi]
          · intro h1; exact absurd (mem_range.mpr h1lt) h1
        rw [this, sub_self]; exact dvd_zero f
  obtain ⟨x1c, hX1, hx1p, hX1d⟩ := hx1_ex
  have h1c := packed_one hn
  have h1p : ∀ i < n, (if i = 0 then 1 else 0) < p := fun i _ => by
    split_ifs; exact hp.one_lt; exact hp.pos
  have h1d : f ∣ polyOf p n (fun i => if i = 0 then 1 else 0) - 1 := by
    rw [polyOf_one hn, sub_self]; exact dvd_zero f
  obtain ⟨xpc, hXP, hxpp, hXPd⟩ :=
    powModAux_spec hn hn100 hp.pos hp4 hg hgp hf 12 x1c _ x1 p 1 X 1
      (by omega) hX1 hx1p hX1d h1c h1p h1d
  rw [one_mul] at hXPd
  obtain ⟨hrlen, hrows⟩ :=
    buildRows_spec hn hn100 hp.pos hp4 hg hgp hf hXP hxpp hXPd n 0 1 _ h1c h1p (by simpa using h1d)
  have hhs := buildFrobSeq_spec hn100 hp hp4 hrlen (by simpa using hrows) n 0 x1 x1c
    hX1 hx1p (by simpa using hX1d)
  have hdvd_full : f ∣ X ^ (p ^ n) - X := by
    obtain ⟨hnc, hHN, _, hHNd⟩ := hhs n le_rfl
    rw [zero_add] at hHNd
    have hchk1 := hchk.1; dsimp only [shHi, shLo] at hchk1; rw [hchk1] at hHN
    have huniq : ∀ (k : ℕ) (a b : ℕ → ℕ) (V : ℕ),
        Packed k a V → Packed k b V → ∀ i < k, a i = b i := by
      intro k; induction k with
      | zero => intro _ _ _ _ _ _ hi; omega
      | succ k' ih =>
        intro a b V ha hb i hi
        obtain ⟨ha0, har⟩ := packed_split_bot ha
        obtain ⟨hb0, hbr⟩ := packed_split_bot hb
        cases i with
        | zero => omega
        | succ j => exact ih _ _ _ har hbr j (by omega)
    have hpeq : polyOf p n hnc = polyOf p n x1c := by
      unfold polyOf; refine sum_congr rfl fun i hi => by
        rw [huniq n hnc x1c x1 hHN hX1 i (mem_range.mp hi)]
    rw [hpeq] at hHNd
    have : X ^ (p ^ n) - X = (polyOf p n x1c - X) - (polyOf p n x1c - X ^ (p ^ n)) := by ring
    rw [this]; exact dvd_sub hX1d hHNd
  have hcop := checkInvs_sound hn hn100 hp hp4 hg hgp hf hX1 hx1p hX1d
    (by simpa using hhs) qs n (by simpa [shHi, shLo, x1] using hchk.2)
  have hdeg_g : (polyOf p n gc).natDegree < n := by
    by_cases h0 : polyOf p n gc = 0
    · rw [h0, natDegree_zero]; omega
    · refine (natDegree_sum_le (range n) _).trans_lt ?_
      rw [Finset.fold_max_lt]
      refine ⟨by omega, fun i hi => ?_⟩
      rw [mem_range] at hi
      exact (natDegree_C_mul_X_pow_le _ _).trans_lt hi
  have hmon : f.Monic := by
    rw [hf]
    refine (monic_X_pow n).sub_of_left ?_
    rw [degree_X_pow]
    by_cases h0 : polyOf p n gc = 0
    · rw [h0, degree_zero]; exact WithBot.bot_lt_coe n
    · rw [degree_eq_natDegree h0]; exact_mod_cast hdeg_g
  have hdeg : f.natDegree = n := by
    rw [hf, natDegree_sub_eq_left_of_natDegree_lt]
    · exact natDegree_X_pow n
    · rw [natDegree_X_pow]; exact hdeg_g
  exact rabin_irreducible hp hn hmon hdeg hdvd_full hcop

private def packGAux (p : ℕ) (coeff : ℕ → ℕ) : ℕ → ℕ → ℕ
  | _, 0 => 0
  | idx, k + 1 => (p - coeff idx % p) % p + B * packGAux p coeff (idx + 1) k

private theorem packGAux_spec {p : ℕ} (hp0 : 0 < p) (hpB : p < B) (coeff : ℕ → ℕ) :
    ∀ k idx : ℕ,
      Packed k (fun i => (p - coeff (idx + i) % p) % p) (packGAux p coeff idx k) ∧
      ∀ i < k, (p - coeff (idx + i) % p) % p < p
  | 0, _ => ⟨⟨by simp [packGAux], fun _ h => by omega⟩, fun _ h => by omega⟩
  | k + 1, idx => by
    obtain ⟨⟨hsum, _⟩, _⟩ := packGAux_spec hp0 hpB coeff k (idx + 1)
    refine ⟨⟨?_, fun _ _ => lt_trans (Nat.mod_lt _ hp0) hpB⟩, fun _ _ => Nat.mod_lt _ hp0⟩
    simp only [packGAux, hsum, mul_sum]
    rw [sum_range_succ', pow_zero, mul_one, add_comm, add_zero]
    congr 1
    refine sum_congr rfl fun i _ => by
      rw [show idx + 1 + i = idx + (i + 1) by omega, pow_succ]; ring


private def fibModAux (p : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, a, _ => a
  | k + 1, a, b => fibModAux p k b ((a + b) % p)

private theorem fibModAux_eq (p : ℕ) :
    ∀ k m : ℕ, fibModAux p k (Nat.fib m % p) (Nat.fib (m + 1) % p) = Nat.fib (m + k) % p
  | 0, m => by simp [fibModAux]
  | k + 1, m => by
    simp only [fibModAux]
    have hadd : (Nat.fib m % p + Nat.fib (m + 1) % p) % p = Nat.fib (m + 2) % p := by
      rw [Nat.fib_add_two, ← Nat.add_mod]
    rw [hadd, fibModAux_eq p k (m + 1), show m + 1 + k = m + (k + 1) by omega]

private def fibMod (p k : ℕ) : ℕ := fibModAux p k 0 (1 % p)

private theorem fibMod_eq (p k : ℕ) : fibMod p k = Nat.fib k % p := by
  have := fibModAux_eq p k 0
  simpa [fibMod, Nat.fib_zero, Nat.fib_one] using this

private def checkEntry (n p : ℕ) (qs : List (ℕ × ℕ)) : Bool :=
  1 ≤ n && n ≤ 100 && p < 4096 && p ≤ n * n + 12 && isPrime4096 p &&
    checkIrredG p n (packGAux p (fun j => fibMod p (n - j + 1)) 0 n) qs

private theorem checkEntry_sound {n p : ℕ} {qs : List (ℕ × ℕ)}
    (h : checkEntry n p qs = true) :
    p.Prime ∧ p ≤ n ^ 2 + 12 ∧ Irreducible (OMA.S_oeis_a220947.f p n) := by
  simp only [checkEntry, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hn1, hn100⟩, hp4⟩, hpbd⟩, hppB⟩, hirr⟩ := h
  have hp : p.Prime := isPrime4096_sound hp4 hppB
  have hpB : p < B := by have : B = 68719476736 := rfl; omega
  obtain ⟨hg, hgp⟩ := packGAux_spec hp.pos hpB (fun j => fibMod p (n - j + 1)) n 0
  simp only [zero_add] at hg hgp
  refine ⟨hp, by nlinarith, ?_⟩
  apply checkIrredG_sound hn1 hn100 hp hp4 hg hgp ?_ hirr
  unfold OMA.S_oeis_a220947.f polyOf
  rw [sum_range_succ', Nat.sub_zero, zero_add, Nat.fib_one, Nat.cast_one, map_one, one_mul,
    add_comm, sub_eq_add_neg, add_left_cancel_iff, ← sum_neg_distrib]
  refine sum_nbij' (fun k => n - 1 - k) (fun j => n - 1 - j) ?_ ?_ ?_ ?_ ?_
  · intro k hk; rw [mem_range] at hk; rw [mem_range]; omega
  · intro j hj; rw [mem_range] at hj; rw [mem_range]; omega
  · intro k hk; rw [mem_range] at hk; omega
  · intro j hj; rw [mem_range] at hj; omega
  · intro k hk
    rw [mem_range] at hk
    have he1 : n - (k + 1) = n - 1 - k := by omega
    have he2 : n - (n - 1 - k) + 1 = k + 1 + 1 := by omega
    dsimp only; rw [he1, he2, ← neg_mul, ← map_neg]
    congr 1; congr 1
    rw [fibMod_eq, ZMod.natCast_mod, Nat.cast_sub (le_of_lt (Nat.mod_lt _ hp.pos)),
      ZMod.natCast_self, zero_sub, neg_neg, ZMod.natCast_mod, ZMod.natCast_mod]

private def checkList : ℕ → List (ℕ × ℕ × List (ℕ × ℕ)) → Bool
  | _, [] => true
  | i, (n, p, qs) :: rest => (n == i) && checkEntry n p qs && checkList (i + 1) rest

private theorem checkList_sound :
    ∀ (i : ℕ) (L : List (ℕ × ℕ × List (ℕ × ℕ))),
      checkList i L = true →
      ∀ n, i ≤ n → n < i + L.length →
        ∃ p : ℕ, p.Prime ∧ p ≤ n ^ 2 + 12 ∧ Irreducible (OMA.S_oeis_a220947.f p n)
  | _, [], _, _, hi, hlt => by simp at hlt; omega
  | i, (m, p, qs) :: rest, h, n, hi, hlt => by
    simp only [checkList, Bool.and_eq_true, beq_iff_eq] at h
    rcases eq_or_lt_of_le hi with rfl | hgt
    · rw [h.1.1] at h
      exact ⟨p, checkEntry_sound h.1.2⟩
    · simp only [List.length_cons] at hlt
      exact checkList_sound (i + 1) rest h.2 n (by omega) (by omega)

/- Shorter witnesses. Everything above is the earlier proof by @Qwer2077, unchanged; only the
stored inverse witnesses are gone. `hq` recomputes each one with an extended Euclidean algorithm
on packed 64-bit lanes (lane-wise Barrett reduction mod `p`), so only the 100 primes are stored.
The hints need no proof: `checkEntry` checks them. -/

private def pr (n : ℕ) : ℕ := [2, 3, 2, 11, 3, 2, 5, 3, 2, 11, 5, 41, 181, 31, 73, 89, 5, 7, 71, 11, 29, 5, 193, 41, 89, 61, 2, 43, 3, 31, 13, 191, 2, 61, 103, 97, 103, 47, 383, 367, 89, 17, 191, 1627, 193, 163, 5, 337, 349, 23, 149, 193, 199, 233, 173, 617, 593, 59, 113, 151, 197, 29, 131, 569, 863, 61, 71, 269, 659, 71, 53, 241, 463, 1213, 1129, 181, 3, 79, 241, 1303, 157, 17, 1559, 569, 241, 17, 11, 179, 277, 2339, 5, 809, 719, 607, 1123, 2, 109, 239, 419, 479].getD (n - 1) 0

private def fl (n c : ℕ) : ℕ := c * ((2 ^ (64 * n) - 1) / 18446744073709551615)

private def nr (p w r : ℕ) : ℕ :=
  Nat.sub r (Nat.mul (Nat.land (Nat.shiftRight (Nat.add r (fl w (Nat.sub 1099511627776 p))) 40)
    (fl w 1)) p)

private def nm (p w x : ℕ) : ℕ :=
  nr p w (Nat.sub x (Nat.mul (Nat.land (Nat.shiftRight (Nat.mul x (Nat.div 68719476736 p)) 36)
    (fl w 268435455)) p))

private def cf (p r d r' d' : ℕ) : ℕ :=
  Nat.mod (Nat.mul (Nat.shiftRight r (Nat.mul 64 d))
    (Nat.pow (Nat.shiftRight r' (Nat.mul 64 d')) (Nat.sub p 2))) p

private def st (p w a b c v k : ℕ) : ℕ :=
  nm p w (Nat.add a (Nat.shiftLeft (Nat.mul c (Nat.sub v b)) (Nat.mul 64 k)))

private def xr (p n r d r' d' : ℕ) : ℕ :=
  st p (2 * n + 1) r r' (cf p r d r' d') (fl (d' + 1) p) (Nat.sub d d')

private def xs (p n r d s r' d' s' : ℕ) : ℕ :=
  st p (2 * n + 1) s s' (cf p r d r' d') (fl n p) (Nat.sub d d')

private def dg (x : ℕ) : ℕ → ℕ
  | 0 => 0
  | e + 1 => bif Nat.ble (Nat.pow 2 (Nat.mul 64 (e + 1))) x then e + 1 else dg x e

private def eu (p n : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, _, _, _ => 0
  | f + 1, r, d, s, r', d', s' =>
    bif Nat.beq d' 0 then nm p (2 * n + 1) (Nat.mul s' (Nat.mod (Nat.pow r' (Nat.sub p 2)) p)) else
    bif Nat.blt (dg (xr p n r d r' d') (Nat.sub d 1)) d' then
      eu p n f r' d' s' (xr p n r d r' d') (dg (xr p n r d r' d') (Nat.sub d 1)) (xs p n r d s r' d' s')
    else eu p n f (xr p n r d r' d') (dg (xr p n r d r' d') (Nat.sub d 1)) (xs p n r d s r' d' s') r' d' s'

private def cv : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, v => Nat.add (Nat.mod v B) (Nat.shiftLeft (cv k (Nat.div v B)) 64)

private def pk : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, v => Nat.add (Nat.land v 18446744073709551615) (Nat.mul 4096 (pk k (Nat.shiftRight v 64)))

private def G (p n : ℕ) : ℕ := packGAux p (fun j => fibMod p (n - j + 1)) 0 n

private def X1 (p n : ℕ) : ℕ := if n == 1 then G p n else B

private def hs (p n : ℕ) : List ℕ :=
  buildFrobSeq p n (buildRows p n (G p n) (powB (2 * n - 1)) (powB (n - 1))
    (powModAux p n (G p n) (powB (2 * n - 1)) (powB (n - 1)) 12 (X1 p n) p 1) n 1) n (X1 p n)

private def dd (p n q : ℕ) : ℕ := cv n (subPoly p n ((hs p n).getD (n / q) 0) (X1 p n))

private def hq (p n q : ℕ) : ℕ :=
  pk n (eu p n (4 * n + 4) (Nat.add (cv n (subPoly p n 0 (G p n))) (Nat.shiftLeft 1 (Nat.mul 64 n)))
    n 0 (dd p n q) (dg (dd p n q) n) 1)

private def qs (n : ℕ) : List (ℕ × ℕ) :=
  ((List.range' 2 n).filter fun q => isPrime4096 q && n % q == 0).map fun q => (q, hq (pr n) n q)

end OMAProofA220947

open OMAProofA220947 in
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_oeis_a220947_R1.H1 := by
  intro n h₁ h₂
  have : checkEntry n (pr n) (qs n) = true := by interval_cases n <;> decide +kernel
  exact ⟨_, checkEntry_sound this⟩
