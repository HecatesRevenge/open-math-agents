import OMAReductions.R_oeis_a339709_R1

-- Step oeis-a339709.R1.H3: hypothesis H3 of reduction oeis-a339709.R1
-- Credit: @mkahugu
-- Reuses the kernel-reducible bitset pulses sieve and PLift evaluation pattern
-- of @Genbox from proofs/OeisA111291.colton_conjecture.R1.H1.lean.
--
-- Method: every count n <= 800 (n != 12) is attained by some even 2 * k <= 18160.
-- We build two 18161-bit masks: oddPrimeMask (via a bitset sieve over the 31 odd
-- primes <= 131) and revSemiMask (odd semiprimes <= 18160, bit-reversed around 18160).
-- For each k <= 9080, oddPrimeMask &&& (revSemiMask >>> (18160 - 2 * k)) has bit p
-- set iff p < 2 * k is an odd prime and 2 * k - p is a semiprime. We count its bits
-- in O(1) GMP ops via 16-bit SWAR popcount modulo 65535. The kernel computes the count for every
-- k <= 9080 and checks that each n <= 800 other than 12 occurs. (The earlier proof of this step gave
-- both masks and a table of witnesses k as literals; here the kernel computes them.)

namespace A339709H3

open Finset
open OMA.S_oeis_a339709

private def fromWords : List Nat → Nat
  | [] => 0
  | w :: ws => w ||| (fromWords ws <<< 512)

-- Bitset sieve for odd primes up to 18160 (after @Genbox in
-- proofs/OeisA111291.colton_conjecture.R1.H1.lean).

private def pulses (step len : Nat) : Nat :=
  ((2 ^ step) ^ len - 1) / (2 ^ step - 1)

private lemma pulses_succ {step : Nat} (hs : 0 < step) (len : Nat) :
    pulses step (len + 1) = (pulses step len <<< step) ||| 1 := by
  have hbase : 2 ≤ (2 : Nat) ^ step := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) (show 1 ≤ step by omega)
  unfold pulses
  rw [← Nat.geomSum_eq hbase, ← Nat.geomSum_eq hbase, geom_sum_succ]
  rw [← Nat.shiftLeft_add_eq_or_of_lt (show 1 < (2 : Nat) ^ step by omega)]
  rw [Nat.shiftLeft_eq, Nat.mul_comm]

private lemma pulses_bit {step : Nat} (hs : 0 < step) (len i : Nat) :
    (pulses step len).testBit i = true ↔ ∃ j < len, i = step * j := by
  induction len generalizing i with
  | zero => simp [pulses]
  | succ len ih =>
    rw [pulses_succ hs, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true,
      Bool.and_eq_true, decide_eq_true_eq, ih, Nat.testBit_one_eq_true_iff_self_eq_zero]
    constructor
    · rintro (⟨hi, j, hj, h⟩ | rfl)
      · refine ⟨j + 1, by omega, ?_⟩
        rw [Nat.mul_succ]
        omega
      · exact ⟨0, by omega, by simp⟩
    · rintro ⟨j, hj, h⟩
      cases j with
      | zero => exact Or.inr (by simpa using h)
      | succ j =>
        rw [Nat.mul_succ] at h
        exact Or.inl ⟨by omega, j, by omega, by omega⟩

private def smallOddPrimes : List Nat := [
  3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59,
  61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131
]

private lemma smallOddPrimes_props :
    ∀ p ∈ smallOddPrimes, p.Prime ∧ p ≠ 2 ∧ p ≤ 131 := by
  decide +kernel

private lemma smallOddPrimes_complete :
    ∀ p : Fin 135, p.val.Prime → p.val ≠ 2 → p.val ∈ smallOddPrimes := by
  decide +kernel

private def multMask (p : Nat) : Nat :=
  pulses p (18160 / p - 1) <<< (2 * p)

private lemma multMask_bit {p i : Nat} (hp : 2 ≤ p) (hple : p ≤ 131)
    (hi : i ≤ 18160) (hi0 : 0 < i) :
    (multMask p).testBit i = true ↔ p ∣ i ∧ p ≠ i := by
  unfold multMask
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, pulses_bit (by omega)]
  constructor
  · rintro ⟨hle, j, _, he⟩
    refine ⟨⟨j + 2, ?_⟩, ?_⟩
    · rw [Nat.mul_add]
      omega
    · omega
  · rintro ⟨⟨m, rfl⟩, hne⟩
    have hm2 : 2 ≤ m := by
      rcases m with _ | _ | m
      · simp at hi0
      · simp at hne
      · omega
    have hml : m ≤ 18160 / p :=
      (Nat.le_div_iff_mul_le (by omega)).mpr (by simpa [Nat.mul_comm] using hi)
    have hdiv : 2 ≤ 18160 / p :=
      (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    have hle2p : 2 * p ≤ p * m := by
      have := Nat.mul_le_mul_left p hm2
      omega
    refine ⟨hle2p, m - 2, by omega, ?_⟩
    have hsub := Nat.mul_sub p m 2
    omega

private def rejectMask : List Nat → Nat
  | [] => 0
  | p :: ps => multMask p ||| rejectMask ps

private lemma rejectMask_bit {i : Nat} (hi : i ≤ 18160) (hi0 : 0 < i)
    (ps : List Nat) (hps : ∀ p ∈ ps, 2 ≤ p ∧ p ≤ 131) :
    (rejectMask ps).testBit i = true ↔ ∃ p ∈ ps, p ∣ i ∧ p ≠ i := by
  induction ps with
  | nil => simp [rejectMask]
  | cons p ps ih =>
    have hp := hps p (by simp)
    rw [rejectMask, Nat.testBit_or, Bool.or_eq_true, multMask_bit hp.1 hp.2 hi hi0,
      ih (fun q hq => hps q (List.mem_cons_of_mem _ hq))]
    simp only [List.mem_cons]
    constructor
    · rintro (h | ⟨q, hq, hd⟩)
      · exact ⟨p, Or.inl rfl, h⟩
      · exact ⟨q, Or.inr hq, hd⟩
    · rintro ⟨q, rfl | hq, hd⟩
      · exact Or.inl hd
      · exact Or.inr ⟨q, hq, hd⟩

private def oddBox : Nat :=
  pulses 2 9079 <<< 3

private lemma oddBox_bit (i : Nat) :
    oddBox.testBit i = true ↔ 3 ≤ i ∧ i ≤ 18160 ∧ i % 2 = 1 := by
  unfold oddBox
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, pulses_bit (by decide)]
  constructor
  · rintro ⟨h3, j, hj, he⟩
    omega
  · rintro ⟨h3, hle, hodd⟩
    exact ⟨h3, (i - 3) / 2, by omega, by omega⟩

private def oddPrimeMaskSpec : Nat :=
  oddBox ^^^ (oddBox &&& rejectMask smallOddPrimes)

private lemma oddPrimeMaskSpec_bit (i : Nat) :
    oddPrimeMaskSpec.testBit i = true ↔ i ≤ 18160 ∧ i.Prime ∧ i ≠ 2 := by
  unfold oddPrimeMaskSpec
  rw [Nat.testBit_xor, Nat.testBit_and]
  cases hb : oddBox.testBit i
  · simp only [Bool.false_and, Bool.false_xor, Bool.false_eq_true, false_iff]
    rintro ⟨hle, hp, hne2⟩
    have hodd : i % 2 = 1 := by
      rcases hp.eq_two_or_odd with rfl | h
      · exact absurd rfl hne2
      · exact h
    have h3 : 3 ≤ i := by
      have := hp.two_le
      omega
    have ht := (oddBox_bit i).mpr ⟨h3, hle, hodd⟩
    rw [hb] at ht
    cases ht
  · simp only [Bool.true_and, Bool.true_xor, Bool.not_eq_true']
    obtain ⟨h3, hle, hodd⟩ := (oddBox_bit i).mp hb
    have hps : ∀ p ∈ smallOddPrimes, 2 ≤ p ∧ p ≤ 131 := fun p hp => by
      have h := smallOddPrimes_props p hp
      exact ⟨h.1.two_le, h.2.2⟩
    have hrej := rejectMask_bit hle (by omega) smallOddPrimes hps
    rw [← Bool.not_eq_true, hrej]
    constructor
    · intro hno
      refine ⟨hle, ?_, by omega⟩
      by_contra hnot
      have hmp : i.minFac.Prime := Nat.minFac_prime (by omega)
      have hsq : i.minFac ^ 2 ≤ i := Nat.minFac_sq_le_self (by omega) hnot
      have hlt : i.minFac < 135 := by
        by_contra hge
        have : 135 ^ 2 ≤ i.minFac ^ 2 := Nat.pow_le_pow_left (by omega) 2
        omega
      have hne2 : i.minFac ≠ 2 := by
        intro h2
        have hd : 2 ∣ i := h2 ▸ i.minFac_dvd
        omega
      have hmem : i.minFac ∈ smallOddPrimes :=
        smallOddPrimes_complete ⟨i.minFac, hlt⟩ hmp hne2
      exact hno ⟨i.minFac, hmem, i.minFac_dvd,
        ne_of_lt ((Nat.not_prime_iff_minFac_lt (by omega)).mp hnot)⟩
    · rintro ⟨_, hp, _⟩ ⟨p, hpmem, hdvd, hne⟩
      have hp2 : 2 ≤ p := (smallOddPrimes_props p hpmem).1.two_le
      exact hne ((Nat.dvd_prime_two_le hp hp2).mp hdvd)

private def oddPrimeMask : Nat := oddPrimeMaskSpec

private def oddPrimeMask_ok : PLift (oddPrimeMask = oddPrimeMaskSpec) := ⟨rfl⟩

private lemma oddPrimeMask_bit (i : Nat) :
    oddPrimeMask.testBit i = true ↔ i ≤ 18160 ∧ i.Prime ∧ i ≠ 2 := by
  rw [oddPrimeMask_ok.down, oddPrimeMaskSpec_bit]

-- Reversed bitset of odd semiprimes <= 18160: bit (18160 - m) is set iff
-- m <= 18160 is odd and ArithmeticFunction.cardFactors m = 2.

private lemma cardFactors_eq_two_iff (m : Nat) :
    ArithmeticFunction.cardFactors m = 2 ↔ ∃ a b, a.Prime ∧ b.Prime ∧ a ≤ b ∧ m = a * b := by
  constructor
  · intro h
    rw [ArithmeticFunction.cardFactors_apply] at h
    have hm0 : m ≠ 0 := by
      intro hz
      subst hz
      simp at h
    rcases List.length_eq_two.mp h with ⟨a, b, hab⟩
    have ha : a.Prime :=
      Nat.prime_of_mem_primeFactorsList (show a ∈ m.primeFactorsList by simp [hab])
    have hb : b.Prime :=
      Nat.prime_of_mem_primeFactorsList (show b ∈ m.primeFactorsList by simp [hab])
    have hprod : m = a * b := by
      have hp := Nat.prod_primeFactorsList hm0
      rw [hab] at hp
      simpa using hp.symm
    rcases le_total a b with hle | hle
    · exact ⟨a, b, ha, hb, hle, hprod⟩
    · exact ⟨b, a, hb, ha, hle, by rw [hprod, Nat.mul_comm]⟩
  · rintro ⟨a, b, ha, hb, _, rfl⟩
    rw [ArithmeticFunction.cardFactors_mul ha.ne_zero hb.ne_zero,
      ArithmeticFunction.cardFactors_apply_prime ha,
      ArithmeticFunction.cardFactors_apply_prime hb]

private def revSemiAux (pm p : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | n + 1, acc =>
    let q := p + 2 * n
    let acc' := if pm.testBit q then acc ||| (1 <<< (18160 - p * q)) else acc
    revSemiAux pm p n acc'

private lemma revSemiAux_bit (pm p : Nat) :
    ∀ n acc j,
      (revSemiAux pm p n acc).testBit j = true ↔
        acc.testBit j = true ∨
          ∃ r < n, pm.testBit (p + 2 * r) = true ∧ j = 18160 - p * (p + 2 * r) := by
  intro n
  induction n with
  | zero =>
    intro acc j
    simp [revSemiAux]
  | succ n ih =>
    intro acc j
    simp only [revSemiAux]
    rw [ih]
    cases hq : pm.testBit (p + 2 * n)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      constructor
      · rintro (h | ⟨r, hr, hpm, hj⟩)
        · exact Or.inl h
        · exact Or.inr ⟨r, by omega, hpm, hj⟩
      · rintro (h | ⟨r, hr, hpm, hj⟩)
        · exact Or.inl h
        · by_cases hrn : r = n
          · subst hrn
            rw [hq] at hpm
            cases hpm
          · exact Or.inr ⟨r, by omega, hpm, hj⟩
    · simp only [↓reduceIte, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft,
        Bool.and_eq_true, decide_eq_true_eq, Nat.testBit_one_eq_true_iff_self_eq_zero]
      constructor
      · rintro ((h | ⟨hle, hsub⟩) | ⟨r, hr, hpm, hj⟩)
        · exact Or.inl h
        · exact Or.inr ⟨n, by omega, hq, by omega⟩
        · exact Or.inr ⟨r, by omega, hpm, hj⟩
      · rintro (h | ⟨r, hr, hpm, hj⟩)
        · exact Or.inl (Or.inl h)
        · by_cases hrn : r = n
          · subst hrn
            exact Or.inl (Or.inr ⟨by omega, by omega⟩)
          · exact Or.inr ⟨r, by omega, hpm, hj⟩

private def revSemiForPrime (pm p : Nat) : Nat :=
  revSemiAux pm p ((18160 / p - p) / 2 + 1) 0

private def revSemiSpec (pm : Nat) : List Nat → Nat
  | [] => 0
  | p :: ps => revSemiForPrime pm p ||| revSemiSpec pm ps

private lemma revSemiSpec_bit (pm : Nat) (ps : List Nat) (j : Nat) :
    (revSemiSpec pm ps).testBit j = true ↔
      ∃ p ∈ ps, ∃ r < (18160 / p - p) / 2 + 1,
        pm.testBit (p + 2 * r) = true ∧ j = 18160 - p * (p + 2 * r) := by
  induction ps with
  | nil => simp [revSemiSpec]
  | cons p ps ih =>
    rw [revSemiSpec, Nat.testBit_or, Bool.or_eq_true, revSemiForPrime, revSemiAux_bit, ih]
    simp only [Nat.zero_testBit, Bool.false_eq_true, false_or, List.mem_cons]
    constructor
    · rintro (h | ⟨q, hq, hr⟩)
      · exact ⟨p, Or.inl rfl, h⟩
      · exact ⟨q, Or.inr hq, hr⟩
    · rintro ⟨q, rfl | hq, hr⟩
      · exact Or.inl hr
      · exact Or.inr ⟨q, hq, hr⟩

private def revSemiMask : Nat := revSemiSpec oddPrimeMask smallOddPrimes

private def revSemiMask_ok :
    PLift (revSemiMask = revSemiSpec oddPrimeMask smallOddPrimes) := ⟨rfl⟩

private lemma revSemiMask_bit (j : Nat) :
    revSemiMask.testBit j = true ↔
      ∃ m ≤ 18160, m % 2 = 1 ∧ ArithmeticFunction.cardFactors m = 2 ∧ j = 18160 - m := by
  rw [revSemiMask_ok.down, revSemiSpec_bit]
  constructor
  · rintro ⟨p, hpmem, r, hr, hqbit, hj⟩
    obtain ⟨hp, hpne2, hple⟩ := smallOddPrimes_props p hpmem
    obtain ⟨hqle, hq, hqne2⟩ := (oddPrimeMask_bit (p + 2 * r)).mp hqbit
    have hpodd : p % 2 = 1 := by
      rcases hp.eq_two_or_odd with rfl | h
      · exact absurd rfl hpne2
      · exact h
    have hqodd : (p + 2 * r) % 2 = 1 := by omega
    have hpdiv : p ≤ 18160 / p := by
      have hp2 : p * p ≤ 18160 := by
        have := Nat.mul_le_mul hple hple
        omega
      exact (Nat.le_div_iff_mul_le hp.pos).mpr hp2
    have hqdiv : p + 2 * r ≤ 18160 / p := by omega
    have hmle : p * (p + 2 * r) ≤ 18160 := by
      have h1 := Nat.mul_le_mul_left p hqdiv
      have h2 := Nat.mul_div_le 18160 p
      omega
    have hmodd : (p * (p + 2 * r)) % 2 = 1 := by
      rw [Nat.mul_mod, hpodd, hqodd]
    refine ⟨p * (p + 2 * r), hmle, hmodd, ?_, hj⟩
    exact (cardFactors_eq_two_iff _).mpr ⟨p, p + 2 * r, hp, hq, by omega, rfl⟩
  · rintro ⟨m, hmle, hmodd, hcf, hj⟩
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := (cardFactors_eq_two_iff m).mp hcf
    have hane2 : a ≠ 2 := by
      rintro rfl
      omega
    have hbne2 : b ≠ 2 := by
      rintro rfl
      omega
    have haodd : a % 2 = 1 := by
      rcases ha.eq_two_or_odd with rfl | h
      · exact absurd rfl hane2
      · exact h
    have hbodd : b % 2 = 1 := by
      rcases hb.eq_two_or_odd with rfl | h
      · exact absurd rfl hbne2
      · exact h
    have ha135 : a < 135 := by
      by_contra hge
      have h1 : 135 * 135 ≤ a * a := Nat.mul_le_mul (by omega) (by omega)
      have h2 : a * a ≤ a * b := Nat.mul_le_mul_left a hab
      omega
    have hamem : a ∈ smallOddPrimes := smallOddPrimes_complete ⟨a, ha135⟩ ha hane2
    have hble : b ≤ 18160 := by
      have := Nat.mul_le_mul_right b ha.one_le
      omega
    have hbdiv : b ≤ 18160 / a :=
      (Nat.le_div_iff_mul_le ha.pos).mpr (by simpa [Nat.mul_comm] using hmle)
    refine ⟨a, hamem, (b - a) / 2, by omega, ?_, ?_⟩
    · have heq : a + 2 * ((b - a) / 2) = b := by omega
      rw [heq]
      exact (oddPrimeMask_bit b).mpr ⟨hble, hb, hbne2⟩
    · have heq : a + 2 * ((b - a) / 2) = b := by omega
      rw [heq]
      exact hj

private lemma pairMask_bit {k : Nat} (hk : k ≤ 9080) (p : Nat) :
    (oddPrimeMask &&& (revSemiMask >>> (18160 - 2 * k))).testBit p = true ↔
      p < 2 * k ∧ p.Prime ∧ p ≠ 2 ∧ ArithmeticFunction.cardFactors (2 * k - p) = 2 := by
  rw [Nat.testBit_and, Bool.and_eq_true, oddPrimeMask_bit, Nat.testBit_shiftRight, revSemiMask_bit]
  constructor
  · rintro ⟨⟨_, hp, hne2⟩, ⟨m, hmle, hmodd, hcf, heq⟩⟩
    have hmpos : 0 < m := by omega
    have hlt : p < 2 * k := by omega
    have hsub : 2 * k - p = m := by omega
    rw [hsub]
    exact ⟨hlt, hp, hne2, hcf⟩
  · rintro ⟨hlt, hp, hne2, hcf⟩
    have hpodd : p % 2 = 1 := by
      rcases hp.eq_two_or_odd with rfl | h
      · exact absurd rfl hne2
      · exact h
    refine ⟨⟨by omega, hp, hne2⟩, ⟨2 * k - p, by omega, by omega, hcf, by omega⟩⟩

-- 16-bit SWAR popcount modulo 65535 for bitsets of width 18176 = 16 * 1136.

private def packed (w len : Nat) (f : Nat → Nat) : Nat :=
  ∑ j ∈ range len, f j * 2 ^ (w * j)

private lemma packed_lt {w len : Nat} (f : Nat → Nat) (hf : ∀ j < len, f j < 2 ^ w) :
    packed w len f < 2 ^ (w * len) := by
  induction len with
  | zero => simp [packed]
  | succ len ih =>
    unfold packed at *
    rw [sum_range_succ]
    have hprev := ih (fun j hj => hf j (by omega))
    have hlast : f len + 1 ≤ 2 ^ w := hf len (by omega)
    have hmul : (f len + 1) * 2 ^ (w * len) ≤ 2 ^ w * 2 ^ (w * len) :=
      Nat.mul_le_mul_right _ hlast
    rw [Nat.add_mul, one_mul] at hmul
    rw [Nat.mul_succ, Nat.pow_add, Nat.mul_comm (2 ^ (w * len))]
    omega

private lemma packed_testBit {w len : Nat} (hw : 0 < w) (f : Nat → Nat)
    (hf : ∀ j < len, f j < 2 ^ w) (i : Nat) :
    (packed w len f).testBit i = if i / w < len then (f (i / w)).testBit (i % w) else false := by
  induction len with
  | zero => simp [packed]
  | succ len ih =>
    have hprev_lt : packed w len f < 2 ^ (w * len) := packed_lt f (fun j hj => hf j (by omega))
    have hsplit : packed w (len + 1) f = (f len <<< (w * len)) ||| packed w len f := by
      rw [← Nat.shiftLeft_add_eq_or_of_lt hprev_lt, Nat.shiftLeft_eq]
      unfold packed
      rw [sum_range_succ, Nat.add_comm]
    rw [hsplit, Nat.testBit_or, Nat.testBit_shiftLeft, ih (fun j hj => hf j (by omega))]
    by_cases hlt : i / w < len
    · have hi_lt : i < w * len := by
        have hdm := Nat.div_add_mod i w
        have hml : i % w < w := Nat.mod_lt i hw
        have h1 : w * (i / w + 1) ≤ w * len := Nat.mul_le_mul_left w (by omega)
        rw [Nat.mul_add, Nat.mul_one] at h1
        omega
      have hge_false : decide (w * len ≤ i) = false := decide_eq_false (by omega)
      have hlt' : i / w < len + 1 := by omega
      simp [hlt, hlt', hge_false]
    · have hi_ge : w * len ≤ i := by
        have hdm := Nat.div_add_mod i w
        have h1 : w * len ≤ w * (i / w) := Nat.mul_le_mul_left w (by omega)
        omega
      simp only [hlt, ↓reduceIte, Bool.or_false, decide_eq_true hi_ge, Bool.true_and]
      by_cases heq : i / w = len
      · have hsub : i - w * len = i % w := by
          have hdm := Nat.div_add_mod i w
          rw [heq] at hdm
          omega
        simp [heq, hsub]
      · have hnot : ¬ (i / w < len + 1) := by omega
        simp only [hnot, ↓reduceIte]
        have hge : w ≤ i - w * len := by
          have hdm := Nat.div_add_mod i w
          have h1 : w * (len + 1) ≤ w * (i / w) := Nat.mul_le_mul_left w (by omega)
          rw [Nat.mul_add, Nat.mul_one] at h1
          omega
        have hlt2 : f len < 2 ^ (i - w * len) :=
          lt_of_lt_of_le (hf len (by omega)) (Nat.pow_le_pow_right (by decide : 0 < 2) hge)
        exact Nat.testBit_lt_two_pow hlt2

private lemma swarMask_eq_packed (w K : Nat) (hw : 0 < w) :
    (2 ^ w - 1) * pulses (2 * w) K = packed (2 * w) K (fun _ => 2 ^ w - 1) := by
  unfold pulses packed
  have hbase : 2 ≤ (2 : Nat) ^ (2 * w) := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) (show 1 ≤ 2 * w by omega)
  rw [← Nat.geomSum_eq hbase, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Nat.pow_mul]

private lemma testBit_two_pow_sub_one (w r : Nat) :
    (2 ^ w - 1).testBit r = decide (r < w) := by
  have h1 : 2 ^ w - 1 = pulses 1 w := by
    unfold pulses
    simp
  rw [h1]
  apply Bool.eq_iff_iff.mpr
  rw [pulses_bit (by decide), decide_eq_true_eq]
  constructor
  · rintro ⟨j, hj, rfl⟩
    omega
  · intro hr
    exact ⟨r, hr, by omega⟩

private lemma swarStep {w K : Nat} (hw : 0 < w) (f : Nat → Nat)
    (hf : ∀ j < 2 * K, f j < 2 ^ w) :
    let x := packed w (2 * K) f
    let m := (2 ^ w - 1) * pulses (2 * w) K
    (x &&& m) + ((x >>> w) &&& m) = packed (2 * w) K (fun j => f (2 * j) + f (2 * j + 1)) := by
  intro x m
  have hw2 : 0 < 2 * w := by omega
  have hpow : 2 ^ w < 2 ^ (2 * w) := Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega)
  have hm_eq : m = packed (2 * w) K (fun _ => 2 ^ w - 1) := swarMask_eq_packed w K hw
  have hm_bd : ∀ j < K, 2 ^ w - 1 < 2 ^ (2 * w) :=
    fun _ _ => lt_of_le_of_lt (Nat.sub_le _ _) hpow
  have hlo : x &&& m = packed (2 * w) K (fun j => f (2 * j)) := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, hm_eq,
      packed_testBit hw f hf i,
      packed_testBit hw2 (fun _ => 2 ^ w - 1) hm_bd i,
      packed_testBit hw2 (fun j => f (2 * j)) (fun j hj => (hf (2 * j) (by omega)).trans hpow) i]
    by_cases hq : i / (2 * w) < K
    · simp only [hq, ↓reduceIte, testBit_two_pow_sub_one]
      by_cases hr : i % (2 * w) < w
      · have hdecomp : i = w * (2 * (i / (2 * w))) + i % (2 * w) := by
          have hdm := Nat.div_add_mod i (2 * w)
          rw [← Nat.mul_assoc, Nat.mul_comm w 2]
          exact hdm.symm
        have hdiv : i / w = 2 * (i / (2 * w)) := by
          calc i / w = (w * (2 * (i / (2 * w))) + i % (2 * w)) / w := congrArg (· / w) hdecomp
            _ = 2 * (i / (2 * w)) + i % (2 * w) / w := Nat.mul_add_div hw _ _
            _ = 2 * (i / (2 * w)) := by rw [Nat.div_eq_of_lt hr, Nat.add_zero]
        have hmod : i % w = i % (2 * w) := by
          calc i % w = (w * (2 * (i / (2 * w))) + i % (2 * w)) % w := congrArg (· % w) hdecomp
            _ = i % (2 * w) % w := Nat.mul_add_mod _ _ _
            _ = i % (2 * w) := Nat.mod_eq_of_lt hr
        have hlt2 : 2 * (i / (2 * w)) < 2 * K := by omega
        rw [hdiv, hmod]
        simp [hr, hlt2]
      · simp only [decide_eq_false hr, Bool.and_false]
        have hlt2 : f (2 * (i / (2 * w))) < 2 ^ (i % (2 * w)) :=
          lt_of_lt_of_le (hf (2 * (i / (2 * w))) (by omega))
            (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
        exact (Nat.testBit_lt_two_pow hlt2).symm
    · simp [hq]
  have hhi : (x >>> w) &&& m = packed (2 * w) K (fun j => f (2 * j + 1)) := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, Nat.testBit_shiftRight, hm_eq,
      packed_testBit hw f hf (w + i),
      packed_testBit hw2 (fun _ => 2 ^ w - 1) hm_bd i,
      packed_testBit hw2 (fun j => f (2 * j + 1))
        (fun j hj => (hf (2 * j + 1) (by omega)).trans hpow) i]
    by_cases hq : i / (2 * w) < K
    · simp only [hq, ↓reduceIte, testBit_two_pow_sub_one]
      by_cases hr : i % (2 * w) < w
      · have hdecomp : w + i = w * (2 * (i / (2 * w)) + 1) + i % (2 * w) := by
          have hdm := Nat.div_add_mod i (2 * w)
          rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm w 2]
          omega
        have hdiv : (w + i) / w = 2 * (i / (2 * w)) + 1 := by
          calc (w + i) / w
              = (w * (2 * (i / (2 * w)) + 1) + i % (2 * w)) / w := congrArg (· / w) hdecomp
            _ = (2 * (i / (2 * w)) + 1) + i % (2 * w) / w := Nat.mul_add_div hw _ _
            _ = 2 * (i / (2 * w)) + 1 := by rw [Nat.div_eq_of_lt hr, Nat.add_zero]
        have hmod : (w + i) % w = i % (2 * w) := by
          calc (w + i) % w
              = (w * (2 * (i / (2 * w)) + 1) + i % (2 * w)) % w := congrArg (· % w) hdecomp
            _ = i % (2 * w) % w := Nat.mul_add_mod _ _ _
            _ = i % (2 * w) := Nat.mod_eq_of_lt hr
        have hlt2 : 2 * (i / (2 * w)) + 1 < 2 * K := by omega
        rw [hdiv, hmod]
        simp [hr, hlt2]
      · simp only [decide_eq_false hr, Bool.and_false]
        have hlt2 : f (2 * (i / (2 * w)) + 1) < 2 ^ (i % (2 * w)) :=
          lt_of_lt_of_le (hf (2 * (i / (2 * w)) + 1) (by omega))
            (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega))
        exact (Nat.testBit_lt_two_pow hlt2).symm
    · simp [hq]
  rw [hlo, hhi]
  unfold packed
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Nat.add_mul]

private lemma sum_range_pair (K : Nat) (f : Nat → Nat) :
    ∑ j ∈ range K, (f (2 * j) + f (2 * j + 1)) = ∑ i ∈ range (2 * K), f i := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [sum_range_succ, ih, show 2 * (K + 1) = 2 * K + 1 + 1 by omega,
      sum_range_succ, sum_range_succ, Nat.add_assoc]

private lemma packed16_mod (K : Nat) (f : Nat → Nat) (hsum : ∑ j ∈ range K, f j < 65535) :
    packed 16 K f % 65535 = ∑ j ∈ range K, f j := by
  have hm : (2 ^ 16 : Nat) ≡ 1 [MOD 65535] := by decide
  have hrel : packed 16 K f ≡ ∑ j ∈ range K, f j [MOD 65535] := by
    induction K with
    | zero => simp [packed, Nat.ModEq]
    | succ K ih =>
      unfold packed at *
      rw [sum_range_succ, sum_range_succ]
      apply (ih (by
        have := sum_range_succ f K
        omega)).add
      rw [Nat.pow_mul]
      simpa using (Nat.ModEq.refl (f K)).mul (hm.pow K)
  exact Eq.trans hrel (Nat.mod_eq_of_lt hsum)

private def M1 : Nat := pulses 2 9088
private def M2 : Nat := 3 * pulses 4 4544
private def M4 : Nat := 15 * pulses 8 2272
private def M8 : Nat := 255 * pulses 16 1136

private def swarPop (m1 m2 m4 m8 x : Nat) : Nat :=
  let x1 := (x &&& m1) + ((x >>> 1) &&& m1)
  let x2 := (x1 &&& m2) + ((x1 >>> 2) &&& m2)
  let x4 := (x2 &&& m4) + ((x2 >>> 4) &&& m4)
  let x8 := (x4 &&& m8) + ((x4 >>> 8) &&& m8)
  x8 % 65535

private lemma swarPop_eq (x : Nat) (hx : ∀ i ≥ 18176, x.testBit i = false) :
    swarPop M1 M2 M4 M8 x = ∑ i ∈ range 18176, (x.testBit i).toNat := by
  let f0 : Nat → Nat := fun i => (x.testBit i).toNat
  let f1 : Nat → Nat := fun j => f0 (2 * j) + f0 (2 * j + 1)
  let f2 : Nat → Nat := fun j => f1 (2 * j) + f1 (2 * j + 1)
  let f4 : Nat → Nat := fun j => f2 (2 * j) + f2 (2 * j + 1)
  let f8 : Nat → Nat := fun j => f4 (2 * j) + f4 (2 * j + 1)
  have hf0 : ∀ j < 18176, f0 j ≤ 1 := fun j _ => by
    dsimp [f0]; cases x.testBit j <;> decide
  have hf1 : ∀ j < 9088, f1 j ≤ 2 := fun j hj => by
    dsimp [f1]; have := hf0 (2 * j) (by omega); have := hf0 (2 * j + 1) (by omega); omega
  have hf2 : ∀ j < 4544, f2 j ≤ 4 := fun j hj => by
    dsimp [f2]; have := hf1 (2 * j) (by omega); have := hf1 (2 * j + 1) (by omega); omega
  have hf4 : ∀ j < 2272, f4 j ≤ 8 := fun j hj => by
    dsimp [f4]; have := hf2 (2 * j) (by omega); have := hf2 (2 * j + 1) (by omega); omega
  have hf8 : ∀ j < 1136, f8 j ≤ 16 := fun j hj => by
    dsimp [f8]; have := hf4 (2 * j) (by omega); have := hf4 (2 * j + 1) (by omega); omega
  have hx_eq : x = packed 1 18176 f0 := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [packed_testBit (by decide : 0 < 1) f0 (fun j hj => by have := hf0 j hj; omega) i]
    simp only [Nat.div_one, Nat.mod_one]
    by_cases hi : i < 18176
    · simp only [hi, ↓reduceIte, f0]
      cases x.testBit i <;> decide
    · simp only [hi, ↓reduceIte]
      exact hx i (by omega)
  have h1 : (x &&& M1) + ((x >>> 1) &&& M1) = packed 2 9088 f1 := by
    rw [hx_eq]
    simpa [M1, f1] using swarStep (w := 1) (K := 9088) (by decide) f0
      (fun j hj => by have := hf0 j (by omega); omega)
  have h2 : (packed 2 9088 f1 &&& M2) + ((packed 2 9088 f1 >>> 2) &&& M2) =
      packed 4 4544 f2 := by
    simpa [M2, f2] using swarStep (w := 2) (K := 4544) (by decide) f1
      (fun j hj => by have := hf1 j (by omega); omega)
  have h4 : (packed 4 4544 f2 &&& M4) + ((packed 4 4544 f2 >>> 4) &&& M4) =
      packed 8 2272 f4 := by
    simpa [M4, f4] using swarStep (w := 4) (K := 2272) (by decide) f2
      (fun j hj => by have := hf2 j (by omega); omega)
  have h8 : (packed 8 2272 f4 &&& M8) + ((packed 8 2272 f4 >>> 8) &&& M8) =
      packed 16 1136 f8 := by
    simpa [M8, f8] using swarStep (w := 8) (K := 1136) (by decide) f4
      (fun j hj => by have := hf4 j (by omega); omega)
  have hsum_eq : ∑ j ∈ range 1136, f8 j = ∑ i ∈ range 18176, f0 i := by
    rw [sum_range_pair 1136 f4, sum_range_pair 2272 f2,
      sum_range_pair 4544 f1, sum_range_pair 9088 f0]
  have hsum_lt : ∑ j ∈ range 1136, f8 j < 65535 := by
    have hle : ∑ j ∈ range 1136, f8 j ≤ ∑ _j ∈ range 1136, (16 : Nat) :=
      Finset.sum_le_sum fun j hj => hf8 j (Finset.mem_range.mp hj)
    simp at hle
    omega
  unfold swarPop
  dsimp only
  rw [h1, h2, h4, h8, packed16_mod 1136 f8 hsum_lt, hsum_eq]

private lemma swarPop_eq_dec {k : Nat} (hk : k ≤ 9080) :
    swarPop M1 M2 M4 M8 (oddPrimeMask &&& (revSemiMask >>> (18160 - 2 * k))) = dec (2 * k) := by
  let x := oddPrimeMask &&& (revSemiMask >>> (18160 - 2 * k))
  have hx : ∀ i ≥ 18176, x.testBit i = false := fun i hi => by
    dsimp [x]
    rw [Nat.testBit_and]
    have hpm : oddPrimeMask.testBit i = false := by
      cases h : oddPrimeMask.testBit i
      · rfl
      · exfalso
        have := (oddPrimeMask_bit i).mp h
        omega
    simp [hpm]
  rw [swarPop_eq x hx]
  have hcard :
      ∑ i ∈ range 18176, (x.testBit i).toNat =
        ((range 18176).filter (fun p => x.testBit p = true)).card := by
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    cases x.testBit i <;> simp
  rw [hcard]
  unfold dec
  apply congrArg Finset.card
  ext p
  simp only [Finset.mem_filter, Finset.mem_range, x, pairMask_bit hk]
  constructor
  · rintro ⟨_, hlt, hp, hne2, hcf⟩
    exact ⟨hlt, hp, hne2, hcf⟩
  · rintro ⟨hlt, hp, hne2, hcf⟩
    exact ⟨by omega, hlt, hp, hne2, hcf⟩

-- The counts attained by `k = 1, ..., 9080`, as the bits of `att` (in blocks of 100 values of `k`).
private def cnt (k : Nat) : Nat := swarPop M1 M2 M4 M8 (oddPrimeMask &&& (revSemiMask >>> (18160 - 2 * k)))
private def blk (c : Nat) : Nat := (List.range 100).foldr (fun i b =>
  (if 100 * c + i + 1 ≤ 9080 then 2 ^ cnt (100 * c + i + 1) else 0) ||| b) 0
private def att : Nat := (List.range 91).foldr (fun c a => blk c ||| a) 0
private lemma tb_fold (g : Nat → Nat) (n : Nat) : ∀ l : List Nat,
    (l.foldr (fun k a => g k ||| a) 0).testBit n = true → ∃ k ∈ l, (g k).testBit n = true
  | [], h => by simp at h
  | k :: l, h => by
    rw [List.foldr_cons, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨k, List.mem_cons_self, h⟩
    · obtain ⟨k', hk', h'⟩ := tb_fold g n l h
      exact ⟨k', List.mem_cons_of_mem _ hk', h'⟩
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private def att_ok : PLift ((List.range 801).all (fun n => n == 12 || att.testBit n) = true) :=
  ⟨by decide +kernel⟩
theorem solution : OMA.R_oeis_a339709_R1.H3 := by
  intro n hn hne12
  have h := List.all_eq_true.mp att_ok.down n (List.mem_range.mpr (by omega))
  simp only [Bool.or_eq_true, beq_iff_eq, hne12, false_or] at h
  obtain ⟨c, -, h⟩ := tb_fold blk n _ h
  obtain ⟨i, -, h⟩ := tb_fold (fun i => if 100 * c + i + 1 ≤ 9080 then 2 ^ cnt (100 * c + i + 1) else 0)
    n _ h
  split at h
  · rename_i hk
    rw [Nat.testBit_two_pow, decide_eq_true_eq] at h
    exact ⟨100 * c + i + 1, by omega, by rw [← swarPop_eq_dec hk]; exact h⟩
  · simp at h
end A339709H3

theorem OMA.solution : OMA.R_oeis_a339709_R1.H3 := by
  exact A339709H3.solution
