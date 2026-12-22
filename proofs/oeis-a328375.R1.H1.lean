-- Credit: @Qwer2077 (original proof); checkpoints now computed instead of stored.
import OMAReductions.R_oeis_a328375_R1

/-!
# Proof of oeis-a328375.R1.H1

Proves `Nat.count Has777 34160 = 30536`, i.e., exactly 30,536 exponents `0 ≤ k < 34160`
have the decimal substring `777` in `2 ^ k`.

Maintains `2 ^ k` in packed 4-bit-per-digit BCD inside a single GMP `Nat`, doubling every
decimal digit in parallel via SWAR add-3/carry (`c = ((b + 3*M1) &&& (8*M1)) >>> 3`,
`b' = (b + 3*c) <<< 1`) and testing all overlapping 3-digit windows for `777` simultaneously
in 5 bitwise operations. Split into 16 independent checkpoints of 2135 steps each so
each `decide +kernel` call frees its kernel cache immediately.
-/

namespace OMAProofA328375H1

open OMA.S_oeis_a328375

-- Basic properties of rep1 D = (16^D - 1) / 15 = 0x111...1 (D hex digits)
private def rep1 (D : ℕ) : ℕ := ((1 <<< (4 * D)) - 1) / 15

private lemma shift4_eq_pow16 (D : ℕ) : 1 <<< (4 * D) = 16 ^ D := by
  rw [Nat.shiftLeft_eq, one_mul, pow_mul]; norm_num

private lemma mul_rep1 (D : ℕ) : 15 * rep1 D + 1 = 16 ^ D := by
  unfold rep1
  rw [shift4_eq_pow16]
  have hdvd : 15 ∣ 16 ^ D - 1 := by
    induction D with
    | zero => simp
    | succ d ih =>
      rcases ih with ⟨t, ht⟩
      have hpos : 1 ≤ 16 ^ d := Nat.one_le_pow d 16 (by omega)
      refine ⟨1 + 16 * t, ?_⟩
      rw [pow_succ']; omega
  have hpos : 1 ≤ 16 ^ D := Nat.one_le_pow D 16 (by omega)
  have hm := Nat.mul_div_cancel' hdvd
  omega

private lemma rep1_zero : rep1 0 = 0 := by decide

private lemma rep1_succ (D : ℕ) : rep1 (D + 1) = 1 + 16 * rep1 D := by
  have h1 := mul_rep1 (D + 1)
  have h2 := mul_rep1 D
  rw [pow_succ'] at h1
  omega

-- Packed nibble bitwise decomposition: (a + 16*A) op (c + 16*C)
private lemma testBit_add_mul16 (a A t : ℕ) (ha : a < 16) :
    (a + 16 * A).testBit t = if t < 4 then a.testBit t else A.testBit (t - 4) := by
  have h16 : (16 : ℕ) = 2 ^ 4 := rfl
  split_ifs with ht
  · simp only [Nat.testBit_eq_decide_div_mod_eq]
    have hdiv : (a + 16 * A) / 2 ^ t = a / 2 ^ t + 2 ^ (4 - t) * A := by
      rw [show 16 * A = 2 ^ t * (2 ^ (4 - t) * A) by
        rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' (by omega), h16],
        add_comm, Nat.mul_add_div (by positivity), add_comm]
    have hev : 2 ∣ 2 ^ (4 - t) := dvd_pow_self 2 (by omega)
    rcases hev with ⟨u, hu⟩
    rw [hdiv, hu, mul_assoc, Nat.add_mul_mod_self_left]
  · simp only [Nat.testBit_eq_decide_div_mod_eq]
    have hdiv : (a + 16 * A) / 2 ^ t = A / 2 ^ (t - 4) := by
      conv_lhs => rw [show t = 4 + (t - 4) by omega]
      rw [pow_add, ← Nat.div_div_eq_div_mul, show (2 ^ 4 : ℕ) = 16 by rfl,
        add_comm, Nat.mul_add_div (by omega : 0 < 16), Nat.div_eq_of_lt ha, add_zero]
    rw [hdiv]

private lemma rep1_testBit : ∀ (D t : ℕ), (rep1 D).testBit t = decide (t % 4 = 0 ∧ t / 4 < D)
  | 0, t => by simp [rep1_zero]
  | D + 1, t => by
    rw [rep1_succ, testBit_add_mul16 _ _ t (by omega)]
    split_ifs with ht
    · interval_cases t <;> simp [show Nat.testBit 1 0 = true by decide,
        show Nat.testBit 1 1 = false by decide, show Nat.testBit 1 2 = false by decide,
        show Nat.testBit 1 3 = false by decide]
    · rw [rep1_testBit D (t - 4)]
      have hmod : (t - 4) % 4 = t % 4 := by omega
      have hdiv : (t - 4) / 4 < D ↔ t / 4 < D + 1 := by omega
      simp [hmod, hdiv]

private lemma and_mul16 {a c : ℕ} (ha : a < 16) (hc : c < 16) (A C : ℕ) :
    (a + 16 * A) &&& (c + 16 * C) = (a &&& c) + 16 * (A &&& C) := by
  have hac : a &&& c < 16 := lt_of_le_of_lt Nat.and_le_left ha
  apply Nat.eq_of_testBit_eq; intro t
  rw [Nat.testBit_and, testBit_add_mul16 _ _ t ha, testBit_add_mul16 _ _ t hc,
    testBit_add_mul16 _ _ t hac]
  split_ifs <;> simp [Nat.testBit_and]

private lemma shr3_mul16 {a : ℕ} (ha : a < 16) (A : ℕ) :
    (a + 16 * A) >>> 3 = (a >>> 3) + 2 * A := by
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
  show (a + 16 * A) / 8 = a / 8 + 2 * A
  rw [show 16 * A = 8 * (2 * A) by ring, add_comm, Nat.mul_add_div (by omega : 0 < 8), add_comm]

-- BCD validity and decimal value
private def bcdValid : ℕ → ℕ → Prop
  | 0, b => b = 0
  | D + 1, b => b % 16 < 10 ∧ bcdValid D (b / 16)

private def bcdVal : ℕ → ℕ → ℕ
  | 0, _ => 0
  | D + 1, b => b % 16 + 10 * bcdVal D (b / 16)

private lemma bcdValid_zero : ∀ D, bcdValid D 0
  | 0 => rfl
  | D + 1 => ⟨by omega, by simpa using bcdValid_zero D⟩

private lemma bcdValid_one (d : ℕ) : bcdValid (d + 1) 1 := by
  show 1 % 16 < 10 ∧ bcdValid d (1 / 16)
  exact ⟨by omega, by simpa using bcdValid_zero d⟩

private lemma bcdVal_zero : ∀ D, bcdVal D 0 = 0
  | 0 => rfl
  | D + 1 => by simp [bcdVal, bcdVal_zero D]

private lemma bcdVal_one (d : ℕ) : bcdVal (d + 1) 1 = 1 := by
  simp [bcdVal, bcdVal_zero]

private lemma bcdValid_mono : ∀ {D1 D2 b : ℕ}, D1 ≤ D2 → bcdValid D1 b → bcdValid D2 b
  | 0, D2, b, _, hb => by subst hb; exact bcdValid_zero D2
  | D1 + 1, 0, _, h, _ => by omega
  | D1 + 1, D2 + 1, b, h, ⟨hd, hq⟩ => ⟨hd, bcdValid_mono (by omega) hq⟩

private lemma bcdVal_mono : ∀ {D1 D2 b : ℕ}, D1 ≤ D2 → bcdValid D1 b → bcdVal D2 b = bcdVal D1 b
  | 0, D2, b, _, hb => by subst hb; exact bcdVal_zero D2
  | D1 + 1, 0, _, h, _ => by omega
  | D1 + 1, D2 + 1, b, h, ⟨_, hq⟩ => by
    have ih := bcdVal_mono (Nat.le_of_succ_le_succ h) hq
    simp only [bcdVal, ih]

private lemma bcdValid_trim : ∀ {D b : ℕ}, b < 16 ^ D → bcdValid (D + 1) b → bcdValid D b
  | 0, b, hlt, _ => by simp only [pow_zero] at hlt; show b = 0; omega
  | D + 1, b, hlt, ⟨hd, hq⟩ =>
    ⟨hd, bcdValid_trim (by rw [pow_succ'] at hlt; exact Nat.div_lt_of_lt_mul hlt) hq⟩

private lemma bcdVal_trim {D b : ℕ} (hlt : b < 16 ^ D) (hv : bcdValid (D + 1) b) :
    bcdVal D b = bcdVal (D + 1) b :=
  (bcdVal_mono (Nat.le_succ D) (bcdValid_trim hlt hv)).symm

private lemma bcdValid_nib_lt : ∀ {D b : ℕ} (i : ℕ), bcdValid D b → (b / 16 ^ i) % 16 < 10
  | 0, b, i, hb => by subst hb; simp
  | D + 1, b, 0, ⟨hd, _⟩ => by simpa using hd
  | D + 1, b, i + 1, ⟨_, hq⟩ => by
    rw [pow_succ', ← Nat.div_div_eq_div_mul]
    exact bcdValid_nib_lt i hq

private lemma bcdValid_lt_pow16 : ∀ {D b : ℕ}, bcdValid D b → b < 16 ^ D
  | 0, b, hb => by subst hb; simp
  | D + 1, b, ⟨hd, hq⟩ => by
    have := bcdValid_lt_pow16 hq
    rw [pow_succ']; omega

private lemma bcdVal_digit :
    ∀ {D b : ℕ} (i : ℕ), bcdValid D b → (bcdVal D b / 10 ^ i) % 10 = (b / 16 ^ i) % 16
  | 0, b, i, hb => by subst hb; simp [bcdVal]
  | D + 1, b, 0, ⟨hd, _⟩ => by
    simp only [bcdVal, pow_zero, Nat.div_one]
    omega
  | D + 1, b, i + 1, ⟨hd, hq⟩ => by
    rw [pow_succ', ← Nat.div_div_eq_div_mul, pow_succ', ← Nat.div_div_eq_div_mul]
    have hdiv : bcdVal (D + 1) b / 10 = bcdVal D (b / 16) := by
      simp only [bcdVal]
      omega
    rw [hdiv]
    exact bcdVal_digit i hq

-- SWAR BCD doubling soundness (with incoming carry cin <= 1)
private lemma bcdDouble_carry :
    ∀ (D b cin : ℕ), bcdValid D b → cin ≤ 1 →
      let m1 := rep1 D
      let c := ((b + 3 * m1) &&& (8 * m1)) >>> 3
      let res := cin + ((b + 3 * c) <<< 1)
      bcdValid (D + 1) res ∧ bcdVal (D + 1) res = cin + 2 * bcdVal D b
  | 0, b, cin, hb, hcin => by
    subst hb
    simp [rep1_zero, bcdValid, bcdVal]
    omega
  | D + 1, b, cin, ⟨hd, hq⟩, hcin => by
    dsimp only
    set d := b % 16
    set q := b / 16
    have hb_eq : b = d + 16 * q := by omega
    have hm1 : rep1 (D + 1) = 1 + 16 * rep1 D := rep1_succ D
    have hadd3 : b + 3 * rep1 (D + 1) = (d + 3) + 16 * (q + 3 * rep1 D) := by rw [hb_eq, hm1]; ring
    have h8 : 8 * rep1 (D + 1) = 8 + 16 * (8 * rep1 D) := by rw [hm1]; ring
    have hand : (b + 3 * rep1 (D + 1)) &&& (8 * rep1 (D + 1)) =
        ((d + 3) &&& 8) + 16 * ((q + 3 * rep1 D) &&& (8 * rep1 D)) := by
      rw [hadd3, h8]
      exact and_mul16 (by omega) (by omega) _ _
    have hshr : ((b + 3 * rep1 (D + 1)) &&& (8 * rep1 (D + 1))) >>> 3 =
        (((d + 3) &&& 8) >>> 3) + 16 * (((q + 3 * rep1 D) &&& (8 * rep1 D)) >>> 3) := by
      rw [hand, shr3_mul16 (lt_of_le_of_lt Nat.and_le_right (by omega))]
      have h8dvd : 8 ∣ ((q + 3 * rep1 D) &&& (8 * rep1 D)) := by
        have hlt : ∀ t < 3, (((q + 3 * rep1 D) &&& (8 * rep1 D)).testBit t) = false := by
          intro t ht
          rw [Nat.testBit_and]
          have : (8 * rep1 D).testBit t = false := by
            rw [Nat.testBit_eq_decide_div_mod_eq]
            have hdiv : (8 * rep1 D) / 2 ^ t = 2 ^ (3 - t) * rep1 D := by
              rw [show 8 * rep1 D = 2 ^ t * (2 ^ (3 - t) * rep1 D) by
                rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' (by omega)]; norm_num,
                Nat.mul_div_cancel_left _ (by positivity)]
            have hev : 2 ∣ 2 ^ (3 - t) := dvd_pow_self 2 (by omega)
            rcases hev with ⟨u, hu⟩
            rw [hdiv, hu, mul_assoc, Nat.mul_mod_right]; decide
          rw [this, Bool.and_false]
        have hmod : ((q + 3 * rep1 D) &&& (8 * rep1 D)) % 8 = 0 := by
          rw [show (8 : ℕ) = 2 ^ 3 by rfl, ← Nat.and_two_pow_sub_one_eq_mod]
          apply Nat.eq_of_testBit_eq; intro t
          rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one, Nat.zero_testBit]
          by_cases ht : t < 3
          · simp [hlt t ht]
          · simp [ht]
        exact Nat.dvd_of_mod_eq_zero hmod
      apply congrArg (Nat.add _)
      rw [Nat.shiftRight_eq_div_pow]
      have := Nat.mul_div_cancel' h8dvd
      change 2 * ((q + 3 * rep1 D) &&& (8 * rep1 D)) =
        16 * (((q + 3 * rep1 D) &&& (8 * rep1 D)) / 8)
      omega
    set cd := ((d + 3) &&& 8) >>> 3
    set cq := ((q + 3 * rep1 D) &&& (8 * rep1 D)) >>> 3
    have hcd : cd = if 5 ≤ d then 1 else 0 := by
      dsimp only [cd]; interval_cases d <;> rfl
    have hres_eq : cin + ((b + 3 * (((b + 3 * rep1 (D + 1)) &&& (8 * rep1 (D + 1))) >>> 3)) <<< 1) =
        (cin + 2 * (d + 3 * cd)) + 16 * ((q + 3 * cq) <<< 1) := by
      rw [hshr, Nat.shiftLeft_eq, Nat.shiftLeft_eq, hb_eq]; ring
    rw [hres_eq]
    by_cases hd5 : 5 ≤ d
    · rw [if_pos hd5] at hcd
      have hlow : cin + 2 * (d + 3 * cd) = (cin + 2 * d - 10) + 16 * 1 := by omega
      have hsplit : (cin + 2 * (d + 3 * cd)) + 16 * ((q + 3 * cq) <<< 1) =
          (cin + 2 * d - 10) + 16 * (1 + ((q + 3 * cq) <<< 1)) := by rw [hlow]; ring
      rw [hsplit]
      have hmod : ((cin + 2 * d - 10) + 16 * (1 + ((q + 3 * cq) <<< 1))) % 16 = cin + 2 * d - 10 := by omega
      have hdiv : ((cin + 2 * d - 10) + 16 * (1 + ((q + 3 * cq) <<< 1))) / 16 = 1 + ((q + 3 * cq) <<< 1) := by omega
      obtain ⟨ihv, ihval⟩ := bcdDouble_carry D q 1 hq le_rfl
      refine ⟨⟨by omega, by rw [hdiv]; exact ihv⟩, ?_⟩
      change _ % 16 + 10 * bcdVal (D + 1) (_ / 16) = cin + 2 * (d + 10 * bcdVal D q)
      rw [hmod, hdiv, ihval]
      omega
    · rw [if_neg hd5] at hcd
      have hmod : ((cin + 2 * (d + 3 * cd)) + 16 * ((q + 3 * cq) <<< 1)) % 16 = cin + 2 * d := by omega
      have hdiv : ((cin + 2 * (d + 3 * cd)) + 16 * ((q + 3 * cq) <<< 1)) / 16 = 0 + ((q + 3 * cq) <<< 1) := by omega
      obtain ⟨ihv, ihval⟩ := bcdDouble_carry D q 0 hq (by omega)
      refine ⟨⟨by omega, by rw [hdiv]; exact ihv⟩, ?_⟩
      change _ % 16 + 10 * bcdVal (D + 1) (_ / 16) = cin + 2 * (d + 10 * bcdVal D q)
      rw [hmod, hdiv, ihval]
      omega

-- SWAR 777 substring detector soundness
private def bcdIs7 (m1 m7 b : ℕ) : ℕ :=
  let x := b ^^^ m7
  let nz := (x ||| (x >>> 1) ||| (x >>> 2) ||| (x >>> 3)) &&& m1
  m1 ^^^ nz

private def bcdHas777 (m1 m7 b : ℕ) : Bool :=
  let s := bcdIs7 m1 m7 b
  (s &&& (s >>> 4) &&& (s >>> 8)) != 0

private lemma mul7_rep1_testBit :
    ∀ (D t : ℕ), (7 * rep1 D).testBit t = decide (t % 4 < 3 ∧ t / 4 < D)
  | 0, t => by simp [rep1_zero]
  | D + 1, t => by
    rw [rep1_succ, show 7 * (1 + 16 * rep1 D) = 7 + 16 * (7 * rep1 D) by ring,
      testBit_add_mul16 _ _ t (by omega)]
    split_ifs with ht
    · interval_cases t <;> simp [show Nat.testBit 7 0 = true by decide, show Nat.testBit 7 1 = true by decide, show Nat.testBit 7 2 = true by decide, show Nat.testBit 7 3 = false by decide]
    · rw [mul7_rep1_testBit D (t - 4)]
      have hm : (t - 4) % 4 = t % 4 := by omega
      have hd : (t - 4) / 4 < D ↔ t / 4 < D + 1 := by omega
      simp [hm, hd]

private lemma bcdIs7_testBit (D b t : ℕ) :
    (bcdIs7 (rep1 D) (7 * rep1 D) b).testBit t = true ↔
      t % 4 = 0 ∧ t / 4 < D ∧ (b / 16 ^ (t / 4)) % 16 = 7 := by
  unfold bcdIs7
  simp only [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftRight, rep1_testBit]
  by_cases hm : t % 4 = 0 ∧ t / 4 < D
  · rcases hm with ⟨hmod, hdiv⟩
    simp only [hmod, hdiv, and_self, decide_true, Bool.and_true]
    set i := t / 4
    have ht : t = 4 * i := by omega
    set d := (b / 16 ^ i) % 16
    have hd_tb : ∀ r < 4, b.testBit (r + 4 * i) = d.testBit r := by
      intro r hr
      dsimp only [d]
      rw [show r + 4 * i = 4 * i + r by omega,
        show (16 : ℕ) ^ i = 2 ^ (4 * i) by rw [pow_mul]; norm_num,
        show (16 : ℕ) = 2 ^ 4 by rfl, ← Nat.and_two_pow_sub_one_eq_mod,
        Nat.testBit_and, Nat.testBit_two_pow_sub_one, decide_eq_true hr, Bool.and_true,
        ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight]
    have h7_tb : ∀ r < 4, (7 * rep1 D).testBit (r + 4 * i) = (7 : ℕ).testBit r := by
      intro r hr
      rw [mul7_rep1_testBit]
      have hm4 : (r + 4 * i) % 4 = r := by omega
      have hd4 : (r + 4 * i) / 4 = i := by omega
      rw [hm4, hd4]
      interval_cases r <;> (simp [hdiv]; try decide)
    have hd0 : b.testBit (4 * i) = d.testBit 0 := by simpa using hd_tb 0 (by omega)
    have h70 : (7 * rep1 D).testBit (4 * i) = (7 : ℕ).testBit 0 := by simpa using h7_tb 0 (by omega)
    rw [ht, hd0, hd_tb 1 (by omega), hd_tb 2 (by omega), hd_tb 3 (by omega),
      h70, h7_tb 1 (by omega), h7_tb 2 (by omega), h7_tb 3 (by omega)]
    have hdlt : d < 16 := Nat.mod_lt _ (by omega)
    constructor
    · intro h; refine ⟨trivial, trivial, ?_⟩; interval_cases d <;> first | rfl | exact absurd h (by decide)
    · rintro ⟨_, _, hdeq⟩; rw [hdeq]; decide
  · simp only [hm, decide_false, Bool.and_false, Bool.xor_false, Bool.false_eq_true, false_iff]
    rintro ⟨h1, h2, _⟩; exact hm ⟨h1, h2⟩

private lemma digits_drop_eq :
    ∀ (d m : ℕ), 0 < m / 10 ^ d →
      (Nat.digits 10 m).drop d = Nat.digits 10 (m / 10 ^ d)
  | 0, m, _ => by simp
  | d + 1, m, hpos => by
    have hm_pos : 0 < m := by
      by_contra h0; push Not at h0
      have : m = 0 := by omega
      subst this; simp at hpos
    rw [Nat.digits_def' (by omega : 1 < 10) hm_pos, List.drop_succ_cons,
      pow_succ', ← Nat.div_div_eq_div_mul]
    rw [pow_succ', ← Nat.div_div_eq_div_mul] at hpos
    exact digits_drop_eq d (m / 10) hpos

private lemma has777_iff_div (m : ℕ) :
    [7, 7, 7] <:+: (Nat.digits 10 m).reverse ↔ ∃ i, (m / 10 ^ i) % 1000 = 777 := by
  constructor
  · rintro ⟨s, t, hst⟩
    have hrev : Nat.digits 10 m = t.reverse ++ [7, 7, 7] ++ s.reverse := by
      have := congrArg List.reverse hst
      simpa [List.reverse_append, List.append_assoc] using this.symm
    refine ⟨t.reverse.length, ?_⟩
    have hlt_dig : ∀ d ∈ t.reverse, d < 10 := fun d hd => by
      apply Nat.digits_lt_base (by omega : 1 < 10)
      rw [hrev]; simp [hd]
    have hof : m = Nat.ofDigits 10 t.reverse +
        10 ^ t.reverse.length * Nat.ofDigits 10 (7 :: 7 :: 7 :: s.reverse) := by
      have h1 := Nat.ofDigits_digits 10 m
      rw [hrev, List.append_assoc] at h1
      rw [← h1, Nat.ofDigits_append]; rfl
    have ht_lt : Nat.ofDigits 10 t.reverse < 10 ^ t.reverse.length :=
      Nat.ofDigits_lt_base_pow_length (by omega : 1 < 10) hlt_dig
    have hdiv : m / 10 ^ t.reverse.length = Nat.ofDigits 10 (7 :: 7 :: 7 :: s.reverse) := by
      rw [hof, add_comm, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt ht_lt, add_zero]
    rw [hdiv]
    simp only [Nat.ofDigits_cons]
    omega
  · rintro ⟨i, hi⟩
    set u := m / 10 ^ i with hu_def
    have hu_ge : 777 ≤ u := hi ▸ Nat.mod_le u 1000
    have hu_pos : 0 < u := by omega
    have hu1_pos : 0 < u / 10 := by omega
    have hu2_pos : 0 < u / 10 / 10 := by omega
    have hdig_u : Nat.digits 10 u = 7 :: 7 :: 7 :: Nat.digits 10 (u / 10 / 10 / 10) := by
      rw [Nat.digits_def' (by omega) hu_pos,
        Nat.digits_def' (by omega) hu1_pos,
        Nat.digits_def' (by omega) hu2_pos]
      have h0 : u % 10 = 7 := by omega
      have h1 : u / 10 % 10 = 7 := by omega
      have h2 : u / 10 / 10 % 10 = 7 := by omega
      rw [h0, h1, h2]
    have hdrop : (Nat.digits 10 m).drop i = 7 :: 7 :: 7 :: Nat.digits 10 (u / 10 / 10 / 10) := by
      rw [digits_drop_eq i m hu_pos]; exact hdig_u
    have hsplit : Nat.digits 10 m =
        (Nat.digits 10 m).take i ++ [7, 7, 7] ++ Nat.digits 10 (u / 10 / 10 / 10) := by
      have ht := List.take_append_drop i (Nat.digits 10 m)
      rw [hdrop] at ht
      simpa [List.append_assoc] using ht.symm
    refine ⟨(Nat.digits 10 (u / 10 / 10 / 10)).reverse, ((Nat.digits 10 m).take i).reverse, ?_⟩
    conv_rhs => rw [hsplit]
    simp [List.reverse_append, List.append_assoc]

private lemma bcdHas777_iff {D b : ℕ} (hv : bcdValid D b) :
    bcdHas777 (rep1 D) (7 * rep1 D) b = true ↔ [7, 7, 7] <:+: (Nat.digits 10 (bcdVal D b)).reverse := by
  rw [has777_iff_div]
  unfold bcdHas777
  simp only [bne_iff_ne]
  have hne_iff : ∀ x : ℕ, x ≠ 0 ↔ ∃ t, x.testBit t = true := fun x => by
    constructor
    · intro hx; by_contra hall; push Not at hall
      apply hx; apply Nat.eq_of_testBit_eq; intro t
      simpa using hall t
    · rintro ⟨t, ht⟩ h0; subst h0; simp at ht
  rw [hne_iff]
  constructor
  · rintro ⟨t, ht⟩
    simp only [Nat.testBit_and, Nat.testBit_shiftRight, Bool.and_eq_true, bcdIs7_testBit] at ht
    obtain ⟨⟨⟨hmod, _, hd0⟩, ⟨_, _, hd1⟩⟩, ⟨_, _, hd2⟩⟩ := ht
    refine ⟨t / 4, ?_⟩
    have h0 := bcdVal_digit (t / 4) hv
    have h1 := bcdVal_digit (t / 4 + 1) hv
    have h2 := bcdVal_digit (t / 4 + 2) hv
    rw [show (4 + t) / 4 = t / 4 + 1 by omega] at hd1
    rw [show (8 + t) / 4 = t / 4 + 2 by omega] at hd2
    rw [hd0] at h0; rw [hd1] at h1; rw [hd2] at h2
    rw [pow_succ, ← Nat.div_div_eq_div_mul] at h1
    rw [show t / 4 + 2 = t / 4 + 1 + 1 by omega, pow_succ, pow_succ,
      ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at h2
    omega
  · rintro ⟨i, hi⟩
    have h0 : (b / 16 ^ i) % 16 = 7 := by rw [← bcdVal_digit i hv]; omega
    have h1 : (b / 16 ^ (i + 1)) % 16 = 7 := by
      rw [← bcdVal_digit (i + 1) hv, pow_succ, ← Nat.div_div_eq_div_mul]; omega
    have h2 : (b / 16 ^ (i + 2)) % 16 = 7 := by
      rw [← bcdVal_digit (i + 2) hv, show i + 2 = i + 1 + 1 by omega, pow_succ, pow_succ,
        ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]; omega
    have hlt_b : b < 16 ^ D := bcdValid_lt_pow16 hv
    have hi2_lt : i + 2 < D := by
      by_contra hge; push Not at hge
      have : 16 ^ D ≤ 16 ^ (i + 2) := Nat.pow_le_pow_right (by omega) hge
      rw [Nat.div_eq_of_lt (lt_of_lt_of_le hlt_b this)] at h2; omega
    refine ⟨4 * i, ?_⟩
    simp only [Nat.testBit_and, Nat.testBit_shiftRight, Bool.and_eq_true, bcdIs7_testBit]
    refine ⟨⟨⟨by omega, by omega, by rwa [show 4 * i / 4 = i by omega]⟩,
      ⟨by omega, by omega, by rwa [show (4 + 4 * i) / 4 = i + 1 by omega]⟩⟩,
      ⟨by omega, by omega, by rwa [show (8 + 4 * i) / 4 = i + 2 by omega]⟩⟩

-- Chunk runner
private def bcdRun (m1 m3 m7 m8 lim : ℕ) : ℕ → ℕ → ℕ → Bool × ℕ × ℕ
  | 0, b, cnt => (true, cnt, b)
  | rem + 1, b, cnt =>
    let cnt' := if bcdHas777 m1 m7 b then cnt + 1 else cnt
    let c := ((b + m3) &&& m8) >>> 3
    let b' := (b + 3 * c) <<< 1
    if b' < lim then bcdRun m1 m3 m7 m8 lim rem b' cnt'
    else (false, 0, 0)

open Classical in
private lemma bcdRun_sound (D : ℕ) :
    ∀ (rem k0 b cnt : ℕ),
      bcdValid D b → bcdVal D b = 2 ^ k0 →
      let r := bcdRun (rep1 D) (3 * rep1 D) (7 * rep1 D) (8 * rep1 D) (1 <<< (4 * D)) rem b cnt
      r.1 = true →
        bcdValid D r.2.2 ∧
        bcdVal D r.2.2 = 2 ^ (k0 + rem) ∧
        Nat.count Has777 (k0 + rem) + cnt = Nat.count Has777 k0 + r.2.1
  | 0, k0, b, cnt, hv, hval, _ => ⟨hv, by simpa [bcdRun] using hval, by simp [bcdRun]⟩
  | rem + 1, k0, b, cnt, hv, hval, hc => by
    dsimp only [bcdRun] at hc ⊢
    set b' := (b + 3 * (((b + 3 * rep1 D) &&& (8 * rep1 D)) >>> 3)) <<< 1
    set cnt' := if bcdHas777 (rep1 D) (7 * rep1 D) b = true then cnt + 1 else cnt
    by_cases hlt : b' < 1 <<< (4 * D)
    · rw [if_pos hlt] at hc ⊢
      have hlt16 : b' < 16 ^ D := by rwa [← shift4_eq_pow16]
      obtain ⟨hv1, hval1⟩ := bcdDouble_carry D b 0 hv (by omega)
      simp only [zero_add] at hv1 hval1
      have hv' : bcdValid D b' := bcdValid_trim hlt16 hv1
      have hval' : bcdVal D b' = 2 ^ (k0 + 1) := by
        rw [bcdVal_trim hlt16 hv1, hval1, hval, pow_succ']
      obtain ⟨ihv, ihval, ihc⟩ := bcdRun_sound D rem (k0 + 1) b' cnt' hv' hval' hc
      have hhit : bcdHas777 (rep1 D) (7 * rep1 D) b = true ↔ Has777 k0 := by
        rw [bcdHas777_iff hv, hval]; rfl
      have hcs : Nat.count Has777 (k0 + 1) =
          Nat.count Has777 k0 + if bcdHas777 (rep1 D) (7 * rep1 D) b = true then 1 else 0 := by
        rw [Nat.count_succ, if_congr hhit.symm rfl rfl]
      refine ⟨ihv, by rwa [show k0 + 1 + rem = k0 + (rem + 1) by omega] at ihval, ?_⟩
      rw [show k0 + (rem + 1) = k0 + 1 + rem by omega]
      by_cases hb : bcdHas777 (rep1 D) (7 * rep1 D) b = true
      · have hcnt' : cnt' = cnt + 1 := if_pos hb
        rw [hcnt'] at ihc ⊢; rw [if_pos hb] at hcs; omega
      · have hcnt' : cnt' = cnt := if_neg hb
        rw [hcnt'] at ihc ⊢; rw [if_neg hb] at hcs; omega
    · rw [if_neg hlt] at hc; cases hc

private def checkBcdChunk (D steps b0 expCnt expEnd : ℕ) : Bool :=
  let m1 := rep1 D
  let r := bcdRun m1 (3 * m1) (7 * m1) (8 * m1) (1 <<< (4 * D)) steps b0 0
  r.1 && (r.2.1 == expCnt) && (r.2.2 == expEnd)

open Classical in
private lemma checkBcdChunk_sound (D steps k0 b0 expCnt expEnd : ℕ)
    (hv : bcdValid D b0) (hval : bcdVal D b0 = 2 ^ k0)
    (hc : checkBcdChunk D steps b0 expCnt expEnd = true) :
    bcdValid D expEnd ∧ bcdVal D expEnd = 2 ^ (k0 + steps) ∧
      Nat.count Has777 (k0 + steps) = Nat.count Has777 k0 + expCnt := by
  unfold checkBcdChunk at hc
  dsimp only at hc
  simp only [Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨⟨hr1, hrc⟩, hre⟩ := hc
  obtain ⟨hv', hval', hcnt⟩ := bcdRun_sound D steps k0 b0 0 hv hval hr1
  rw [hre] at hv' hval'
  rw [hrc, add_zero] at hcnt
  exact ⟨hv', hval', hcnt⟩

/-- Packed BCD of `n` (one decimal digit per 4 bits, least significant first), valid for
`n < 10 ^ 2 ^ k`: split off the low `2 ^ (k - 1)` digits and recurse. The checkpoints `cp1`-`cp16` below are
the BCD forms of `2 ^ (2135 i)`, computed in the kernel instead of being stored as literals. -/
private def bcd : ℕ → ℕ → ℕ
  | 0, n => n
  | k + 1, n => if n < 10 then n else bcd k (n / 10 ^ 2 ^ k) <<< (4 * 2 ^ k) + bcd k (n % 10 ^ 2 ^ k)
private def cp0 : ℕ := 0x1
private def cp1 : ℕ := bcd 14 (2 ^ 2135)
private def cp2 : ℕ := bcd 14 (2 ^ 4270)
private def cp3 : ℕ := bcd 14 (2 ^ 6405)
private def cp4 : ℕ := bcd 14 (2 ^ 8540)
private def cp5 : ℕ := bcd 14 (2 ^ 10675)
private def cp6 : ℕ := bcd 14 (2 ^ 12810)
private def cp7 : ℕ := bcd 14 (2 ^ 14945)
private def cp8 : ℕ := bcd 14 (2 ^ 17080)
private def cp9 : ℕ := bcd 14 (2 ^ 19215)
private def cp10 : ℕ := bcd 14 (2 ^ 21350)
private def cp11 : ℕ := bcd 14 (2 ^ 23485)
private def cp12 : ℕ := bcd 14 (2 ^ 25620)
private def cp13 : ℕ := bcd 14 (2 ^ 27755)
private def cp14 : ℕ := bcd 14 (2 ^ 29890)
private def cp15 : ℕ := bcd 14 (2 ^ 32025)
private def cp16 : ℕ := bcd 14 (2 ^ 34160)

set_option maxRecDepth 8192 in
private theorem ch0_ok : checkBcdChunk 647 2135 cp0 510 cp1 = true := by decide +kernel
set_option maxRecDepth 8192 in
private theorem ch1_ok : checkBcdChunk 1290 2135 cp1 1260 cp2 = true := by decide +kernel
set_option maxRecDepth 8192 in
private theorem ch2_ok : checkBcdChunk 1933 2135 cp2 1624 cp3 = true := by decide +kernel
set_option maxRecDepth 8192 in
private theorem ch3_ok : checkBcdChunk 2575 2135 cp3 1856 cp4 = true := by decide +kernel
set_option maxRecDepth 8192 in
private theorem ch4_ok : checkBcdChunk 3218 2135 cp4 1992 cp5 = true := by decide +kernel
set_option maxRecDepth 8192 in
private theorem ch5_ok : checkBcdChunk 3861 2135 cp5 2059 cp6 = true := by decide +kernel
set_option maxRecDepth 8192 in
private theorem ch6_ok : checkBcdChunk 4503 2135 cp6 2090 cp7 = true := by decide +kernel
set_option maxRecDepth 8192 in
private theorem ch7_ok : checkBcdChunk 5146 2135 cp7 2096 cp8 = true := by decide +kernel
set_option maxRecDepth 8192 in
private theorem ch8_ok : checkBcdChunk 5789 2135 cp8 2124 cp9 = true := by decide +kernel
set_option maxRecDepth 8192 in
private theorem ch9_ok : checkBcdChunk 6431 2135 cp9 2127 cp10 = true := by decide +kernel
set_option maxRecDepth 8192 in
private theorem ch10_ok : checkBcdChunk 7074 2135 cp10 2131 cp11 = true := by decide +kernel
set_option maxRecDepth 8192 in
private theorem ch11_ok : checkBcdChunk 7717 2135 cp11 2131 cp12 = true := by decide +kernel
set_option maxRecDepth 8192 in
private theorem ch12_ok : checkBcdChunk 8360 2135 cp12 2133 cp13 = true := by decide +kernel
set_option maxRecDepth 8192 in
private theorem ch13_ok : checkBcdChunk 9002 2135 cp13 2134 cp14 = true := by decide +kernel
set_option maxRecDepth 8192 in
private theorem ch14_ok : checkBcdChunk 9645 2135 cp14 2135 cp15 = true := by decide +kernel
set_option maxRecDepth 8192 in
private theorem ch15_ok : checkBcdChunk 10288 2135 cp15 2134 cp16 = true := by decide +kernel

set_option maxRecDepth 16384 in
open Classical in
theorem solve : Nat.count Has777 34160 = 30536 := by
  have hv0 : bcdValid 647 cp0 := bcdValid_one 646
  have hval0 : bcdVal 647 cp0 = 2 ^ 0 := bcdVal_one 646
  have hc0 : Nat.count Has777 0 = 0 := Nat.count_zero Has777
  obtain ⟨hv1_raw, hval1_raw, hc1_raw⟩ := checkBcdChunk_sound 647 2135 0 cp0 510 cp1 hv0 hval0 ch0_ok
  have hc1 : Nat.count Has777 2135 = 510 := by rw [show 2135 = 0 + 2135 by omega, hc1_raw, hc0]
  have hv1 : bcdValid 1290 cp1 := bcdValid_mono (by omega) hv1_raw
  have hval1 : bcdVal 1290 cp1 = 2 ^ 2135 := by rw [bcdVal_mono (by omega) hv1_raw, hval1_raw]
  obtain ⟨hv2_raw, hval2_raw, hc2_raw⟩ := checkBcdChunk_sound 1290 2135 2135 cp1 1260 cp2 hv1 hval1 ch1_ok
  have hc2 : Nat.count Has777 4270 = 1770 := by rw [show 4270 = 2135 + 2135 by omega, hc2_raw, hc1]
  have hv2 : bcdValid 1933 cp2 := bcdValid_mono (by omega) hv2_raw
  have hval2 : bcdVal 1933 cp2 = 2 ^ 4270 := by rw [bcdVal_mono (by omega) hv2_raw, hval2_raw]
  obtain ⟨hv3_raw, hval3_raw, hc3_raw⟩ := checkBcdChunk_sound 1933 2135 4270 cp2 1624 cp3 hv2 hval2 ch2_ok
  have hc3 : Nat.count Has777 6405 = 3394 := by rw [show 6405 = 4270 + 2135 by omega, hc3_raw, hc2]
  have hv3 : bcdValid 2575 cp3 := bcdValid_mono (by omega) hv3_raw
  have hval3 : bcdVal 2575 cp3 = 2 ^ 6405 := by rw [bcdVal_mono (by omega) hv3_raw, hval3_raw]
  obtain ⟨hv4_raw, hval4_raw, hc4_raw⟩ := checkBcdChunk_sound 2575 2135 6405 cp3 1856 cp4 hv3 hval3 ch3_ok
  have hc4 : Nat.count Has777 8540 = 5250 := by rw [show 8540 = 6405 + 2135 by omega, hc4_raw, hc3]
  have hv4 : bcdValid 3218 cp4 := bcdValid_mono (by omega) hv4_raw
  have hval4 : bcdVal 3218 cp4 = 2 ^ 8540 := by rw [bcdVal_mono (by omega) hv4_raw, hval4_raw]
  obtain ⟨hv5_raw, hval5_raw, hc5_raw⟩ := checkBcdChunk_sound 3218 2135 8540 cp4 1992 cp5 hv4 hval4 ch4_ok
  have hc5 : Nat.count Has777 10675 = 7242 := by rw [show 10675 = 8540 + 2135 by omega, hc5_raw, hc4]
  have hv5 : bcdValid 3861 cp5 := bcdValid_mono (by omega) hv5_raw
  have hval5 : bcdVal 3861 cp5 = 2 ^ 10675 := by rw [bcdVal_mono (by omega) hv5_raw, hval5_raw]
  obtain ⟨hv6_raw, hval6_raw, hc6_raw⟩ := checkBcdChunk_sound 3861 2135 10675 cp5 2059 cp6 hv5 hval5 ch5_ok
  have hc6 : Nat.count Has777 12810 = 9301 := by rw [show 12810 = 10675 + 2135 by omega, hc6_raw, hc5]
  have hv6 : bcdValid 4503 cp6 := bcdValid_mono (by omega) hv6_raw
  have hval6 : bcdVal 4503 cp6 = 2 ^ 12810 := by rw [bcdVal_mono (by omega) hv6_raw, hval6_raw]
  obtain ⟨hv7_raw, hval7_raw, hc7_raw⟩ := checkBcdChunk_sound 4503 2135 12810 cp6 2090 cp7 hv6 hval6 ch6_ok
  have hc7 : Nat.count Has777 14945 = 11391 := by rw [show 14945 = 12810 + 2135 by omega, hc7_raw, hc6]
  have hv7 : bcdValid 5146 cp7 := bcdValid_mono (by omega) hv7_raw
  have hval7 : bcdVal 5146 cp7 = 2 ^ 14945 := by rw [bcdVal_mono (by omega) hv7_raw, hval7_raw]
  obtain ⟨hv8_raw, hval8_raw, hc8_raw⟩ := checkBcdChunk_sound 5146 2135 14945 cp7 2096 cp8 hv7 hval7 ch7_ok
  have hc8 : Nat.count Has777 17080 = 13487 := by rw [show 17080 = 14945 + 2135 by omega, hc8_raw, hc7]
  have hv8 : bcdValid 5789 cp8 := bcdValid_mono (by omega) hv8_raw
  have hval8 : bcdVal 5789 cp8 = 2 ^ 17080 := by rw [bcdVal_mono (by omega) hv8_raw, hval8_raw]
  obtain ⟨hv9_raw, hval9_raw, hc9_raw⟩ := checkBcdChunk_sound 5789 2135 17080 cp8 2124 cp9 hv8 hval8 ch8_ok
  have hc9 : Nat.count Has777 19215 = 15611 := by rw [show 19215 = 17080 + 2135 by omega, hc9_raw, hc8]
  have hv9 : bcdValid 6431 cp9 := bcdValid_mono (by omega) hv9_raw
  have hval9 : bcdVal 6431 cp9 = 2 ^ 19215 := by rw [bcdVal_mono (by omega) hv9_raw, hval9_raw]
  obtain ⟨hv10_raw, hval10_raw, hc10_raw⟩ := checkBcdChunk_sound 6431 2135 19215 cp9 2127 cp10 hv9 hval9 ch9_ok
  have hc10 : Nat.count Has777 21350 = 17738 := by rw [show 21350 = 19215 + 2135 by omega, hc10_raw, hc9]
  have hv10 : bcdValid 7074 cp10 := bcdValid_mono (by omega) hv10_raw
  have hval10 : bcdVal 7074 cp10 = 2 ^ 21350 := by rw [bcdVal_mono (by omega) hv10_raw, hval10_raw]
  obtain ⟨hv11_raw, hval11_raw, hc11_raw⟩ := checkBcdChunk_sound 7074 2135 21350 cp10 2131 cp11 hv10 hval10 ch10_ok
  have hc11 : Nat.count Has777 23485 = 19869 := by rw [show 23485 = 21350 + 2135 by omega, hc11_raw, hc10]
  have hv11 : bcdValid 7717 cp11 := bcdValid_mono (by omega) hv11_raw
  have hval11 : bcdVal 7717 cp11 = 2 ^ 23485 := by rw [bcdVal_mono (by omega) hv11_raw, hval11_raw]
  obtain ⟨hv12_raw, hval12_raw, hc12_raw⟩ := checkBcdChunk_sound 7717 2135 23485 cp11 2131 cp12 hv11 hval11 ch11_ok
  have hc12 : Nat.count Has777 25620 = 22000 := by rw [show 25620 = 23485 + 2135 by omega, hc12_raw, hc11]
  have hv12 : bcdValid 8360 cp12 := bcdValid_mono (by omega) hv12_raw
  have hval12 : bcdVal 8360 cp12 = 2 ^ 25620 := by rw [bcdVal_mono (by omega) hv12_raw, hval12_raw]
  obtain ⟨hv13_raw, hval13_raw, hc13_raw⟩ := checkBcdChunk_sound 8360 2135 25620 cp12 2133 cp13 hv12 hval12 ch12_ok
  have hc13 : Nat.count Has777 27755 = 24133 := by rw [show 27755 = 25620 + 2135 by omega, hc13_raw, hc12]
  have hv13 : bcdValid 9002 cp13 := bcdValid_mono (by omega) hv13_raw
  have hval13 : bcdVal 9002 cp13 = 2 ^ 27755 := by rw [bcdVal_mono (by omega) hv13_raw, hval13_raw]
  obtain ⟨hv14_raw, hval14_raw, hc14_raw⟩ := checkBcdChunk_sound 9002 2135 27755 cp13 2134 cp14 hv13 hval13 ch13_ok
  have hc14 : Nat.count Has777 29890 = 26267 := by rw [show 29890 = 27755 + 2135 by omega, hc14_raw, hc13]
  have hv14 : bcdValid 9645 cp14 := bcdValid_mono (by omega) hv14_raw
  have hval14 : bcdVal 9645 cp14 = 2 ^ 29890 := by rw [bcdVal_mono (by omega) hv14_raw, hval14_raw]
  obtain ⟨hv15_raw, hval15_raw, hc15_raw⟩ := checkBcdChunk_sound 9645 2135 29890 cp14 2135 cp15 hv14 hval14 ch14_ok
  have hc15 : Nat.count Has777 32025 = 28402 := by rw [show 32025 = 29890 + 2135 by omega, hc15_raw, hc14]
  have hv15 : bcdValid 10288 cp15 := bcdValid_mono (by omega) hv15_raw
  have hval15 : bcdVal 10288 cp15 = 2 ^ 32025 := by rw [bcdVal_mono (by omega) hv15_raw, hval15_raw]
  obtain ⟨hv16_raw, hval16_raw, hc16_raw⟩ := checkBcdChunk_sound 10288 2135 32025 cp15 2134 cp16 hv15 hval15 ch15_ok
  have hc16 : Nat.count Has777 34160 = 30536 := by rw [show 34160 = 32025 + 2135 by omega, hc16_raw, hc15]
  exact hc16

end OMAProofA328375H1

theorem OMA.solution : OMA.R_oeis_a328375_R1.H1 := OMAProofA328375H1.solve
