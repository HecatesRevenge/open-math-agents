import OMAReductions.R_oeis_a344146_R1_H1_R2_H4_R2_H1_R1

/-! The pentanomial exponents `(a, b, c)` of the earlier proof of this step (PR #172073, PR #214144) are kept, 18 bits
per degree in `E`. The Frobenius checkpoints and Bézout coefficients are no longer listed but computed
by the kernel: `it` squares (bit interleaving `spr`, then two folds `fd` modulo the pentanomial) and `eu`
runs the extended Euclidean algorithm. The imported checker `verifyChunk` checks every degree as before,
one degree per kernel check. -/

namespace A344146g

open OMAPentanomialCertificate

def Bm (j : ℕ) : ℕ := (2 ^ 2 ^ j - 1) * (2 ^ 16384 - 1) / (2 ^ 2 ^ (j + 1) - 1)

def spr : ℕ → ℕ → ℕ
  | 0, x => x
  | j + 1, x => spr j (Nat.land (Nat.lor x (Nat.shiftLeft x (Nat.pow 2 j))) (Bm j))

def fd (n a b c x : ℕ) : ℕ := Nat.xor (Nat.mod x (Nat.pow 2 n)) (Nat.xor (Nat.shiftRight x n)
  (Nat.xor (Nat.shiftLeft (Nat.shiftRight x n) a) (Nat.xor (Nat.shiftLeft (Nat.shiftRight x n) b)
    (Nat.shiftLeft (Nat.shiftRight x n) c))))

def it (n a b c : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | f + 1, x => bif Nat.beq x 0 then 0 else it n a b c f (fd n a b c (fd n a b c (spr 13 x)))

def dg (x : ℕ) : ℕ → ℕ
  | 0 => 0
  | d + 1 => bif Nat.ble (Nat.pow 2 d) x then d else dg x d

def eu : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, _, _, s, t, _, _, _, _ => (s, t)
  | f + 1, r, d, s, t, r', d', s', t' =>
    bif Nat.beq r' 1 || Nat.beq s t then (s', t') else
    bif Nat.blt (dg (Nat.xor r (Nat.shiftLeft r' (Nat.sub d d'))) d) d' then
      eu f r' d' s' t' (Nat.xor r (Nat.shiftLeft r' (Nat.sub d d'))) (dg (Nat.xor r (Nat.shiftLeft r' (Nat.sub d d'))) d)
        (Nat.xor s (Nat.shiftLeft s' (Nat.sub d d'))) (Nat.xor t (Nat.shiftLeft t' (Nat.sub d d')))
    else eu f (Nat.xor r (Nat.shiftLeft r' (Nat.sub d d'))) (dg (Nat.xor r (Nat.shiftLeft r' (Nat.sub d d'))) d)
        (Nat.xor s (Nat.shiftLeft s' (Nat.sub d d'))) (Nat.xor t (Nat.shiftLeft t' (Nat.sub d d'))) r' d' s' t'

def frs (n a b c : ℕ) : ℕ → ℕ → List ℕ → List (ℕ × ℕ × ℕ × ℕ)
  | _, _, [] => []
  | k, y, j :: l =>
    (j, it n a b c (j - k) y, (eu (4 * n + 8) (2 ^ n ^^^ 2 ^ a ^^^ 2 ^ b ^^^ 2 ^ c ^^^ 1) n 0 1
      (Nat.xor (it n a b c (j - k) y) 2) (dg (Nat.xor (it n a b c (j - k) y) 2) n) 1 0).1,
      (eu (4 * n + 8) (2 ^ n ^^^ 2 ^ a ^^^ 2 ^ b ^^^ 2 ^ c ^^^ 1) n 0 1
      (Nat.xor (it n a b c (j - k) y) 2) (dg (Nat.xor (it n a b c (j - k) y) 2) n) 1 0).2) ::
      frs n a b c j (it n a b c (j - k) y) l

def E : ℕ := 0xa3531ce6452181093022cc10730620b14f44518a1cb64b4541473c110f5166411484525c535e24d5d05191886482d03d36073110c51c14125d99c108f14b38b4150ce4c31883d25ca4d804330218e24d50414e0cd38424e0c93473d318930114705460118708938521b0485cd4d71ca44834e21394121624c3c31d22d24cd49636398220e08d48108830e3c21c81075c8353

def row (n : ℕ) : (ℕ × ℕ × ℕ) × List (ℕ × ℕ × ℕ × ℕ) :=
  let w := E >>> (18 * (n - 4481)) % 2 ^ 18
  ((w % 64, w / 64 % 64, w / 4096), frs n (w % 64) (w / 64 % 64) (w / 4096) 0 2
    (n.primeFactorsList.reverse.dedup.map (n / ·)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem solve : OMA.R_oeis_a344146_R1_H1_R2_H4_R2_H1_R1.H3 := by
  intro n h₁ h₂ h₃ h₄
  refine verifyChunk_sound (start := n) (rows := [row n]) ?_ n le_rfl (by simp) h₃ h₄
  interval_cases n <;> decide +kernel

end A344146g

theorem OMA.solution : OMA.R_oeis_a344146_R1_H1_R2_H4_R2_H1_R1.H3 := A344146g.solve
