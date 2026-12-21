import OMAReductions.R_oeis_a344146_R1_H1_R2_H1_R2_H2_R1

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

def E : ℕ := 0x4744335225150418828e4431cc24e4482cd0453463511061c314614c3c210508444328d10c3cc3951914c21880cb3820c515660d45620944728c1082c928b0c63c930e08521149714d38115014b40310c1883cb34f2ce4ca3580c428234e1c83c220c0862c110920944210814c3821cf20b3ca2cc0c414729808518a4550c948d45210c3c53111894442141cd54929104448129114644518828f4c939614940320c2094483521c844124b04d48e41404540530e04948a3d41892841d10451c111020d4411900c840928f0421020ca0cf4461ca1c940210a0936411920452c318c14b34224c28e3ca30d0c824119104518114a0c434828b0c63cb51e0462c73520c52cc35304d3c82cf08e3c418720c4412ce04228318c04b38214a0c73420ce14b44109204728109014730528f1c83432101cd48728f1492c31cb35354230e35460210a0c72051871894054540895014111482493120882432911061c10871ca5431c804318228d10728724c0872810cc0852031c80c624324e14944520a04738624b08c4c83140c83c211104348214c1482853d20472c120e08e3c108424b386311

def row (n : ℕ) : (ℕ × ℕ × ℕ) × List (ℕ × ℕ × ℕ × ℕ) :=
  let w := E >>> (18 * (n - 1539)) % 2 ^ 18
  ((w % 64, w / 64 % 64, w / 4096), frs n (w % 64) (w / 64 % 64) (w / 4096) 0 2
    (n.primeFactorsList.reverse.dedup.map (n / ·)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem solve : OMA.R_oeis_a344146_R1_H1_R2_H1_R2_H2_R1.H1 := by
  intro n h₁ h₂ h₃ h₄
  refine verifyChunk_sound (start := n) (rows := [row n]) ?_ n le_rfl (by simp) h₃ h₄
  interval_cases n <;> decide +kernel

end A344146g

theorem OMA.solution : OMA.R_oeis_a344146_R1_H1_R2_H1_R2_H2_R1.H1 := A344146g.solve
