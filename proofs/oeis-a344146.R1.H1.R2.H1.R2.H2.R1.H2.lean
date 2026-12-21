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

def E : ℕ := 0x52090463c420d08d4461cf14e3c92940431892900462413d30843c320d08518720c1093422510c450931308528530f0c418120b14724210c0c43473110492d04d408948c5d904b34628d1cf4031131092c634f28b34c3d218d40110f08318724e0cd40230e0892852d011864824d1ca30b35908a5441870851824550842c330e04524d3911cd4842cf1ca3820c428d4cd5160cb4831890451c418b0484821511461c518d34f40620d0525c41cb0851945561463021d00c53841892504c424c04634214604418328f08728139108558621224b34318814930214a0d254214f0ce44134f0441882cf30f48141418d50628d1955c63940cd40219024e5916de1461c934f0c928724a10934424f08344518d10c3c23d11466431d608328e3d130d4c939145564a30d08320114e08518838f0851831061914c10c708318238f08e3c72d40472093163d24c41c90924c13521493c311404228224a04220724f18e4c628b0424c218828b38210a04d3c63d614a2c310808534838f

def row (n : ℕ) : (ℕ × ℕ × ℕ) × List (ℕ × ℕ × ℕ × ℕ) :=
  let w := E >>> (18 * (n - 1725)) % 2 ^ 18
  ((w % 64, w / 64 % 64, w / 4096), frs n (w % 64) (w / 64 % 64) (w / 4096) 0 2
    (n.primeFactorsList.reverse.dedup.map (n / ·)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem solve : OMA.R_oeis_a344146_R1_H1_R2_H1_R2_H2_R1.H2 := by
  intro n h₁ h₂ h₃ h₄
  refine verifyChunk_sound (start := n) (rows := [row n]) ?_ n le_rfl (by simp) h₃ h₄
  interval_cases n <;> decide +kernel

end A344146g

theorem OMA.solution : OMA.R_oeis_a344146_R1_H1_R2_H1_R2_H2_R1.H2 := A344146g.solve
