import OMAReductions.R_oeis_a344146_R1_H1_R2_H1_R2_H1_R1

/-! The pentanomial exponents `(a, b, c)` of the earlier proof of this step (@MatEE404) are kept, 18 bits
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

def E : ℕ := 0xcb54218a08930324c0453024110c828130d0c93041c914b30330d0c620210c1882c621208e3c930e0cb3420c81082c930e1c82cf4153d150831004634128b0893852ce0c63ca35208e3c114a08824624e04a3042090c42812101905c11871893c124a14728324c1915852cc1473032101d044a2d220a2c128b10d3c62101c940628d14f4082910423021491ca3472cc0831431ca0841c11070c83c620b1062472ce09e7c720910a4c928b04524528d28d3c33510c53c534f14a2c118d1ce4013d028d3c518d1474410c904a30418a1072c824d18b38318b08a6442cf04a38218f18720a3502515042d11c930118805048938f10928628c28e4442092596c41cd1052421490872011ce14724310c18a2c118f28c3410841463421080843451cc1893c21d01492822092cf44518d30e3c224a1c82411871464810c810d38420d1462820cc08314528b0cb3c62d10c418620f04a2c10cb0c92c42cc0892853910853c114624b30420d08730724d1c928118824c44128b2d04822cd08b3c528e0442031c820c34118d04224230e0833ca34f04434345418b5c31870c94083101c92c10871893031cc1072c530d0c41c531108424210914824418b04418118a0ca2c51880431c20c935154320f1072031ce04d40524c18934214b14724428c0841433d218a4c524c1883c41871893c33910c720a2d70cb40128f18954418d0ca2c41c91051812501cf4832cd18f6021050c414118714b30528c0422012102955831c810928210a0841421d018b3823901893c539104418724a0c620538f

def row (n : ℕ) : (ℕ × ℕ × ℕ) × List (ℕ × ℕ × ℕ × ℕ) :=
  let w := E >>> (18 * (n - 1075)) % 2 ^ 18
  ((w % 64, w / 64 % 64, w / 4096), frs n (w % 64) (w / 64 % 64) (w / 4096) 0 2
    (n.primeFactorsList.reverse.dedup.map (n / ·)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem solve : OMA.R_oeis_a344146_R1_H1_R2_H1_R2_H1_R1.H3 := by
  intro n h₁ h₂ h₃ h₄
  refine verifyChunk_sound (start := n) (rows := [row n]) ?_ n le_rfl (by simp) h₃ h₄
  interval_cases n <;> decide +kernel

end A344146g

theorem OMA.solution : OMA.R_oeis_a344146_R1_H1_R2_H1_R2_H1_R1.H3 := A344146g.solve
