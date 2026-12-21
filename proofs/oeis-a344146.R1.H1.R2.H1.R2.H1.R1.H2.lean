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

def E : ℕ := 0xc41c318c2094c51ca2ce3c84120c83c824d0c92851c824b34218b0421410ca1473c10c61cd38424e0422c518f10538124a04720a30d08944314b0873c20c608520624d2d14c61ca04340114820a3c21050873421cc04628518c18a34214c0cf5420cc0441c320904524630d10e4c11490464c320e1cc3810850493c120a14a3011090c63c10cc0424462090422441ca04210210b2114c10c80c414220c1c928320d0831410c50c41452ce0852c318c0482c230f1894c120a34f44324a1cc3c210a04220c3500420c21080c960310a0861c518c1872011880432420c618a44110d1c824418d24b3810860872c428b0852432141c930210f0441862541483c824e0c930828d10934624a1051831871882c21ca1c940118728c3420c80841451893545472d124b3043910473c118b0472841470c63c414930d3c21c914658119004224424a04310310b0832831c91463473d00c430d3901461c62091893851c928c34728c20b3031880421093120451c11881c93c110e10720228c08b34224f0873011c82505061cd1472853d20853092cf0c51c420c1892c620b18738110c0c428620a2924c41872093411c81083cc4110452c520b1473c314920930414620a2c120c1073010c704334110c0841c61cb14c44214918d38110618a5420c60461c21490441843d11ca4031460ca4c41cd0c51c11ca10520528d18740324b0442c33510c518720a24a38728b1c83041460452c218e0483051880892851ce1073020c808534620b1ca4410c404220728c0462c228b1062c31890504422cf0c730725004b34520d0882c728c0442810ca08644828c1882410c80833831871492821c81c928224e24d3c11c90472441890c61c428c0442411070483411090c72411060462410850ca4431870ca30524a1893411ca08324241110928320a0d04c620f1ce3c41871ce40620a1462063d10853861c91114c41c82535841c90c518939004c3c10831462c20c91493811871ca38128c0c728520d0ca3410cb20d3811871053c418a1073051c804b34130d044303209

def row (n : ℕ) : (ℕ × ℕ × ℕ) × List (ℕ × ℕ × ℕ × ℕ) :=
  let w := E >>> (18 * (n - 741)) % 2 ^ 18
  ((w % 64, w / 64 % 64, w / 4096), frs n (w % 64) (w / 64 % 64) (w / 4096) 0 2
    (n.primeFactorsList.reverse.dedup.map (n / ·)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem solve : OMA.R_oeis_a344146_R1_H1_R2_H1_R2_H1_R1.H2 := by
  intro n h₁ h₂ h₃ h₄
  refine verifyChunk_sound (start := n) (rows := [row n]) ?_ n le_rfl (by simp) h₃ h₄
  interval_cases n <;> decide +kernel

end A344146g

theorem OMA.solution : OMA.R_oeis_a344146_R1_H1_R2_H1_R2_H1_R1.H2 := A344146g.solve
