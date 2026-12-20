import OMAReductions.R_oeis_a273616_R1_H2_R1
import Mathlib

/-! The hex digit `N / 16 ^ i % 16` picks `z` from `Z` for the `i`-th case (`i = 250 j + 2 (m / 8) + s`, `s = 0` for `m`
and `1` for `4 m`, `j` the pair). The kernel then finds `x, y` with `t - z² - x² - y²` a square (bitmask `Q`) and
`(a x² + b y²) z` a square (Newton's method `sr`). -/

namespace A273616s

def N : ℕ := 24903297554814922058671753201736412161540353787145896408552807229366244238604332121766896997120101878762799533561469090437196932558608368060065688905839583428165059273493519214329817645941392412390677343469274914513653336445691699358047300168886900002259982090043891545686494199430621260617382808161617699823181271150590038969708623675728838650242732373377005761213431946534936986191653823120265616165786402381346111726384712712117384784730835761815835663074667564782642188855471993770830198968547052009078808597012932767813853826205044408939832803225464260839924008049327502363839198584741477802606053962953087457590878328921484041591105634200501528163307017548211669948900642772735758789817581646170854501232550008691202962675893702332396700397186934202429816482786767240090455479342406040153334088199984793052286510585554383332467757848453127210023765491156892664856693819032619270384248253620256023436726164733101271441861047570113651767152683540074958357590095039366382181027100284253705044079421664052643634104726614833011087266510277037599918398930043336907416646778171131691745098886378586189284564383712002147472766747421641399805156872164864647344524517487845438289292766659819783712091859375306569975697330316321915724096695576760912283473179012785318291081489144542593445560550934982675780917507913671891701574195208116053928229393613302605806272022242466533924996695230711868747406414565855984593722920797773349539895110970821448994427007464013860191717436353452076141880665451131868663525376

def Z : List ℕ := [1, 2, 3, 4, 5, 9, 10, 12, 13, 14, 15, 18, 25, 27, 33, 36]

def Q : ℕ := (List.range 64).foldr (fun k q => 2 ^ (k * k) ||| q) 0

theorem Q_sq {v : ℕ} : ∀ l : List ℕ, (l.foldr (fun k q => 2 ^ (k * k) ||| q) 0).testBit v = true → ∃ k, v = k * k
  | [] => by simp
  | k :: l => by
    simp only [List.foldr_cons, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq]
    rintro (h | h)
    · exact ⟨k, h.symm⟩
    · exact Q_sq l h

def nw (n : ℕ) : ℕ → ℕ → ℕ
  | 0, g => g
  | k + 1, g => nw n k ((g + n / g) / 2)

def sr (v : ℕ) : ℕ := nw v 8 (2 ^ (v.log2 / 2 + 1))

def ok (a b t z R : ℕ) : Bool := (List.range R).any fun x => (List.range R).any fun y =>
  decide (z ^ 2 + x ^ 2 + y ^ 2 ≤ t) && Q.testBit (t - z ^ 2 - x ^ 2 - y ^ 2) &&
    sr ((a * x ^ 2 + b * y ^ 2) * z) * sr ((a * x ^ 2 + b * y ^ 2) * z) == (a * x ^ 2 + b * y ^ 2) * z

theorem ok_sound {a b t z R : ℕ} (h : ok a b t z R = true) :
    ∃ x y z w : ℕ, t = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare ((a * x ^ 2 + b * y ^ 2) * z) := by
  simp only [ok, List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨x, -, y, -, ⟨hle, hw⟩, hs⟩ := h
  obtain ⟨w, hw⟩ := Q_sq _ hw
  exact ⟨x, y, z, w, by rw [sq w]; omega, _, hs.symm⟩

def chk (a b o : ℕ) : Bool := (List.range 125).all fun k =>
  ok a b (8 * k + 7) (Z.getD (N / 16 ^ (o + 2 * k) % 16) 0) 32 &&
    ok a b (4 * (8 * k + 7)) (Z.getD (N / 16 ^ (o + 2 * k + 1) % 16) 0) 64

theorem chk_sound {a b o : ℕ} (h : chk a b o = true) : ∀ m : ℕ, m % 8 = 7 → m ≤ 1000 →
    (∃ x y z w : ℕ, m = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare ((a * x ^ 2 + b * y ^ 2) * z)) ∧
    (∃ x y z w : ℕ, 4 * m = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare ((a * x ^ 2 + b * y ^ 2) * z)) := by
  intro m h7 hm
  simp only [chk, List.all_eq_true, List.mem_range, Bool.and_eq_true] at h
  have h1 := h (m / 8) (by omega)
  rw [show 8 * (m / 8) + 7 = m by omega] at h1
  exact ⟨ok_sound h1.1, ok_sound h1.2⟩

set_option maxRecDepth 100000 in
theorem h0 : chk 3 13 0 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h1 : chk 5 11 250 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h2 : chk 15 57 500 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h3 : chk 15 165 750 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h4 : chk 138 150 1000 = true := by decide +kernel

end A273616s

open A273616s in
theorem OMA.solution : OMA.R_oeis_a273616_R1_H2_R1.H1 := by
  intro p hp
  simp only [OMA.S_oeis_a273616.pairs, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  exacts [chk_sound h0, chk_sound h1, chk_sound h2, chk_sound h3, chk_sound h4]
