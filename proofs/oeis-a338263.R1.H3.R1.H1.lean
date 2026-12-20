import OMAReductions.R_oeis_a338263_R1_H3_R1
import Mathlib

/-! For `m ≡ 7 (mod 8)`, `m ≤ 1000`, the base-22 digit `N / 22 ^ i % 22` (with `i = 125 j + m / 8` for the
`j`-th pair) is a `w` for which the kernel finds `x, y < 32` with `m - 2 w² - x² - y²` and `w (a x + b y)` squares,
read off the bitmask `Q` of squares. The witness for `4 m` is twice the witness for `m`. -/

namespace A338263s

def N : ℕ := 819274413683947500848941213099501184838239496995170763080532002038873237543506890838571091897237447127491165925132375393498178862523391245462624359092645012473340588120983567015632411370227634161326902230114226844728706366954967829980732316026947772883090825170098596012153348873935137791686825067395567497636557957091525536298440454265420359422965531695783476513964447159961359195780793400730487760949221804701990945251132278179884955013853492597238911956194240152591179181342212070343293415824304456437604743070810455646803339075074968255000864828608213507717781549634997090488947547028541460416991344695528234437872570826467490717920350908539990699274409375375446633953446595076390891578721728920913011114975955158087625680209493406506946852666893463162499392651442421574392455467785754725013071295149615443721004459996106121198410778047680493224374528560005178618303865735429362713076619771917299587057333593017746679848692740505790973169297297687875213523290836456769745767381214039177842708477750227726422573996486739420200481282496752630633433592093719794321829701995900675666454296193812604190056089027004470954285528025522663169089999979975069988792004525772176048109338180785095957878993976553966283356698424473729608297151043589177776645902417322889819115396446879574882619096619265725309775004618289057990329857271970182747560141524486971908917418553704086301991548674396322655073110337013734321375171428422265198694221434460038163932369866969192275746495211327265968963011580856633874254193145026707739669959113382937025679009132583429184394804462698722884981612082797953451774537470589125689385591752007496289779950352601317078053184156198557725777766036050889347

def Q : ℕ := (List.range 200).foldr (fun k q => 2 ^ (k * k) ||| q) 0

theorem Q_sq {v : ℕ} : ∀ l : List ℕ, (l.foldr (fun k q => 2 ^ (k * k) ||| q) 0).testBit v = true → ∃ k, v = k * k
  | [] => by simp
  | k :: l => by
    simp only [List.foldr_cons, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq]
    rintro (h | h)
    · exact ⟨k, h.symm⟩
    · exact Q_sq l h

def ok (a b m w : ℕ) : Bool := (List.range 32).any fun x => (List.range 32).any fun y =>
  decide (2 * w ^ 2 + x ^ 2 + y ^ 2 ≤ m) && Q.testBit (m - 2 * w ^ 2 - x ^ 2 - y ^ 2) && Q.testBit (w * (a * x + b * y))

def chk (a b o : ℕ) : Bool := (List.range 125).all fun k => ok a b (8 * k + 7) (N / 22 ^ (o + k) % 22)

theorem chk_sound {a b o : ℕ} (h : chk a b o = true) : ∀ m, m ≤ 1000 → m % 8 = 7 → ∀ t ∈ ({m, 4 * m} : Finset ℕ),
    ∃ w x y z : ℕ, t = 2 * w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 ∧ IsSquare (w * (a * x + b * y)) := by
  intro m hm h7 t ht
  simp only [chk, List.all_eq_true, List.mem_range] at h
  have h1 := h (m / 8) (by omega)
  rw [show 8 * (m / 8) + 7 = m by omega] at h1
  simp only [ok, List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at h1
  obtain ⟨x, -, y, -, ⟨hle, hz⟩, hs⟩ := h1
  obtain ⟨z, hz⟩ := Q_sq _ hz
  obtain ⟨s, hs⟩ := Q_sq _ hs
  set w := N / 22 ^ (o + m / 8) % 22
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl | rfl
  · exact ⟨w, x, y, z, by rw [sq z]; omega, s, hs⟩
  · refine ⟨2 * w, 2 * x, 2 * y, 2 * z, ?_, 2 * s, ?_⟩
    · have : m = 2 * w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 := by rw [sq z]; omega
      rw [this]; ring
    · rw [show 2 * w * (a * (2 * x) + b * (2 * y)) = 4 * (w * (a * x + b * y)) by ring, hs]; ring

set_option maxRecDepth 100000 in
theorem hT : (chk 1 2 0 && chk 1 3 125 && chk 2 4 250 && chk 2 5 375 && chk 2 8 500) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem hU : (chk 2 24 625 && chk 6 8 750 && chk 6 32 875 && chk 9 12 1000 && chk 18 24 1125) = true := by
  decide +kernel

end A338263s

open A338263s in
theorem OMA.solution : OMA.R_oeis_a338263_R1_H3_R1.H1 := by
  intro ab hab
  have h := hT
  have h' := hU
  simp only [Bool.and_eq_true] at h h'
  obtain ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩ := h
  obtain ⟨⟨⟨⟨h5, h6⟩, h7⟩, h8⟩, h9⟩ := h'
  simp only [OMA.S_oeis_a338263.pairs, Finset.mem_insert, Finset.mem_singleton] at hab
  intro m h7m hm
  rcases hab with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [chk_sound h0 m hm h7m, chk_sound h1 m hm h7m, chk_sound h2 m hm h7m, chk_sound h3 m hm h7m,
    chk_sound h4 m hm h7m, chk_sound h5 m hm h7m, chk_sound h6 m hm h7m, chk_sound h7 m hm h7m,
    chk_sound h8 m hm h7m, chk_sound h9 m hm h7m]
