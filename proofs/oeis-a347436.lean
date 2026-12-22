import OMAStatements.S_oeis_a347436

-- Problem: oeis-a347436
-- Upstream: formal-conjectures :0 (declaration OMA.S_oeis_a347436.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Shortened: the witness rows are now generated from bit masks of primes instead of being stored.
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib.NumberTheory.Bertrand

namespace A347436
open Finset OMA.S_oeis_a347436

def splits (k : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  ((Icc 0 k ×ˢ Icc 0 k ×ˢ Icc 0 k).filter fun t =>
    t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2 ∧ t.1.Prime ∧ t.2.1.Prime ∧ t.2.2.Prime ∧
    t.1 + t.2.1 + t.2.2 = k)

theorem mem_splits (k p q r : ℕ) : (p,q,r) ∈ splits k ↔
    p ≤ q ∧ q ≤ r ∧ p.Prime ∧ q.Prime ∧ r.Prime ∧ p+q+r=k := by
  simp only [splits, mem_filter, mem_product, mem_Icc, Nat.zero_le, true_and]
  constructor
  · exact And.right
  · intro H
    exact ⟨⟨by omega, by omega, by omega⟩, H⟩

theorem countDiff (a b : ℕ) (hab : a ≤ b) :
    (Nat.primeCounting b : ℤ) - Nat.primeCounting a =
    ((Ioc a b).filter Nat.Prime).card := by
  have he : (Ioc a b).filter Nat.Prime = b.primesLE \ a.primesLE := by
    ext r
    simp only [mem_filter, mem_Ioc, mem_sdiff, Nat.mem_primesLE]
    by_cases hp : r.Prime <;> simp [hp] <;> omega
  rw [he, card_sdiff_of_subset (Nat.primesLE_mono hab)]
  simp only [Nat.primesLE_card_eq_primeCounting]
  have := Nat.monotone_primeCounting hab
  omega

theorem windowToSplits (g : Goldbach) (k : ℕ) (hk : Odd k) :
    ((Ioc ((k-1)/2) (k-4)).filter Nat.Prime).card ≤ r3 k := by
  change _ ≤ (splits k).card
  refine (card_le_card (t := (splits k).image (fun t => t.2.2)) ?_).trans card_image_le
  intro r hr
  obtain ⟨hr',hrp⟩ := mem_filter.mp hr
  obtain ⟨hrlo,hrhi⟩ := mem_Ioc.mp hr'
  have hr2 := hrp.two_le
  obtain ⟨j,hj⟩ := hk
  have hodd := hrp.odd_of_ne_two (by omega)
  obtain ⟨i,hi⟩ := hodd
  have hev : Even (k-r) := ⟨j-i, by omega⟩
  obtain ⟨u,v,hu,hv,hs⟩ := g (k-r) (by omega) hev
  rcases le_total u v with huv | hvu
  · refine mem_image.mpr ⟨(u,v,r), (mem_splits ..).mpr ⟨huv, by omega, hu, hv, hrp, by omega⟩, rfl⟩
  · refine mem_image.mpr ⟨(v,u,r), (mem_splits ..).mpr ⟨hvu, by omega, hv, hu, hrp, by omega⟩, rfl⟩

theorem goldbachBound (g : Goldbach) (k : ℕ) (hk : Odd k) :
    (Nat.primeCounting (k-4) : ℤ) - Nat.primeCounting ((k-1)/2) ≤ r3 k := by
  by_cases h : (k-1)/2 ≤ k-4
  · rw [countDiff _ _ h]
    exact_mod_cast windowToSplits g k hk
  · have := Nat.monotone_primeCounting (show k-4 ≤ (k-1)/2 by omega)
    omega

def wheel₁ : ℕ := 200560490130
def wheel₂ : ℕ := 9924106145725786023631372170109887991715323868829308786539119122200536936867758105993993158248693643601604928609447280859006275202556580844819910546254193525787110200140425852184294378209762748922036200375381502397619094168173925680272852113977043974462787326018446956329904251794928088824298784530

def screened (x : ℕ) : Bool :=
  (x < 1369 && x.gcd wheel₁ == 1) || x.gcd wheel₂ == 1

def wcount : ℕ → ℕ → ℕ → ℕ
  | 0, lo, w => if w = 0 then 0 else (screened lo).toNat
  | d+1, lo, w => if w ≤ 2^d then wcount d lo w
    else wcount d lo (2^d) + wcount d (lo + 2^d) (w - 2^d)

theorem prime_of_screen {x b m : ℕ} (hx : 2 ≤ x) (hxb : x < b^2)
    (hbase : ∀ d, 2 ≤ d → d < b → d.gcd m ≠ 1) (hc : x.gcd m = 1) : x.Prime := by
  by_contra hn
  have hp := Nat.minFac_prime (show x ≠ 1 by omega)
  have hsq := Nat.minFac_sq_le_self (by omega : 0 < x) hn
  have hl : x.minFac < b := by
    by_contra! h
    have := Nat.pow_le_pow_left h 2
    omega
  have hd : (x.minFac.gcd m) ∣ x.gcd m :=
    Nat.dvd_gcd ((Nat.gcd_dvd_left ..).trans (Nat.minFac_dvd x)) (Nat.gcd_dvd_right ..)
  rw [hc, Nat.dvd_one] at hd
  exact hbase _ hp.two_le hl hd

def covers (m b : ℕ) : Bool :=
  (List.range b).all fun d => d < 2 || d.gcd m != 1

theorem covers_spec {m b : ℕ} (h : covers m b = true) {d : ℕ} (hd : 2 ≤ d) (hb : d < b) :
    d.gcd m ≠ 1 := by
  have hv := List.all_eq_true.mp h d (List.mem_range.mpr hb)
  simpa [show ¬d < 2 by omega] using hv

theorem coversSmall : covers wheel₁ 37 = true := by decide +kernel
theorem coversLarge : covers wheel₂ 727 = true := by decide +kernel

theorem screened_prime {x : ℕ} (hx : 2 ≤ x) (h₁ : x < 528529) (h : screened x = true) :
    x.Prime := by
  simp only [screened, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨hl,hc⟩ | hc
  · exact prime_of_screen (b := 37) hx hl (fun _ => covers_spec coversSmall) hc
  · exact prime_of_screen (b := 727) hx h₁ (fun _ => covers_spec coversLarge) hc

def marked (a b : ℕ) := (Ico a b).filter fun x => screened x = true

theorem splitMarked (a b c : ℕ) (hab : a ≤ b) (hbc : b ≤ c) :
    (marked a b).card + (marked b c).card = (marked a c).card := by
  have he : marked a b ∪ marked b c = marked a c := by
    ext x
    simp only [marked, mem_union, mem_filter, mem_Ico]
    by_cases hv : screened x = true <;> simp [hv] <;> omega
  have hd : Disjoint (marked a b) (marked b c) := by
    apply disjoint_left.mpr
    intro x hx hy
    simp only [marked, mem_filter, mem_Ico] at hx hy
    omega
  rw [← card_union_of_disjoint hd, he]

theorem wcount_spec (d lo w : ℕ) (hw : w ≤ 2^d) :
    wcount d lo w = (marked lo (lo+w)).card := by
  induction d generalizing lo w with
  | zero =>
    have h : w = 0 ∨ w = 1 := by norm_num at hw; omega
    rcases h with rfl | rfl
    · simp [wcount, marked]
    · cases h : screened lo <;> simp [wcount, marked, h, Nat.Ico_succ_singleton, Finset.filter_singleton]
  | succ d ih =>
    rw [wcount]
    split
    · exact ih _ _ (by assumption)
    · rename_i hn
      rw [pow_succ] at hw
      have h₁ : 2^d ≤ w := by omega
      have h₂ : w-2^d ≤ 2^d := by omega
      rw [ih _ _ le_rfl, ih _ _ h₂, show lo + 2^d + (w-2^d) = lo+w by omega]
      exact splitMarked _ _ _ (by omega) (by omega)

theorem rowBound {a b h t n : ℕ} (han : a ≤ n) (hnb : n < b) (hb : 2 ≤ b)
    (hh : h ≤ 2*a-3) (hmax : h < 528529) (hbh : b ≤ h+1)
    (hw : h+1-b ≤ 2^16) (ht : decide (t ≤ wcount 16 b (h+1-b)) = true) :
    t ≤ ((Ioc n (2*n-3)).filter Nat.Prime).card := by
  have hc := of_decide_eq_true ht
  rw [wcount_spec _ _ _ hw] at hc
  apply hc.trans (card_le_card ?_)
  intro x hx
  obtain ⟨hi,hp⟩ := mem_filter.mp hx
  obtain ⟨hl,hr⟩ := mem_Ico.mp hi
  exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, by omega⟩, screened_prime (by omega) (by omega) hp⟩

set_option maxHeartbeats 0 in
theorem windowCert1 : decide (73 ≤ wcount 16 509 (1009+1-509)) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem windowCert2 : decide (73 ≤ wcount 16 521 (1013+1-521)) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem windowCert3 : decide (73 ≤ wcount 16 563 (1039+1-563)) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem windowCert4 : decide (73 ≤ wcount 16 641 (1123+1-641)) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem windowCert5 : decide (73 ≤ wcount 16 761 (1279+1-761)) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem windowCert6 : decide (73 ≤ wcount 16 997 (1511+1-997)) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem windowCert7 : decide (73 ≤ wcount 16 1439 (1987+1-1439)) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem windowCert8 : decide (73 ≤ wcount 16 2311 (2861+1-2311)) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem windowCert9 : decide (73 ≤ wcount 16 4001 (4603+1-4001)) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem windowCert10 : decide (73 ≤ wcount 16 7333 (7993+1-7333)) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem windowCert11 : decide (73 ≤ wcount 16 13913 (14657+1-13913)) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem windowCert12 : decide (73 ≤ wcount 16 27061 (27823+1-27061)) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem windowCert13 : decide (73 ≤ wcount 16 50000 (50833+1-50000)) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem windowCert14 : decide (4292 ≤ wcount 16 51817 (99991+1-51817)) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem windowCert15 : decide (4292 ≤ wcount 16 55219 (103619+1-55219)) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem windowCert16 : decide (4292 ≤ wcount 16 61543 (110431+1-61543)) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem windowCert17 : decide (4292 ≤ wcount 16 73721 (123083+1-73721)) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem windowCert18 : decide (4292 ≤ wcount 16 97003 (147419+1-97003)) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem windowCert19 : decide (4292 ≤ wcount 16 142271 (194003+1-142271)) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem windowCert20 : decide (4292 ≤ wcount 16 230861 (284539+1-230861)) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem windowCert21 : decide (4292 ≤ wcount 16 262144 (316219+1-262144)) = true := by
  decide +kernel

theorem windowsLower (n : ℕ) (hl : 506 ≤ n) (hu : n < 50000) :
    73 ≤ ((Ioc n (2*n-3)).filter Nat.Prime).card := by
  by_cases H0 : n < 509
  · exact rowBound (a := 506) (b := 509) (h := 1009) (by omega) (by omega)
      (by decide) (by decide) (by decide) (by decide) (by decide) windowCert1
  by_cases H1 : n < 521
  · exact rowBound (a := 509) (b := 521) (h := 1013) (by omega) (by omega)
      (by decide) (by decide) (by decide) (by decide) (by decide) windowCert2
  by_cases H2 : n < 563
  · exact rowBound (a := 521) (b := 563) (h := 1039) (by omega) (by omega)
      (by decide) (by decide) (by decide) (by decide) (by decide) windowCert3
  by_cases H3 : n < 641
  · exact rowBound (a := 563) (b := 641) (h := 1123) (by omega) (by omega)
      (by decide) (by decide) (by decide) (by decide) (by decide) windowCert4
  by_cases H4 : n < 761
  · exact rowBound (a := 641) (b := 761) (h := 1279) (by omega) (by omega)
      (by decide) (by decide) (by decide) (by decide) (by decide) windowCert5
  by_cases H5 : n < 997
  · exact rowBound (a := 761) (b := 997) (h := 1511) (by omega) (by omega)
      (by decide) (by decide) (by decide) (by decide) (by decide) windowCert6
  by_cases H6 : n < 1439
  · exact rowBound (a := 997) (b := 1439) (h := 1987) (by omega) (by omega)
      (by decide) (by decide) (by decide) (by decide) (by decide) windowCert7
  by_cases H7 : n < 2311
  · exact rowBound (a := 1439) (b := 2311) (h := 2861) (by omega) (by omega)
      (by decide) (by decide) (by decide) (by decide) (by decide) windowCert8
  by_cases H8 : n < 4001
  · exact rowBound (a := 2311) (b := 4001) (h := 4603) (by omega) (by omega)
      (by decide) (by decide) (by decide) (by decide) (by decide) windowCert9
  by_cases H9 : n < 7333
  · exact rowBound (a := 4001) (b := 7333) (h := 7993) (by omega) (by omega)
      (by decide) (by decide) (by decide) (by decide) (by decide) windowCert10
  by_cases H10 : n < 13913
  · exact rowBound (a := 7333) (b := 13913) (h := 14657) (by omega) (by omega)
      (by decide) (by decide) (by decide) (by decide) (by decide) windowCert11
  by_cases H11 : n < 27061
  · exact rowBound (a := 13913) (b := 27061) (h := 27823) (by omega) (by omega)
      (by decide) (by decide) (by decide) (by decide) (by decide) windowCert12
  exact rowBound (a := 27061) (b := 50000) (h := 50833) (by omega) (by omega)
    (by decide) (by decide) (by decide) (by decide) (by decide) windowCert13

theorem windowsUpper (n : ℕ) (hl : 50000 ≤ n) (hu : n < 262144) :
    4292 ≤ ((Ioc n (2*n-3)).filter Nat.Prime).card := by
  by_cases H13 : n < 51817
  · exact rowBound (a := 50000) (b := 51817) (h := 99991) (by omega) (by omega)
      (by decide) (by decide) (by decide) (by decide) (by decide) windowCert14
  by_cases H14 : n < 55219
  · exact rowBound (a := 51817) (b := 55219) (h := 103619) (by omega) (by omega)
      (by decide) (by decide) (by decide) (by decide) (by decide) windowCert15
  by_cases H15 : n < 61543
  · exact rowBound (a := 55219) (b := 61543) (h := 110431) (by omega) (by omega)
      (by decide) (by decide) (by decide) (by decide) (by decide) windowCert16
  by_cases H16 : n < 73721
  · exact rowBound (a := 61543) (b := 73721) (h := 123083) (by omega) (by omega)
      (by decide) (by decide) (by decide) (by decide) (by decide) windowCert17
  by_cases H17 : n < 97003
  · exact rowBound (a := 73721) (b := 97003) (h := 147419) (by omega) (by omega)
      (by decide) (by decide) (by decide) (by decide) (by decide) windowCert18
  by_cases H18 : n < 142271
  · exact rowBound (a := 97003) (b := 142271) (h := 194003) (by omega) (by omega)
      (by decide) (by decide) (by decide) (by decide) (by decide) windowCert19
  by_cases H19 : n < 230861
  · exact rowBound (a := 142271) (b := 230861) (h := 284539) (by omega) (by omega)
      (by decide) (by decide) (by decide) (by decide) (by decide) windowCert20
  exact rowBound (a := 230861) (b := 262144) (h := 316219) (by omega) (by omega)
    (by decide) (by decide) (by decide) (by decide) (by decide) windowCert21

end A347436

namespace A347436

open Nat
open scoped BigOperators

theorem tailBinomial (n : ℕ) (hn : 2 < n) :
    n.centralBinom ≤ (2*n)^(Nat.sqrt (2*n)) * 4^(2*n/3) *
      (2*n)^((Finset.Ioc n (2*n)).filter Nat.Prime).card := by
  let S := (Finset.range (2*n/3+1)).filter Nat.Prime
  let L := (Finset.Ioc n (2*n)).filter Nat.Prime
  let f (p : ℕ) := p ^ n.centralBinom.factorization p
  have hpos : 0 < n := by omega
  have hn2 : 1 ≤ 2*n := by omega
  have hdis : Disjoint S L := by
    apply Finset.disjoint_left.mpr
    intro p hp hq
    simp only [S, Finset.mem_filter, Finset.mem_range] at hp
    simp only [L, Finset.mem_filter, Finset.mem_Ioc] at hq
    omega
  have heq : (∏ p ∈ S ∪ L, f p) = n.centralBinom := by
    refine Eq.trans ?_ n.prod_pow_factorization_centralBinom
    apply Finset.prod_subset
    · intro p hp
      simp only [S, L, Finset.mem_union, Finset.mem_filter, Finset.mem_range,
        Finset.mem_Ioc] at hp ⊢
      omega
    · intro p hp hp'
      have hpn := Finset.mem_range.mp hp
      by_cases hprime : Nat.Prime p
      · simp only [S, L, Finset.mem_union, Finset.mem_filter, Finset.mem_range,
          Finset.mem_Ioc, hprime, and_true] at hp'
        have h1 : p ≤ n := by omega
        have h2 : 2*n < 3*p := by omega
        simp [f, Nat.factorization_centralBinom_of_two_mul_self_lt_three_mul hn h1 h2]
      · simp [f, Nat.factorization_eq_zero_of_not_prime _ hprime]
  have hsmall : (∏ p ∈ S, f p) ≤ (2*n)^(Nat.sqrt (2*n)) * 4^(2*n/3) := by
    rw [← Finset.prod_filter_mul_prod_filter_not S (· ≤ Nat.sqrt (2*n))]
    apply mul_le_mul'
    · refine (Finset.prod_le_prod' fun p _ => (?_ : f p ≤ 2*n)).trans ?_
      · exact Nat.pow_factorization_choose_le (by omega : 0 < 2*n)
      have hcard : (Finset.Icc 1 (Nat.sqrt (2*n))).card = Nat.sqrt (2*n) := by
        rw [Nat.card_Icc, Nat.add_sub_cancel]
      rw [Finset.prod_const]
      refine pow_right_mono₀ hn2 ((Finset.card_le_card fun p hp => ?_).trans hcard.le)
      obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp h1).2.one_lt.le, h2⟩
    · refine le_trans ?_ (primorial_le_four_pow (2*n/3))
      refine (Finset.prod_le_prod' fun p hp => (?_ : f p ≤ p)).trans ?_
      · obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hp
        refine (pow_right_mono₀ (Finset.mem_filter.mp h1).2.one_lt.le ?_).trans (pow_one p).le
        exact Nat.factorization_choose_le_one (Nat.sqrt_lt'.mp (not_le.mp h2))
      refine Finset.prod_le_prod_of_subset_of_one_le' (Finset.filter_subset _ _) ?_
      exact fun p hp _ => (Finset.mem_filter.mp hp).2.one_lt.le
  have hlarge : (∏ p ∈ L, f p) ≤ (2*n)^L.card := by
    calc
      _ ≤ ∏ _p ∈ L, (2*n) := Finset.prod_le_prod' (fun p _ =>
        (Nat.pow_factorization_choose_le (by omega : 0 < 2*n) : f p ≤ 2*n))
      _ = _ := Finset.prod_const _
  rw [← heq, Finset.prod_union hdis]
  exact Nat.mul_le_mul hsmall hlarge

theorem tailDyadic (m : ℕ) (hm : 19 ≤ m) :
    3*(m + (m+1)*(2^((m+2)/2) + 4292)) ≤ 2^m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases m19 : m = 19
    · subst m
      decide
    by_cases m20 : m = 20
    · subst m
      decide
    obtain ⟨k,rfl⟩ : ∃ k, m = k+2 := ⟨m-2, by omega⟩
    have hk : 19 ≤ k := by omega
    have H := ih k (by omega) hk
    have hd : (k+2+2)/2 = (k+2)/2+1 := by omega
    rw [hd, pow_succ, pow_add]
    norm_num only [Nat.reducePow]
    let u : ℕ := 2^((k+2)/2)
    change 3*(k+2 + (k+2+1)*(u*2+4292)) ≤ 2^k*4
    change 3*(k + (k+1)*(u+4292)) ≤ 2^k at H
    have hku : 19*u ≤ k*u := Nat.mul_le_mul_right u hk
    nlinarith only [hku, H, Nat.zero_le k, Nat.zero_le u]

theorem tailPower (n : ℕ) (hn : 262144 ≤ n) :
    n * (2*n)^(Nat.sqrt (2*n)+4292) * 4^(2*n/3) ≤ 4^n := by
  let m := Nat.log 2 (2*n)
  let c := (m+2)/2
  let E := m + (m+1)*(2^c+4292)
  have hm : 19 ≤ m := Nat.le_log_of_pow_le (by decide) (by
    norm_num
    omega)
  have hlo : 2^m ≤ 2*n := Nat.pow_log_le_self 2 (by omega)
  have hhi : 2*n < 2^(m+1) := Nat.lt_pow_succ_log_self (by decide) _
  have hnle : n ≤ 2^m := by rw [pow_succ] at hhi; omega
  have hc : m+1 ≤ c*2 := by dsimp [c]; omega
  have hsqrt : Nat.sqrt (2*n) ≤ 2^c := by
    apply Nat.le_of_lt
    apply Nat.sqrt_lt'.mpr
    rw [← pow_mul]
    exact hhi.trans_le (Nat.pow_le_pow_right (by decide) hc)
  have hE : 3*E ≤ 2*n := (tailDyadic m hm).trans hlo
  have hexp : E+2*(2*n/3) ≤ 2*n := by omega
  have hnum : n*(2*n)^(Nat.sqrt (2*n)+4292) ≤ 2^E := by
    calc
      _ ≤ 2^m * (2^(m+1))^(2^c+4292) := by
        apply Nat.mul_le_mul hnle
        exact (Nat.pow_le_pow_left hhi.le _).trans
          (Nat.pow_le_pow_right (by positivity) (by omega))
      _ = _ := by rw [← pow_mul, ← pow_add]
  calc
    _ ≤ 2^E * 4^(2*n/3) := Nat.mul_le_mul_right _ hnum
    _ = 2^(E+2*(2*n/3)) := by rw [pow_add 2 E (2*(2*n/3)), pow_mul 2 2 (2*n/3)]; rfl
    _ ≤ 2^(2*n) := Nat.pow_le_pow_right (by decide) hexp
    _ = 4^n := by rw [pow_mul]; rfl

theorem tailFullWindow (n : ℕ) (hn : 262144 ≤ n) :
    4293 ≤ ((Finset.Ioc n (2*n)).filter Nat.Prime).card := by
  by_contra hncard
  have h : ((Finset.Ioc n (2*n)).filter Nat.Prime).card ≤ 4292 := by omega
  have H := tailBinomial n (by omega)
  have hpow : (2*n)^((Finset.Ioc n (2*n)).filter Nat.Prime).card ≤ (2*n)^4292 :=
    Nat.pow_le_pow_right (Nat.mul_pos (by decide) (by omega : 0 < n)) h
  have hcen := H.trans (Nat.mul_le_mul_left _ hpow)
  have hlt := Nat.four_pow_lt_mul_centralBinom n (by omega)
  have hle := Nat.mul_le_mul_left n hcen
  have hmain := tailPower n hn
  rw [pow_add] at hmain
  apply (not_le.mpr hlt) (hle.trans ?_)
  calc
    _ = n * ((2*n)^(Nat.sqrt (2*n)) * (2*n)^4292) * 4^(2*n/3) := by ac_rfl
    _ ≤ _ := hmain

theorem tailWindow (n : ℕ) (hn : 262144 ≤ n) :
    4292 ≤ ((Finset.Ioc n (2*n-3)).filter Nat.Prime).card := by
  have hsub : (Finset.Ioc n (2*n)).filter Nat.Prime ⊆
      insert (2*n-1) ((Finset.Ioc n (2*n-3)).filter Nat.Prime) := by
    intro p hp
    obtain ⟨⟨h1,h2⟩,h3⟩ := (by simpa only [Finset.mem_filter, Finset.mem_Ioc] using hp :
      (n < p ∧ p ≤ 2*n) ∧ p.Prime)
    by_cases h : p = 2*n-1
    · exact Finset.mem_insert.mpr (Or.inl h)
    · have ho := h3.eq_two_or_odd
      exact Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr
        ⟨h1, by omega⟩, h3⟩))
  have h := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
  have hl := tailFullWindow n hn
  omega

end A347436

namespace A347436
open Finset OMA.S_oeis_a347436

def smallPrime (x : ℕ) : Bool :=
  (x == 2 || x == 3 || x == 5 || x == 7 || x == 11 || x == 13 || x == 17 ||
    x == 19 || x == 23 || x == 29 || x == 31) || (2 ≤ x && x.gcd 200560490130 == 1)

def sumFrom (f : ℕ → ℕ) (lo : ℕ) : ℕ → ℕ
  | 0 => 0
  | w + 1 => sumFrom f lo w + f (lo + w)

def tripleCount (k : ℕ) : ℕ :=
  sumFrom (fun p => if smallPrime p then
    sumFrom (fun q => (smallPrime q && smallPrime (k-p-q)).toNat)
      p ((k-p)/2 + 1 - p) else 0) 0 (k/3+1)

def excluded (x : ℕ) : Bool := [18,23,26,31,32,39,40,41,44,48,51,52,56,63,64,66,67,70,71,72].contains x

def checkOdd (j : ℕ) : Bool := !(excluded (tripleCount (2*j+1)))

def smallTrial (x : ℕ) : Bool :=
  decide (2 ≤ x) && (List.range 37).all (fun d => decide (d < 2 ∨ x ≤ d ∨ ¬ d ∣ x))

set_option maxRecDepth 10000 in
theorem smallTrialCheck :
    (List.range 1369).all (fun x => smallPrime x == smallTrial x) = true := by decide +kernel

theorem smallPrime_iff {x : ℕ} (hx : x < 1369) : smallPrime x = true ↔ x.Prime := by
  have hx' := List.all_eq_true.mp smallTrialCheck x (List.mem_range.mpr hx)
  rw [beq_iff_eq.mp hx']
  simp only [smallTrial, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range]
  constructor
  · rintro ⟨hx2,H⟩
    refine Nat.prime_def_le_sqrt.mpr ⟨hx2,?_⟩
    intro d hd hs
    have h37 : x.sqrt < 37 := Nat.sqrt_lt'.mpr (by norm_num; omega)
    have hdx : d < x := hs.trans_lt (Nat.sqrt_lt_self hx2)
    exact ((H d (by omega)).resolve_left (by omega)).resolve_left (by omega)
  · intro hp
    refine ⟨hp.two_le,?_⟩
    intro d _
    by_cases hd : d < 2
    · exact Or.inl hd
    by_cases hdx : x ≤ d
    · exact Or.inr (Or.inl hdx)
    exact Or.inr (Or.inr ((Nat.prime_def_lt'.mp hp).2 _ (by omega) (by omega)))

theorem sumFrom_Ico (f : ℕ → ℕ) (lo w : ℕ) :
    sumFrom f lo w = ∑ i ∈ Ico lo (lo+w), f i := by
  induction w with
  | zero => simp [sumFrom]
  | succ w ih =>
    change sumFrom f lo w + f (lo+w) = ∑ i ∈ Ico lo (lo+w+1), f i
    rw [ih, sum_Ico_succ_top (by omega)]

def choices (k p : ℕ) : Finset ℕ :=
  (Ico p ((k-p)/2+1)).filter fun q => smallPrime p && smallPrime q && smallPrime (k-p-q)

theorem card_choices (k p : ℕ) (hp : p < k/3+1) :
    (choices k p).card = if smallPrime p then
      sumFrom (fun q => (smallPrime q && smallPrime (k-p-q)).toNat) p ((k-p)/2+1-p)
      else 0 := by
  have he : p + ((k-p)/2+1-p) = (k-p)/2+1 := by omega
  cases h : smallPrime p with
  | false => simp [choices, h]
  | true =>
    simp only [↓reduceIte, sumFrom_Ico, he]
    unfold choices
    simp only [h, Bool.true_and]
    trans ∑ q ∈ Ico p ((k-p)/2+1), if (smallPrime q && smallPrime (k-p-q)) then 1 else 0
    · simpa only [Nat.cast_id] using (Finset.sum_boole (R := ℕ)
        (fun q => (smallPrime q && smallPrime (k-p-q)) = true) (Ico p ((k-p)/2+1))).symm
    apply sum_congr rfl
    intro q _
    cases smallPrime q <;> cases smallPrime (k-p-q) <;> rfl

theorem smallCount_eq (k : ℕ) (hk : k ≤ 1011) : r3 k = tripleCount k := by
  let U := (Ico 0 (k/3+1)).sigma (choices k)
  have hm (p q : ℕ) : (⟨p,q⟩ : Σ _ : ℕ, ℕ) ∈ U ↔
      p < k/3+1 ∧ p ≤ q ∧ q < (k-p)/2+1 ∧
        smallPrime p = true ∧ smallPrime q = true ∧ smallPrime (k-p-q) = true := by
    simp only [U, mem_sigma, mem_Ico, Nat.zero_le, true_and, choices, mem_filter,
      Bool.and_eq_true]
    tauto
  have hbij : (splits k).card = U.card := by
    refine card_bij' (fun t _ => ⟨t.1,t.2.1⟩) (fun t _ => (t.1,t.2,k-t.1-t.2)) ?_ ?_ ?_ ?_
    · rintro ⟨p,q,r⟩ ht
      obtain ⟨h1,h2,hp,hq,hr,hk'⟩ := (mem_splits ..).mp ht
      apply (hm p q).mpr
      have he : k-p-q = r := by omega
      rw [he]
      exact ⟨by omega,h1,by omega,(smallPrime_iff (by omega)).mpr hp,
        (smallPrime_iff (by omega)).mpr hq,(smallPrime_iff (by omega)).mpr hr⟩
    · rintro ⟨p,q⟩ ht
      obtain ⟨h1,h2,h3,hp,hq,hr⟩ := (hm p q).mp ht
      exact (mem_splits k p q (k-p-q)).mpr ⟨h2,by omega,(smallPrime_iff (by omega)).mp hp,
        (smallPrime_iff (by omega)).mp hq,(smallPrime_iff (by omega)).mp hr,by omega⟩
    · rintro ⟨p,q,r⟩ ht
      have he := ((mem_splits ..).mp ht).2.2.2.2.2
      have er : k-p-q = r := by omega
      simp [er]
    · rintro ⟨p,q⟩ ht
      rfl
  change (splits k).card = _
  rw [hbij, tripleCount, sumFrom_Ico, zero_add]
  unfold U
  rw [card_sigma]
  apply sum_congr rfl
  intro p hp
  exact card_choices k p (mem_Ico.mp hp).2

def packedCheck (k : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | j+1, prev, w =>
    let d := w % 32768
    let p := d / 512
    let q := d % 512
    decide (prev < d ∧ p ≤ q ∧ p+2*q ≤ k) &&
      (smallPrime p && (smallPrime q && (smallPrime (k-p-q) && packedCheck k j d (w/32768))))

def aboveCode (k prev : ℕ) :=
  (splits k).filter fun t => prev < 512*t.1+t.2.1

theorem packedCheck_bound (H : ∀ x < 1369, smallPrime x = true → x.Prime)
    {k : ℕ} (hk : k ≤ 1011) (j prev w : ℕ) (hv : packedCheck k j prev w = true) :
    j ≤ (aboveCode k prev).card := by
  induction j generalizing prev w with
  | zero => exact Nat.zero_le _
  | succ j ih =>
    let d := w % 32768
    let p := d / 512
    let q := d % 512
    change (decide (prev < d ∧ p ≤ q ∧ p+2*q ≤ k) &&
      (smallPrime p && (smallPrime q && (smallPrime (k-p-q) && packedCheck k j d (w/32768))))) = true at hv
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
    obtain ⟨⟨hd,hpq,hs⟩,hp,hq,hr,hrest⟩ := hv
    have hcode : 512*p+q=d := Nat.div_add_mod d 512
    let t := (p,q,k-p-q)
    have ht : t ∈ splits k := (mem_splits ..).mpr ⟨hpq, by omega,
      H _ (by omega) hp, H _ (by omega) hq, H _ (by omega) hr, by omega⟩
    have he : 512*t.1+t.2.1=d := hcode
    have hnot : t ∉ aboveCode k d := by
      intro h
      have := (mem_filter.mp h).2
      change d < 512*t.1+t.2.1 at this
      omega
    have hsub : insert t (aboveCode k d) ⊆ aboveCode k prev := by
      intro u hu
      rcases mem_insert.mp hu with rfl | hu
      · exact mem_filter.mpr ⟨ht, (show prev < 512*t.1+t.2.1 by omega)⟩
      · obtain ⟨hsu,hh⟩ := mem_filter.mp hu
        exact mem_filter.mpr ⟨hsu, hd.trans hh⟩
    calc j+1 ≤ (aboveCode k d).card+1 := Nat.succ_le_succ (ih d _ hrest)
         _ = (insert t (aboveCode k d)).card := (card_insert_of_notMem hnot).symm
         _ ≤ _ := card_le_card hsub

def checkRows : ℕ → List ℕ → Bool
  | _, [] => true
  | j, w::ws => packedCheck (2*j+1) 73 0 w && checkRows (j+1) ws

theorem checkRows_bound (H : ∀ x < 1369, smallPrime x = true → x.Prime)
    (ws : List ℕ) (a i : ℕ) (hv : checkRows a ws = true)
    (ha : a ≤ i) (hi : i < a + ws.length) (hk : 2*i+1 ≤ 1011) : 73 ≤ r3 (2*i+1) := by
  induction ws generalizing a with
  | nil => simp at hi; omega
  | cons w ws ih =>
    simp only [checkRows, Bool.and_eq_true] at hv
    obtain ⟨h₁,h₂⟩ := hv
    by_cases e : a = i
    · subst a
      exact (packedCheck_bound H hk 73 0 w h₁).trans (card_le_card (filter_subset ..))
    · exact ih (a+1) h₂ (by omega) (by simp at hi; omega)

theorem zeroIdx_spec (x : ℕ) : x ∈ zeroIdx ↔ excluded x = true := by
  simp [zeroIdx, excluded]

theorem zeroIdx_lt (x : ℕ) (h : x ∈ zeroIdx) : x < 73 := by
  simp only [zeroIdx, mem_insert, mem_singleton] at h
  omega

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
theorem firstChecks : (List.range 89).all checkOdd = true := by decide +kernel

theorem firstOdd {j : ℕ} (h : j < 89) : tripleCount (2*j+1) ∉ zeroIdx := by
  have hv := List.all_eq_true.mp firstChecks j (List.mem_range.mpr h)
  intro hbad
  have hx := (zeroIdx_spec _).mp hbad
  simp [checkOdd, hx] at hv

/-- Bit `i` of `PB` is `smallPrime i` for `i < 1024`; `RB` holds the same 1024 bits in reverse order. -/
def PB : ℕ := (List.range 1024).foldr (fun i acc => acc * 2 + (smallPrime i).toNat) 0
def RB : ℕ := (List.range 1024).foldl (fun acc i => acc * 2 + (smallPrime i).toNat) 0

/-- The `q` with `p ≤ q ≤ (k - p) / 2` and `q`, `k - p - q` prime, as a bit mask (when `p` is prime). -/
def mask (k p : ℕ) : ℕ :=
  cond (smallPrime p) (((PB &&& (RB >>> (1023 + p - k))) >>> p <<< p) % 2 ^ ((k - p) / 2 + 1)) 0

/-- The index of the lowest set bit of `M` when it is below `2 ^ s`, by binary search. -/
def low (s : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
    (fun s ih M => cond (Nat.beq (M % 2 ^ 2 ^ s) 0) (2 ^ s + ih (M >>> 2 ^ s)) (ih M)) s

/-- Packs, by increasing code `512 p + q`, the first `n` triples read off the masks for `p = 0, 1, ...`
(fuel `f`). The rows are checked by `packedCheck`, not trusted. -/
def gen (k f : ℕ) : ℕ → ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ) (fun _ _ _ => 0)
    (fun _ ih n p M => cond (Nat.beq n 0) 0 (cond (Nat.beq M 0) (ih n (p+1) (mask k (p+1)))
      (512*p + low 10 M + 32768 * ih (n-1) p (M - 2 ^ low 10 M)))) f

/-- The witness rows for the odd numbers `2 j + 1`, `a ≤ j < a + n` (73 triples each). -/
def rowsFrom (a n : ℕ) : List ℕ := (List.range' a n).map fun j => gen (2*j+1) 200 73 0 (mask (2*j+1) 0)

set_option maxRecDepth 10000 in
theorem rows0 : checkRows 89 (rowsFrom 89 105) = true := by decide +kernel

set_option maxRecDepth 10000 in
theorem rows1 : checkRows 194 (rowsFrom 194 104) = true := by decide +kernel

set_option maxRecDepth 10000 in
theorem rows2 : checkRows 298 (rowsFrom 298 104) = true := by decide +kernel

set_option maxRecDepth 10000 in
theorem rows3 : checkRows 402 (rowsFrom 402 104) = true := by decide +kernel

theorem middleOdd (H : ∀ x < 1369, smallPrime x = true → x.Prime)
    (j : ℕ) (hl : 89 ≤ j) (hu : j < 506) : 73 ≤ r3 (2*j+1) := by
  have key : ∀ a n, checkRows a (rowsFrom a n) = true → a ≤ j → j < a + n → 73 ≤ r3 (2*j+1) :=
    fun a n h h1 h2 => checkRows_bound H _ a j h h1 (by simpa [rowsFrom] using h2) (by omega)
  by_cases h1 : j < 194
  · exact key 89 105 rows0 hl h1
  by_cases h2 : j < 298
  · exact key 194 104 rows1 (by omega) h2
  by_cases h3 : j < 402
  · exact key 298 104 rows2 (by omega) h3
  exact key 402 104 rows3 (by omega) (by omega)


theorem allWindow73 (n : ℕ) (hn : 506 ≤ n) :
    73 ≤ ((Ioc n (2*n-3)).filter Nat.Prime).card := by
  by_cases h : n < 50000
  · exact windowsLower n hn h
  by_cases h' : n < 262144
  · exact (by decide : 73 ≤ 4292).trans (windowsUpper n (by omega) h')
  exact (by decide : 73 ≤ 4292).trans (tailWindow n (by omega))

theorem allWindow4292 (n : ℕ) (hn : 50000 ≤ n) :
    4292 ≤ ((Ioc n (2*n-3)).filter Nat.Prime).card := by
  by_cases h : n < 262144
  · exact windowsUpper n hn h
  exact tailWindow n (by omega)

theorem oddWindow (g : Goldbach) (j : ℕ) :
    ((Ioc j (2*j-3)).filter Nat.Prime).card ≤ r3 (2*j+1) := by
  have h := windowToSplits g (2*j+1) ⟨j,rfl⟩
  rw [show (2*j+1-1)/2=j by omega, show 2*j+1-4=2*j-3 by omega] at h
  exact h

end A347436

open A347436 OMA.S_oeis_a347436 in
theorem OMA.solution : type_of% @OMA.S_oeis_a347436.main := by
  intro g
  refine ⟨goldbachBound g, ?_, ?_⟩
  · rintro _ ⟨j,rfl⟩ hk
    apply (allWindow4292 j ?_).trans (oddWindow g j)
    norm_num at hk
    omega
  · rintro x hx _ ⟨j,rfl⟩
    have hx' := zeroIdx_lt x hx
    by_cases hs : j < 89
    · intro he
      apply firstOdd hs
      rw [← smallCount_eq _ (by omega), he]
      exact hx
    by_cases hm : j < 506
    · have := middleOdd (fun _ h => (smallPrime_iff h).mp) j (by omega) hm
      omega
    have := (allWindow73 j (by omega)).trans (oddWindow g j)
    omega
