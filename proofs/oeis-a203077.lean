import OMAStatements.S_oeis_a203077
import Mathlib

/-! Counterexample to the six-place displacement bound of OEIS A203077.
The 11,917th term is 11,925. Each finite block checks every chosen value and
every smaller unused candidate against the registered greedy recurrence. -/

namespace OMA.A203077

/-- Check that every integer in (start, start+len] divides the supplied multiple. -/
private def covers (u : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | len+1, start => u % (start+1) == 0 && covers u len (start+1)

private theorem dvd_of_covers {u len start d : ℕ} (h : covers u len start = true)
    (lo : start < d) (hi : d ≤ start+len) : d ∣ u := by
  induction len generalizing start with
  | zero => omega
  | succ len ih =>
    simp only [covers, Bool.and_eq_true, beq_iff_eq] at h
    by_cases hd : d = start+1
    · exact hd ▸ Nat.dvd_of_mod_eq_zero h.1
    · exact ih h.2 (by omega) (by omega)

private def commonMultiple : ℕ := 0x1e9e082fd34a2fa8a72d1619dbbb30280f6d0eafdbc1a425e7af66678f505dfb5221197041b0ac990bc663e03d47bb080bf0b862c2c580f25b0282fa11f4d076825287e2a43ccdaf0b07ca14be2e7a63ec0a10dbeacd1e5e617b060421768f2a12e622f2912955274e9a6989d72d4fca102ac7d961d7770f3d5616dce79367d522dc238896b7f3787cab1149bc2f06a861a9d809aa9af8d67f62cc3e7baca14dcbf0076ef5bf9f73a54706d9a26f15f28b06bf5db8e1b6a24196e5a9431128b8fcae32e3adfb5e1f6e20edad0c2443ed105964dd555d5ed5696fa74132fd6e92b04ef316e04a5238dda794e52d78b644c3115f44766b4a37fb7252d7a39771f943c6bb79e9d74c0149f612b8e6b72b06a8d962f5a76a54017535e490d86bf28c7df4a3307319e94c1fe3e6f318026baf8118a5b137c35348d6794e869af17f5c0e2cadcb655bb0737403392dc9ed34d36cc0349180c624598e452de32374063aeaabec9e2c2c9af6750e3a6026b97ab7130bdcab7ba6f943e6837e265cafab1385c492a7009efe97f6fbc842c17cb7dbe9c237552b7ed75a970bc25fffc4a1f8a91cdb81b07742965049699cb3dfa2452ce1eebf89aa561122a7276c96de622e152911b8fe49b78e38dc67dfe492b18ea63b9772e426da03e05a71344f87f71a457ff7b9012100d6159ad6f420ffb44f1f8630d923ba03dd4376a656e390af60890c121993232a48157f070a188d599af7d5efd17efe039e61af5b66974b371ab24f8c850a973aa443524470edf83b3140b5dfed5f0aea1be2f2c7e0d718d60be1ebc54818965a6bab46825638b07b66d7c836b49905e75dc3a30c234d06399d1395770f1ab495d637bbd70512ee07c658701ce3a4501d3f89c15c381e43279cfedfc872e5bd9752f4cc3a7c16e6d2aaa9c3e747fe3d34d6a358804a246a607ea0d87c0b45df968e7469f92d5d62265a9607d0624449017cbab4083eb2ae8ee19877fda4db2bbac9587b4374c9ec0bee4addefff4cfa121f9b7d238e144987685139863d83d4bbb243e44faa4cb56f7fd038638a9002ee5301b0b0f965b31bd55bc17b57c53cc1ebdcc537ff905eda3a6dcde1411900bee5402546eb87efedf2f5a137add7db249670046aabf2b3a2c289b8ae8ef548dea6ab85e072f968afa67f55a63e36656d8e34e470bffbe4d989449382c321302b13245f51c7f935916f147ff44d0e6ca39d01137d343d31dcaab038d42dcaad9efa8355bb94b9306dde2219c157639e3dd1dfa53caddb8fdc355677308eb79ceab2316c9f36ccc4c4125c4b90831a2e3ef893641f16d2e1ff9d91fad6e99bb1e8fb3e23267a5f3b62504d9b2dbcd471c9f64f8b74ded50bb859aa6f276ee221b80e44f94494c8efcaf86f5260b5a6006fb7af95cf2bb5e6cf3c2073321003e5140ff0b39545deb517ecbdaff718d36adf1c6efb9327691e98a8646c939102f833ddd6d6567645c57eabb1b33b048d804ec1e9e35793b0cca5c3f2501485571798ffa55e36508fc0646fb705b738c5921e82e09cc1a7f1249f8b5039af60a0ca88c35c53e68832f95d214c4e2c912c4b1718d6029eabec72aa5cc1381caa00580faf58d86b2634df1471a0b106278ef16cb28cf527a12081a6f6ff4d3a1f996e07271f6e08de45195b5700ca65308beb176499d29eae1a6c0591e56a0289e14b55f38e3e2a4caa09fd7ef493f459c3a1445528b269f3362cf734278fda8ec63494dffd90b3a9d65c57ef9e4d32a71add71d8a5f049859dc300a6fb06de76e2702ae0929875968498390d1a296f7adaf78665e5691304a850da4abd578a77bbcd86614aaa035799699f0ad8c39d8393bab644c0db5b9f9746940628aa6e7cb26ad579df0adb27532706411800d0243f7cf6198381de1f766fa258cc83761ac2d8bda195447dfd479b16254a887856bf6506f4b65fc8ebbd57eb80320d96f0ce35c9cbdbd2a3b6a9cce5aadaf484526b75d6b5ac31af997b4e258381b968b0f1dbd57560edd917b2c177437cb20ab59eaf1b43ca61c3e56771586d29ddc254c5bfb792449d766619df8d447615afa22addd598c322b18e7c530d88c2f9d7bb3c3a862870dfa799c0cc7507d1f9e48cf0d2aeadcf3cee60b83b0a72b3f63cb6c7660d870054cb5b80e9a83befc36eb4e9f74d7bc7bcd21efb825675d6af6a1778e10da57be6299057e2f3351c2abb87b0d6841007455aa9b3c7017ab241249c34ce1fa3eb6a932a050db2054cb1a92afab41f6d7f57aad5b7a67826d6d4f2506c19f45131c9f8e88e7febc61ffdacabf1b1d08a7aa36c24315acdf7b355e7bf8502f7ad0c3dc3ad7637f848d3401ba1a32a1f824528a13b56f0f495b4702302c68bf707c8982606c860c479698fc0d5df35ede62f70aa9486930a0d75fe59e90e4182f1f3c5abddf67aa05a2eeed72dad884f7da93b63cc71571ffbbf21756f9e2aa2cfd1503c172969f5055f30137c6e2f445797c28b10f66c4c0bddccb7195d7803a9885ae39309a9a67f23dfe7787bad95fc8a2c611e18adca078e7b0aaa928aa748c27e79a6ae68ba25a3f94b1a3e748e75ce65810a13be329cc9af6b26f6a6d3b49bec850809272ed96527d62d4bea6578fcae22e81ba1b187fde6d1b7bf719fd854a0c3604f409ef665bd6f1815302dcf83b159b3b508ea284252a1dfb9c7a94ed1f78f78afd3f723793ab78e2971ccc9f91cda2bcdc0e9bc7b9647ad7d9573464072dc722e0eb2c399cb76f852b5df9326086df4cf4b2cd15157691a737ebfd7b521f91ebdcfa812bd4b3117cec000d777d57e197d63c0f5608105432ef9b41bdc2f1d77fd4774ac201880616f79fbff36a1a0d8a5ad9daf1b6cdb87f2475268cf7a4c38074f78f124839a4ef0d7f047192560a135da078bce1dc1a6ac0d17594e5de2b9669873f88066418a41bfb67ac26f1e724b3ba7c6db1ef67cc84adee31b140f5a6e689a927feeb145c6ca474727645699d84ada595d92c463b45d11719140ed6ec13b7c16743365d151df1eac187043a34076a605d4d0b4b29102b7cf6f3c5afd971bf385c30ee7c0483e650294aaa12669cbbc22ce7625d8be4ce973186d4ce80df7b98a1607e3eb5331a4a54ab3dab00c8fc30f983808b1a5c47da80978ccf339970bdadd9a84f086702cd6072e07d7bc6ea7d8ee377383c92b527a0c7fcc195321d9a6e7c4d4e104509c4b4e28f9e62f6d125f0d182b14cd4d63f233a32d5ec01a7ac7017f26fc8e113561ebacae6324cb906d307f1ef296d6750ed2384ee0b213cd3f6e3e180719a8b02ca090a9bd750378bbbce546d3f7981dfda034b032e0a0a81aab31dbc388bf77331c5f4b9499d401b1399dc62c33eca577262ad7032dc31f3b42924ef74cbb282af5b0fcc94ee8ec140a00db01eeb131b29869d07e49bca099ccb070c23184ed4d462d7f6b9ad89daa244cf14d27e04e93bda3da5d40d9639feb232f0cd7b0ccd694c6ed8bf2da8b13b85b0fb9d1075228a9ad858bb988dede839dc8886bfac99aff79e6ebb3e80639447e0f2e641d9ae389240f73014513de4e6b2c68775105ebb0457ae9e28b2cf99e958f665a77e61e01826f41bc699089c25c34c9f1679425dc88cad483ecae73ee5c91252320313a261af0c2345dc073e805df3a890c8798eb8f14227a2068788f977030dee20e85b427e4185412bb06998b659e9e9953487e8ed79df874aec7fd7a8203b7d5205865cf3f63f3ca412e3aece51f0f7309bd08bec67f9326ef7fb5eef356f342689bca4d6c331cbcc0837b8b775cfec6b2e54f140656850e1d5813da34b9e677b75594923dc546cfca668eb989434107d1d8037a3c22b6aa412aa22417a1d8bdd98eeed5b18d9f28b15ed0229eabe20df11ab4cb19b332c5cc079cf008751b1b59a2fad5f48e0fbc28c77504470b3f357a988539bd9b6c43eb4e074b175f614c8dcc051e31914884c0ed56566a01fadab7cab683ba26d4a5b5fea00474ffda3853b63c6850f377218cc01fed06a25effae7159f31f2d16624e8d7e00eb16fab2bbe922c9be454daed550a66d32c2809e6caf57fb63e455a1d04160ce3abd1da9f16113ea2b8bd32401b3b5b71abfbdd9b1b67d16213a97e631aefa9fd8f73f4dcfe15002444e2fd30a490ac5d985907c581fa69005d58c41216448fc478376d1a9745f8dcb8a2653b5b95e45922badbdf281e060921110c75320d41f747a48a3fd03f83fedcb969032d571d35b0479d262748cc8c0333ee13352774cbf75c590490f89e6e5de0a60cc813ed07bcca777a692d63adfd0fcbc361f71b8b68e99feb9c000

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem covered : covers commonMultiple 17000 0 = true := by decide +kernel

private def smallMultiple : ℕ := 1749342047920660916901891145781670987072592322134428432000

private theorem smallCovered : covers smallMultiple 131 0 = true := by decide +kernel

private theorem prime_of_small_gcd {n : ℕ}
    (h : 2 ≤ n ∧ n < 132*132 ∧ n.gcd smallMultiple = 1) : n.Prime := by
  refine Nat.prime_def_le_sqrt.mpr ⟨h.1, ?_⟩
  intro d hd hdn hdv
  have hdk := Nat.sqrt_lt.mpr h.2.1
  have hu : d ∣ smallMultiple := dvd_of_covers smallCovered (by omega) (by omega)
  have hdiv := Nat.dvd_gcd hdv hu
  rw [h.2.2] at hdiv
  have := Nat.le_of_dvd (by decide : 0 < 1) hdiv
  omega

/-- A proper common divisor proves compositeness. A gcd of one rules out every
possible small factor in the covered range. The fallback makes the test exact for all inputs. -/
def fastPrime (n : ℕ) : Bool :=
  let g := n.gcd commonMultiple
  if 1 < g ∧ g < n then false
  else if 2 ≤ n ∧ n < 17001 * 17001 ∧ g = 1 then true
  else if 2 ≤ n ∧ n < 132*132 ∧ n.gcd smallMultiple = 1 then true
  else decide n.Prime

theorem fastPrime_iff {n : ℕ} : fastPrime n = true ↔ n.Prime := by
  unfold fastPrime
  dsimp only
  split
  · rename_i h
    simp only [Bool.false_eq_true, false_iff]
    intro hp
    rcases (Nat.dvd_prime hp).mp (Nat.gcd_dvd_left n commonMultiple) with e | e <;> omega
  · split
    · rename_i h
      simp only [true_iff]
      refine Nat.prime_def_le_sqrt.mpr ⟨h.1, ?_⟩
      intro d hd hdn hdv
      have hdk := Nat.sqrt_lt.mpr h.2.1
      have hu : d ∣ commonMultiple := dvd_of_covers covered (by omega) (by omega)
      have hdiv := Nat.dvd_gcd hdv hu
      rw [h.2.2] at hdiv
      have := Nat.le_of_dvd (by decide : 0 < 1) hdiv
      omega
    · split
      · rename_i hs
        simpa using prime_of_small_gcd hs
      · simp

theorem fastPrime_false_iff {n : ℕ} : fastPrime n = false ↔ ¬ n.Prime := by
  rw [← fastPrime_iff, Bool.eq_false_iff]

open OMA.S_oeis_a203077

def valid (p x : Nat) : Bool :=
  let n := sumSquares p x
  n % 2 == 1 && decide (2 ≤ n) && !fastPrime n

theorem valid_iff (p x : Nat) : valid p x = true ↔ OddComposite (sumSquares p x) := by
  let n := sumSquares p x
  change (n % 2 == 1 && decide (2 ≤ n) && !fastPrime n) = true ↔ _
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true', fastPrime_false_iff]
  constructor
  · rintro ⟨⟨odd,lo⟩,np⟩
    obtain ⟨u, ⟨v, eqn⟩, hu, lt⟩ := (Nat.not_prime_iff_exists_dvd_lt lo).mp np
    refine ⟨odd,u,v,hu,?_,eqn⟩
    by_contra! hv
    interval_cases v <;> simp_all
  · rintro ⟨odd,u,v,hu,hv,eqn⟩
    change n = u*v at eqn
    change n % 2 = 1 at odd
    rw [eqn]
    exact ⟨⟨by simpa [eqn] using odd, by nlinarith⟩,Nat.not_prime_mul (by omega) (by omega)⟩

end OMA.A203077

namespace OMA.A203077

open OMA.S_oeis_a203077

structure State where
  last : Nat
  low : Nat
  rest : List Nat
  deriving DecidableEq

def Used (s : State) (k : Nat) : Prop := (0 < k ∧ k ≤ s.low) ∨ k ∈ s.rest

def usedB (s : State) (k : Nat) : Bool :=
  (0 < k && k ≤ s.low) || s.rest.contains k

theorem usedB_iff (s : State) (k : Nat) : usedB s k = true ↔ Used s k := by
  simp [usedB,Used]

def advance (s : State) (x : Nat) : State :=
  let ys := x :: s.rest
  if s.low+1 ∈ ys then ⟨x,s.low+1,ys.filter (· != s.low+1)⟩ else ⟨x,s.low,ys⟩

theorem advance_last (s : State) (x : Nat) : (advance s x).last = x := by
  by_cases h : s.low+1 ∈ x::s.rest <;> simp [advance,h]

theorem advance_used (s : State) (x k : Nat) : Used (advance s x) k ↔ Used s k ∨ k=x := by
  by_cases present : s.low+1 ∈ x::s.rest
  · have has := List.mem_cons.mp present
    by_cases eq : k=s.low+1
    · subst k
      simp [advance,present,Used]
      tauto
    · have bound : k ≤ s.low+1 ↔ k ≤ s.low := by omega
      simp [advance,present,Used,eq,bound]
      tauto
  · simp [advance,present,Used]
    tauto

def start : State := ⟨1,1,[]⟩

theorem firstPrefix : Prefix 1 start.last (Used start) := by
  have same : Used start = fun k => k=1 := by
    funext k
    apply propext
    simp [Used,start]
    omega
  rw [same]
  exact Prefix.first

def admissible (test : Nat → Nat → Bool) (s : State) (x : Nat) : Bool :=
  0 < x && !usedB s x && test s.last x &&
    (List.range (x-(s.low+1))).all (fun i =>
      let k := s.low+1+i
      usedB s k || !test s.last k)

theorem addPrefix {test : Nat → Nat → Bool}
    (good : ∀ p x, test p x = true ↔ OddComposite (sumSquares p x))
    {n x : Nat} {s : State} (hs : Prefix n s.last (Used s))
    (pass : admissible test s x = true) :
    Prefix (n+1) (advance s x).last (Used (advance s x)) := by
  simp only [admissible,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at pass
  obtain ⟨⟨⟨pos,unused⟩,ok⟩,minimal⟩ := pass
  have mk := Prefix.step hs pos
    (fun h => by have := (usedB_iff s x).mpr h; simp_all) ((good _ _).mp ok)
  have step : Prefix (n+1) x (fun k => Used s k ∨ k=x) := by
    apply mk
    intro k hk hlt hnu hcomp
    have above : s.low < k := by
      by_contra! le
      exact hnu (Or.inl ⟨hk,le⟩)
    have mem : k-(s.low+1) ∈ List.range (x-(s.low+1)) := List.mem_range.mpr (by omega)
    have selected := List.all_eq_true.mp minimal _ mem
    have key : s.low+1+(k-(s.low+1))=k := by omega
    simp only [key,Bool.or_eq_true,Bool.not_eq_true'] at selected
    rcases selected with hu | hn
    · exact hnu ((usedB_iff s k).mp hu)
    · have := (good s.last k).mpr hcomp
      simp_all
  have ext : Used (advance s x) = fun k => Used s k ∨ k=x :=
    funext (fun k => propext (advance_used s x k))
  rwa [advance_last,ext]

end OMA.A203077

namespace OMA.A203077
open OMA.S_oeis_a203077

def factorB (p x d : Nat) : Bool :=
  let n := sumSquares p x
  n%2 == 1 && 2≤d && d<n && n%d == 0

theorem factor_sound {p x d : Nat} (pass : factorB p x d = true) :
    OddComposite (sumSquares p x) := by
  obtain ⟨⟨⟨odd,lo⟩,hi⟩,dvd⟩ := by simpa [factorB] using pass
  obtain ⟨v,hv⟩ := Nat.dvd_of_mod_eq_zero dvd
  refine ⟨odd,d,v,lo,?_,hv⟩
  by_contra! small
  interval_cases v <;> simp_all

def withWitness (s : State) (x d : Nat) : Bool :=
  0<x && !usedB s x && factorB s.last x d &&
    (List.range (x-(s.low+1))).all (fun i =>
      let k := s.low+1+i
      usedB s k || !valid s.last k)

theorem witness_admissible {s : State} {x d : Nat} (h : withWitness s x d = true) :
    admissible valid s x = true := by
  simp only [withWitness,Bool.and_eq_true] at h
  exact (by
    simp only [admissible,Bool.and_eq_true]
    exact ⟨⟨h.1.1,(valid_iff _ _).mpr (factor_sound h.1.2)⟩,h.2⟩)

/-- Least divisor of `n` among `d, d+2, …`, trying `f` values; `n` if there is none. -/
def fd (n : Nat) : Nat → Nat → Nat
  | 0, _ => n
  | f+1, d => if n % d = 0 then d else fd n f (d+2)

/-- Search test for the next term; each chosen term is then checked by `withWitness`. -/
def isComp (n : Nat) : Bool :=
  let g := n.gcd commonMultiple
  n % 2 == 1 && (1 < g && g < n || g == n && 17000 < n || n ≤ 17000 && fd n 70 3 < n)

/-- A proper divisor of an odd composite `n`. -/
def wit (n : Nat) : Nat :=
  let g := n.gcd commonMultiple
  if 1 < g ∧ g < n then g else fd n 9000 3

def find (s : State) : Nat → Nat → Nat
  | 0, x => x
  | f+1, x => if !usedB s x && isComp (sumSquares s.last x) then x else find s f (x+1)

/-- `k` greedy steps from `s`, each checked by `withWitness`. -/
def run (s : State) : Nat → Option State
  | 0 => some s
  | k+1 =>
    let x := find s 40 (s.low+1)
    if withWitness s x (wit (sumSquares s.last x)) then run (advance s x) k else none

theorem run_spec : ∀ (k : Nat) {n : Nat} {s t : State}, Prefix n s.last (Used s) →
    run s k = some t → Prefix (n+k) t.last (Used t)
  | 0, n, s, t, hs, h => by
    simp only [run, Option.some.injEq] at h
    exact h ▸ hs
  | k+1, n, s, t, hs, h => by
    simp only [run] at h
    split at h
    · rename_i pass
      rw [show n+(k+1) = n+1+k by omega]
      exact run_spec k (addPrefix valid_iff hs (witness_admissible pass)) h
    · simp at h

/-- `c` blocks of 331 greedy steps, keeping kernel recursion shallow. -/
def runC (s : State) : Nat → Option State
  | 0 => some s
  | c+1 => match run s 331 with
    | some t => runC t c
    | none => none

theorem runC_spec : ∀ (c : Nat) {n : Nat} {s t : State}, Prefix n s.last (Used s) →
    runC s c = some t → Prefix (n+331*c) t.last (Used t)
  | 0, n, s, t, hs, h => by
    simp only [runC, Option.some.injEq] at h
    exact h ▸ hs
  | c+1, n, s, t, hs, h => by
    simp only [runC] at h
    split at h
    · rename_i u hu
      rw [show n+331*(c+1) = n+331+331*c by ring]
      exact runC_spec c (run_spec 331 hs hu) h
    · simp at h

end OMA.A203077

namespace OMA.A203077.Trace
open OMA.S_oeis_a203077

-- The earlier proof listed every term with a factor witness, in blocks of 64.
-- Here the kernel runs the greedy recurrence itself, in four parts of 2979 steps.
private def s2980 : State := ⟨2978,2974,[2978,2979,2980,2977,2976,2975]⟩
private def s5959 : State := ⟨5959,5953,[5959,5956,5957,5958,5955,5954]⟩
private def s8938 : State := ⟨8938,8932,[8938,8937,8936,8935,8933,8934]⟩
private def s11917 : State := ⟨11925,11911,[11925,11920,11915,11914,11913,11912]⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part1 : runC start 9 = some s2980 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part2 : runC s2980 9 = some s5959 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part3 : runC s5959 9 = some s8938 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem part4 : runC s8938 9 = some s11917 := by decide +kernel

theorem witness : ∃ U, Prefix 11917 11925 U :=
  ⟨_, runC_spec 9 (runC_spec 9 (runC_spec 9 (runC_spec 9 firstPrefix part1) part2) part3) part4⟩
end OMA.A203077.Trace

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a203077.main) := by
  intro claimed
  obtain ⟨U,hu⟩ := OMA.A203077.Trace.witness
  have upper := (claimed 11917 11925 U hu).1
  omega
