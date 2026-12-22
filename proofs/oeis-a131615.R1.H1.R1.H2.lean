import OMAReductions.R_oeis_a131615_R1_H1_R1

/- The binary modular power proof follows IvanWest33’s merged reduction
   oeis-a131615.R1.H1.R1, Apache-2.0. -/
/- Shortened from @AlexZander-666's proof: the reciprocal and mask constants are now
   computed by `tape` and `rep` instead of written out. -/

namespace DecimalOrbit
def bcd : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, v => v%10 + 16*bcd n (v/10)

def rep : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | n+1, b, v => v + b * rep n b v

/-- A low bit in each hexadecimal digit records a decimal borrow. -/
def corr (mask x raw : Nat) := Nat.land mask (Nat.xor x (Nat.shiftRight (Nat.xor x raw) 4))

private theorem join_and {w a b c d : Nat} (ha : a < 2^w) (hc : c < 2^w) :
    (a + 2^w*b) &&& (c + 2^w*d) = (a &&& c) + 2^w * (b &&& d) := by
  let v := (a + 2^w*b) &&& (c + 2^w*d)
  have hm : v % 2^w = a &&& c := by
    simp [v, Nat.and_mod_two_pow, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt, *]
  have hd : v / 2^w = b &&& d := by
    simp [v, Nat.and_div_two_pow, Nat.add_mul_div_left, Nat.div_eq_of_lt, *]
  simpa only [← hm, ← hd] using (Nat.mod_add_div v (2^w)).symm

private theorem corr_rec (n x raw : Nat) :
    corr (1+16*n) x raw =
      ((x%2 + (x/16)%2 + (raw/16)%2)%2) + 16*corr n (x/16) (raw/16) := by
  let v := x ^^^ ((x ^^^ raw) >>> 4)
  have hv : corr (1+16*n) x raw = (1 &&& (v%16)) + 16*(n &&& (v/16)) := by
    convert join_and (w:=4) (a:=1) (b:=n) (c:=v%16) (d:=v/16) (by decide) (Nat.mod_lt _ (by decide)) using 1
    · simp [corr, v, Nat.mod_add_div]
    · rfl
  rw [hv, Nat.one_and_eq_mod_two]
  have h : v / 16 = (x / 16) ^^^ (((x / 16) ^^^ (raw / 16)) >>> 4) := by
    simp only [v, show (16:Nat) = 2^4 from rfl, Nat.xor_div_two_pow,
      Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, Nat.xor_div_two_pow]
  rw [h]
  change (v%16)%2 + _ = _ + _
  congr 1
  simp only [v, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 16), Nat.xor_mod_two_eq,
    Nat.shiftRight_eq_div_pow,
    Nat.xor_div_two_pow]
  change (x + ((x/16) ^^^ (raw/16))) % 2 = _
  rw [Nat.add_mod, Nat.xor_mod_two_eq]
  omega

private theorem carry (n v c : Nat) (hc : c ≤ 8) :
    ∃ u, 15*bcd n v + c = bcd n (9*v+c) + 6*corr (rep n 16 1) (bcd n v) (15*bcd n v+c)
      + 16^n * u := by
  induction n generalizing v c with
  | zero => exact ⟨c, by simp [bcd, corr, rep]⟩
  | succ n ih =>
    let d := v%10
    let t := v/10
    let q := (9*d+c)/10
    have hd : d < 10 := Nat.mod_lt _ (by decide)
    have hq : q ≤ 8 := by dsimp [q]; omega
    have hx : v = d + 10*t := (Nat.mod_add_div _ _).symm
    have hq' : (15*d+c)/16 = q := by dsimp [q]; omega
    have hr : (15*d+c)%16 = (9*d+c)%10 + 6*((d%2+q%2)%2) := by
      dsimp [q]
      omega
    have hraw : (15*(d+16*bcd n t)+c)/16 = 15*bcd n t+q := by omega
    have hpar : ((d+16*bcd n t)%2 + ((d+16*bcd n t)/16)%2 +
        ((15*(d+16*bcd n t)+c)/16)%2)%2 = (d%2+q%2)%2 := by
      rw [hraw, show (d+16*bcd n t)/16 = bcd n t by omega]
      omega
    have hdiv : (9*v+c)/10 = 9*t+q := by dsimp [q]; omega
    have hrem : (9*v+c)%10 = (9*d+c)%10 := by omega
    obtain ⟨u, hu⟩ := ih t q hq
    refine ⟨u, ?_⟩
    simp only [bcd, rep, hdiv, hrem, corr_rec, pow_succ']
    change 15*(d+16*bcd n t)+c = _ + 6*(_ + 16*corr _ ((d+16*bcd n t)/16)
      ((15*(d+16*bcd n t)+c)/16)) + _
    rw [hpar, hraw, show (d+16*bcd n t)/16 = bcd n t by omega]
    rw [Nat.mul_assoc 16 (16^n) u]
    omega

def D : Nat := 2^512
def B : Nat := 2^516
def ones : Nat := rep 128 16 1
def bits (x r : Nat) := x ^^^ ((x ^^^ r) >>> 4)

private theorem bcd_bound (n v : Nat) : bcd n v < 16^n := by
  induction n generalizing v with
  | zero => simp [bcd]
  | succ n ih =>
    simp only [bcd, pow_succ']
    have := ih (v/10)
    omega

private theorem maskLow {a u v : Nat} (ha : a < D) (h : u % D = v % D) :
    a &&& u = a &&& v := by
  have e (z : Nat) : a &&& z = a &&& (z % D) := by
    rw [← Nat.mod_eq_of_lt (lt_of_le_of_lt Nat.and_le_left ha), D, Nat.and_mod_two_pow,
      Nat.mod_eq_of_lt (show a < 2^512 from ha)]
  rw [e u, e v, h]

private theorem masked (a m v low high : Nat) (ha : a < D) (hh : v/B=high)
    (hl : v%D=low%D) : (a+B*m) &&& v = (a &&& low) + B*(m &&& high) := by
  have h := join_and (w:=516) (a:=a) (b:=m) (c:=v%B) (d:=v/B)
    (lt_trans ha (by decide +kernel : D < B)) (Nat.mod_lt _ (by decide +kernel))
  change (a+B*m) &&& ((v%B)+B*(v/B)) = (a &&& (v%B)) + B*(m &&& (v/B)) at h
  rw [Nat.mod_add_div] at h
  rw [h, hh, maskLow ha (v:=low) (by rw [Nat.mod_mod_of_dvd _ (by decide +kernel : D ∣ B), hl])]

private theorem split_high (x h : Nat) (hx : x < B) : (x+B*h)/B = h := by
  rw [Nat.add_mul_div_left _ _ (by decide +kernel), Nat.div_eq_of_lt hx, Nat.zero_add]

private theorem split_low (x h : Nat) (w : Nat) (hw : w ∣ B) :
    (x+B*h)%w = x%w := Nat.ModEq.add_left_cancel' 0 (by
      simpa using (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left hw h)).add_left x)

private theorem bits_high (x r : Nat) :
    bits x r / B = bits (x/B) (r/B) := by
  simp only [bits, B, Nat.xor_div_two_pow, Nat.shiftRight_eq_div_pow,
    Nat.div_div_eq_div_mul, Nat.xor_div_two_pow]
  rw [Nat.mul_comm ((2:Nat)^4)]

private theorem shr_low (x y w : Nat) (h : x % (2^w*D) = y % (2^w*D)) :
    (x >>> w)%D = (y >>> w)%D := by
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, ← Nat.mod_mul_right_div_self x,
    ← Nat.mod_mul_right_div_self y, h]

private theorem bits_low (x r hi hr : Nat) :
    bits (x+B*hi) (r+B*hr) % D = bits x r % D := by
  have hx : (x+B*hi)%D = x%D := split_low _ _ _ (by decide +kernel)
  have he : ((x+B*hi) ^^^ (r+B*hr)) % B = (x ^^^ r)%B := by
    simp only [B, Nat.xor_mod_two_pow, Nat.add_mul_mod_self_left]
  simpa only [bits, D, Nat.xor_mod_two_pow] using
    congrArg₂ (fun a b : Nat => a ^^^ b) hx (shr_low _ _ 4 (by rw [show 2^4*D = B by decide +kernel]; exact he))

/-- Multiplication by fifteen produces the carries for decimal multiplication by nine.
    Each borrowing digit requires a correction of six before dropping the guard digit. -/
def step (digits body x : Nat) : Nat :=
  let raw := 15*x
  Nat.land body (Nat.sub raw (6*corr digits x raw))
def packed : List Nat → Nat
  | [] => 0
  | v::vs => bcd 128 v + B*packed vs

private theorem bound128 (v : Nat) : bcd 128 v < D := by
  rw [show D = 16^128 by decide +kernel]
  exact bcd_bound _ _

private theorem raw_bound (v : Nat) : 15*bcd 128 v < B := by
  have := bound128 v
  have : B = 16*D := by decide +kernel
  omega

set_option maxRecDepth 3000 in
private theorem step_aux (vs : List Nat) :
    ∃ z, 15*packed vs = z + 6*corr (rep vs.length B ones) (packed vs) (15*packed vs) ∧
      packed (vs.map (9*·)) = rep vs.length B (D-1) &&& z := by
  induction vs with
  | nil => exact ⟨0, by decide +kernel⟩
  | cons v vs ih =>
    obtain ⟨z, hz, hz'⟩ := ih
    obtain ⟨u, hu⟩ := carry 128 v 0 (by decide)
    simp only [Nat.add_zero] at hu
    change 15*bcd 128 v = bcd 128 (9*v) + 6*corr ones (bcd 128 v) (15*bcd 128 v)
      + 16^128*u at hu
    rw [show 16^128 = D from by decide +kernel] at hu
    let y := bcd 128 (9*v) + D*u
    have hy : y < B := by have := raw_bound v; dsimp [y]; omega
    have hLo : bcd 128 v < B := lt_trans (bound128 _) (by decide +kernel)
    have hm : ones < D := by decide +kernel
    let x := bcd 128 v
    let h := packed vs
    have split : 15*(x+B*h) = 15*x + B*(15*h) := by ring
    have hc : corr (ones+B*rep vs.length B ones) (x+B*h) (15*(x+B*h)) =
        corr ones x (15*x) + B*corr (rep vs.length B ones) h (15*h) := by
      rw [split]
      change (ones+B*_) &&& bits _ _ = (ones &&& bits _ _) + B*(_ &&& bits _ _)
      apply masked _ _ _ _ _ hm
      · rw [bits_high, split_high _ _ hLo, split_high _ _ (raw_bound v)]
      · apply bits_low
    refine ⟨y + B*z, ?_, ?_⟩
    · change 15*(x+B*h) = y+B*z + 6*corr (ones+B*rep vs.length B ones) (x+B*h) (15*(x+B*h))
      rw [hc, split]
      change 15*h = _ at hz
      have e : 15*x = y + 6*corr ones x (15*x) := by dsimp [x,y]; omega
      calc
        _ = (y+6*corr ones x (15*x)) + B*(z + 6*corr (rep vs.length B ones) h (15*h)) := congrArg₂ (fun a b : Nat => a+B*b) e hz
        _ = _ := by ring
    · change bcd 128 (9*v) + B * packed (vs.map (9*·)) =
        (D-1+B*rep vs.length B (D-1)) &&& (y+B*z)
      rw [masked (D-1) _ (y+B*z) (bcd 128 (9*v)) z (by decide +kernel)
        (split_high _ _ hy) (by dsimp [y]; simp [split_low _ _ _ (by decide +kernel : D ∣ B),
          Nat.add_mul_mod_self_left])]
      rw [hz', Nat.and_comm (D-1), D, Nat.and_two_pow_sub_one_eq_mod,
        Nat.mod_eq_of_lt (show bcd 128 (9*v) < 2^512 from bound128 _)]

private theorem step_correct (vs : List Nat) :
    step (rep vs.length B ones) (rep vs.length B (D-1)) (packed vs) = packed (vs.map (9*·)) := by
  obtain ⟨z,h,e⟩ := step_aux vs
  change _ &&& (15*packed vs - 6*corr (rep vs.length B ones) (packed vs) (15*packed vs)) = _
  rw [show 15*packed vs - 6*corr (rep vs.length B ones) (packed vs) (15*packed vs) = z by omega]
  exact e.symm
def marked (digits x : Nat) := (8*digits) &&& ((x+digits) ^^^ x)

private theorem marker_rec (n v : Nat) :
    marked (rep (n+1) 16 1) (bcd (n+1) v) =
      (if v%10=7 then 8 else 0) + 16*marked (rep n 16 1) (bcd n (v/10)) := by
  let d := v%10
  let h := bcd n (v/10)
  let m := rep n 16 1
  have hd : d < 10 := Nat.mod_lt _ (by decide)
  let z := ((d+16*h)+(1+16*m)) ^^^ (d+16*h)
  have za : (d+16*h)+(1+16*m) = (d+1)+16*(h+m) := by ring
  have zh : z/16 = (h+m) ^^^ h := by
    change z/2^4 = _
    simp only [z, za, Nat.xor_div_two_pow]
    change ((d+1+16*(h+m))/16 ^^^ ((d+16*h)/16)) = _
    rw [show (d+1+16*(h+m))/16 = h+m by omega, show (d+16*h)/16 = h by omega]
  have zl : z%16 = (d+1) ^^^ d := by
    change z%2^4 = _
    simp only [z, za, Nat.xor_mod_two_pow]
    change ((d+1+16*(h+m))%16 ^^^ ((d+16*h)%16)) = _
    rw [show (d+1+16*(h+m))%16 = d+1 by omega, show (d+16*h)%16 = d by omega]
  have lo := (by decide : ∀ i : Fin 10, (8 &&& ((i.val+1) ^^^ i.val)) =
      (if i.val=7 then 8 else 0)) ⟨d,hd⟩
  have hx := join_and (w:=4) (a:=8) (b:=8*m) (c:=z%16) (d:=z/16)
    (by decide) (Nat.mod_lt _ (by decide))
  change (8+16*(8*m)) &&& (z%16+16*(z/16)) = _ at hx
  rw [Nat.mod_add_div, zl, zh, lo] at hx
  change 8*(1+16*m) &&& z = _
  rwa [show 8*(1+16*m) = 8+16*(8*m) by ring]

def absent : Nat → Nat → Bool
  | 0, _ => true
  | n+1, v => decide (v%10 ≠ 7) && absent n (v/10)

private theorem flag_zero (n v : Nat) :
    marked (rep n 16 1) (bcd n v) = 0 ↔ absent n v = true := by
  induction n generalizing v with
  | zero => simp [marked,rep, bcd, absent]
  | succ n ih => rw [marker_rec]; by_cases e : v%10=7 <;> simp [absent,e,ih]

/-- Subtracting the marked digits leaves the guard bit set exactly in the lanes with no seven. -/
def miss (lo hi ds x : Nat) := lo &&& ((hi - marked ds x) >>> 512)

def counts : List Nat → Nat
  | [] => 0
  | v::vs => (absent 128 v).toNat + B*counts vs

set_option maxRecDepth 3000 in
private theorem mark_aux (vs : List Nat) :
    ∃ z, rep vs.length B D = z + (marked (rep vs.length B ones) (packed vs)) ∧
      rep vs.length B 1 &&& (z >>> 512) = counts vs := by
  induction vs with
  | nil => exact ⟨0, by decide +kernel⟩
  | cons v vs ih =>
    obtain ⟨z,hz,he⟩ := ih
    let x := bcd 128 v
    let f := marked ones x
    have hf : f < D := lt_of_le_of_lt Nat.and_le_left (by decide +kernel : 8*ones < D)
    have h0 : D-f < B := lt_of_le_of_lt (Nat.sub_le _ _) (by decide +kernel)
    have hx : x < B := lt_trans (bound128 _) (by decide +kernel)
    have hflags : marked (ones+B*rep vs.length B ones) (x+B*packed vs) =
        f+B*(marked (rep vs.length B ones) (packed vs)) := by
      let m := rep vs.length B ones
      let h := packed vs
      change (8*(ones+B*m)) &&& (((x+B*h)+(ones+B*m)) ^^^ (x+B*h)) = _
      rw [show 8*(ones+B*m) = (8*ones)+B*(8*m) by ring,
        show (x+B*h)+(ones+B*m) = (x+ones)+B*(h+m) by ring]
      apply masked _ _ _ ((x+ones) ^^^ x) ((h+m) ^^^ h) (by decide +kernel)
      · unfold B
        rw [Nat.xor_div_two_pow]
        change ((x+ones+B*(h+m))/B ^^^ ((x+B*h)/B)) = _
        rw [split_high _ _ (by have := bound128 v; have : ones < D := by decide +kernel
                               have : 2*D < B := by decide +kernel
                               dsimp [x]; omega), split_high _ _ hx]
      · simp only [D, Nat.xor_mod_two_pow]
        rw [split_low _ _ _ (by decide +kernel), split_low _ _ _ (by decide +kernel)]
    refine ⟨(D-f)+B*z, ?_, ?_⟩
    · change D+B*rep vs.length B D = ((D-f)+B*z)+marked (ones+B*rep vs.length B ones) (x+B*packed vs)
      rw [hflags, hz, Nat.mul_add]
      omega
    · let a := D-f+B*z
      have ha : a/B = z := split_high _ _ h0
      have heq := join_and (w:=516) (a:=1) (b:=rep vs.length B 1)
        (c:=(a >>> 512)%B) (d:=(a >>> 512)/B) (by decide +kernel) (Nat.mod_lt _ (by decide +kernel))
      change (1+B*rep vs.length B 1) &&& ((a >>> 512)%B+B*((a >>> 512)/B)) = _ at heq
      rw [Nat.mod_add_div] at heq
      change (1+B*rep vs.length B 1) &&& (a >>> 512) = _
      rw [heq]
      have hh : (a >>> 512)/B = z >>> 512 := by
        rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul,
          Nat.mul_comm, ← Nat.div_div_eq_div_mul, ha]
      rw [hh,he,Nat.one_and_eq_mod_two,Nat.mod_mod_of_dvd _ (by decide +kernel : 2 ∣ B)]
      rw [Nat.shiftRight_eq_div_pow]
      change a/D%2 + B*counts vs = (absent 128 v).toNat + B*counts vs
      congr 1
      have hs : a/D = (D-f)/D + 16*z := by
        dsimp [a]
        rw [show B*z = D*(16*z) by rw [show B = D*16 by decide +kernel, Nat.mul_assoc],
          Nat.add_mul_div_left _ _ (by decide +kernel)]
      rw [hs]
      have iz := flag_zero 128 v
      change f=0 ↔ _ at iz
      by_cases e : f=0
      · simp [e,iz.mp e, Nat.div_self (by decide +kernel : 0<D)] <;> omega
      · have t : (D-f)/D = 0 := Nat.div_eq_of_lt (by omega)
        have hfalse : absent 128 v = false := Bool.eq_false_iff.mpr (fun h => e (iz.mpr h))
        simp [t,hfalse] <;> omega

private theorem miss_correct (vs : List Nat) :
    miss (rep vs.length B 1) (rep vs.length B D) (rep vs.length B ones) (packed vs) = counts vs := by
  obtain ⟨z,h,he⟩ := mark_aux vs
  unfold miss
  rwa [show rep vs.length B D - (marked (rep vs.length B ones) (packed vs)) = z by omega]

set_option maxRecDepth 3000 in
private theorem counts_mod (vs : List Nat) :
    counts vs ≡ vs.countP (absent 128) [MOD B-1] := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    have hB : B ≡ 1 [MOD B-1] := by decide +kernel
    have hc := (hB.mul ih).add_left (absent 128 v).toNat
    cases he : absent 128 v <;> simpa [counts, List.countP_cons, add_comm, he] using hc

def scan (twice : Bool) (digits body lo hi : Nat) : Nat → Nat → Nat → Nat :=
  Nat.rec (fun _ acc => acc) fun _ next x acc =>
    let y := step digits body x
    next (if twice then step digits body y else y) (acc + miss lo hi digits x)

def stride (twice : Bool) := if twice then 4 else 2

def cover (s : Nat) : Nat → List Nat → List Nat
  | 0, _ => []
  | n+1, xs => xs ++ cover s n (xs.map (·+s))

def pow3 (k : Nat) : Nat := 3^k
def good (k : Nat) := absent 128 (pow3 k)

set_option maxRecDepth 3000 in
private theorem scan_sound (t : Bool) (n : Nat) (xs : List Nat) (a : Nat) :
    scan t (rep xs.length B ones) (rep xs.length B (D-1)) (rep xs.length B 1)
        (rep xs.length B D) n (packed (xs.map pow3)) a ≡
      a + (cover (stride t) n xs).countP good [MOD B-1] := by
  induction n generalizing a xs with
  | zero => simp [scan,cover, Nat.ModEq.refl]
  | succ n ih =>
    let vs := xs.map pow3
    have len : vs.length = xs.length := List.length_map _
    have hm := miss_correct vs
    rw [len] at hm
    have st := step_correct vs
    rw [len] at st
    have st' := step_correct (vs.map (9*·))
    simp only [List.length_map, len] at st'
    have e : (if t then step (rep xs.length B ones) (rep xs.length B (D-1))
        (step (rep xs.length B ones) (rep xs.length B (D-1)) (packed vs))
        else step (rep xs.length B ones) (rep xs.length B (D-1)) (packed vs)) =
        packed ((xs.map (·+stride t)).map pow3) := by
      cases t
      · rw [if_neg (by decide), st]
        apply congrArg packed
        simp only [vs, List.map_map]
        apply List.map_congr_left
        intro k _
        change 9*3^k = 3^(k+2)
        rw [pow_add, Nat.mul_comm]; rfl
      · rw [if_pos rfl, st, st']
        apply congrArg packed
        simp only [vs, List.map_map]
        apply List.map_congr_left
        intro k _
        change 9*(9*3^k) = 3^(k+4)
        rw [pow_add, Nat.mul_comm (3^k), ← Nat.mul_assoc]; rfl
    have hnext := ih (xs.map (·+stride t)) (a+counts vs)
    simp only [List.length_map] at hnext
    change scan t _ _ _ _ n _ (a+miss _ _ _ (packed vs)) ≡ _ [MOD B-1]
    rw [hm,e]
    apply hnext.trans
    rw [cover, List.countP_append]
    have ha := ((counts_mod vs).add_left a).add_right ((cover (stride t) n
      (xs.map (·+stride t))).countP good)
    simpa only [vs, List.countP_map, ← Nat.add_assoc, show (absent 128 ∘ pow3) = good from rfl] using ha

def M : Nat := 10^128

private theorem bcd_mod (n v : Nat) : bcd n (v % 10^n) = bcd n v := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih =>
    simp only [bcd, pow_succ', Nat.mod_mul_right_div_self,
      Nat.mod_mod_of_dvd _ (dvd_mul_right 10 _), ih]

def line : Nat → Nat → Nat → List Nat
  | 0, _, _ => []
  | n+1, k, g => k :: line n (k+g) g


def K : Nat := 2^1279
def S : Nat := 2^851
def U : Nat := 2^426
def Z : Nat := 2^1275-1

def tape (b : Nat) : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n+1, f => f 0 + b*tape b n (fun j => f (j+1))

def coeff (j : Nat) := (S+10^j-1)/10^j

/-- The fixed-point reciprocals determine exact quotients throughout the input range. -/
private theorem table_bound : ∀ i : Fin 128,
    S ≤ coeff i * 10^i.val ∧ M*(coeff i*10^i.val-S)<S ∧ M*coeff i<K := by decide +kernel

private theorem quotient_correct (v j : Nat) (hv : v<M) (hj : j<128) :
    (v*coeff j)/S = v/10^j := by
  let d := 10^j
  let c := coeff j
  have hd : 0 < d := Nat.pow_pos (by decide)
  obtain ⟨hlo,hhi,_⟩ := table_bound ⟨j,hj⟩
  change S≤c*d at hlo
  change M*(c*d-S)<S at hhi
  have eq : c*d=S+(c*d-S) := by omega
  have a : (v/d)*d ≤ v := Nat.div_mul_le_self _ _
  have b : v < (v/d+1)*d := by rw [Nat.mul_comm]; exact Nat.lt_mul_div_succ v hd
  have low : (v/d)*S ≤ v*c := calc
    _ ≤ (v/d)*(c*d) := Nat.mul_le_mul_left _ hlo
    _ = ((v/d)*d)*c := by ring
    _ ≤ v*c := Nat.mul_le_mul_right _ a
  have high : v*c < (v/d+1)*S := by
    apply Nat.lt_of_mul_lt_mul_right (a:=d)
    calc
      v*c*d = v*S+v*(c*d-S) := by rw [Nat.mul_assoc]; exact congrArg (v*·) eq |>.trans (Nat.mul_add _ _ _)
      _ < v*S+S := Nat.add_lt_add_left ((Nat.mul_le_mul_right _ hv.le).trans_lt hhi) _
      _ = (v+1)*S := by ring
      _ ≤ ((v/d+1)*d)*S := Nat.mul_le_mul_right _ b
      _ = (v/d+1)*S*d := by ring
  exact Nat.div_eq_of_lt_le low high

private theorem tape_mul (n x : Nat) (f : Nat → Nat) :
    x*tape K n f = tape K n (fun j => x*f j) := by
  induction n generalizing f with
  | zero => simp [tape]
  | succ n ih =>
    simp only [tape, Nat.mul_add]
    rw [← Nat.mul_assoc, Nat.mul_comm x K, Nat.mul_assoc, ih]

private theorem tape_ext (n : Nat) (f g : Nat → Nat) (h : ∀ j<n, f j=g j) :
    tape K n f = tape K n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    rw [tape,tape,h 0 (by omega),ih (fun j => f (j+1)) (fun j => g (j+1)) (fun j hj => h _ (by omega))]

private theorem extract (n : Nat) (f : Nat → Nat)
    (h : ∀ j<n, f j<K ∧ f j/S<U) :
    ((tape K n f) >>> 851) &&& rep n K (U-1) = tape K n (fun j => f j/S) := by
  induction n generalizing f with
  | zero => simp [tape,rep]
  | succ n ih =>
    let x := f 0
    let rest := tape K n (fun j => f (j+1))
    obtain ⟨hx,hq⟩ := h 0 (by omega)
    have hh : ((x+K*rest)>>>851)/K = rest>>>851 := by
      rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
        Nat.div_div_eq_div_mul,Nat.mul_comm (2^851) K,← Nat.div_div_eq_div_mul,
        Nat.add_mul_div_left _ _ (by decide +kernel : 0<K),Nat.div_eq_of_lt hx, Nat.zero_add]
    let y := (x+K*rest)>>>851
    have hl : (y%K)%U=x/S := by
      rw [Nat.mod_mod_of_dvd _ (by decide +kernel : U ∣ K)]
      dsimp only [y]
      rw [Nat.shiftRight_eq_div_pow]
      change (x+K*rest)/S%U=x/S
      rw [show K*rest=S*(U*(4*rest)) by rw [show K=S*U*4 by decide +kernel]; ring,
        Nat.add_mul_div_left _ _ (by decide +kernel : 0<S),Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hq]
    have eq := join_and (w:=1279) (a:=y%K) (b:=y/K) (c:=U-1) (d:=rep n K (U-1))
      (Nat.mod_lt _ (by decide +kernel)) (by decide +kernel)
    change (y%K+K*(y/K)) &&& (U-1+K*rep n K (U-1)) =
      ((y%K) &&& (U-1)) + K*((y/K) &&& rep n K (U-1)) at eq
    rw [Nat.mod_add_div] at eq
    change y &&& (U-1+K*rep n K (U-1)) = _
    rw [eq,show (y%K &&& (U-1))=x/S from (Nat.and_two_pow_sub_one_eq_mod _ 426).trans hl,
      hh,ih (fun j => f (j+1)) (fun j hj => h _ (by omega))]
    rfl

private theorem tape_shorten (n v : Nat) (hv : v<10^n) :
    tape K (n+1) (fun j => v/10^j) = tape K n (fun j => v/10^j) := by
  induction n generalizing v with
  | zero =>
    have : v=0 := by simpa using hv
    subst v
    simp [tape]
  | succ n ih =>
    change v/10^0 + K*tape K (n+1) (fun j => v/10^(j+1)) = v/10^0 + K*tape K n (fun j => v/10^(j+1))
    simp only [pow_succ' 10, ← Nat.div_div_eq_div_mul]
    rw [ih (v/10) (by rw [Nat.div_lt_iff_lt_mul (by decide)]; simpa [pow_succ] using hv)]

private theorem shifted_quotients (v : Nat) (hv : v<M) :
    tape K 128 (fun j => v/10^j) >>> 1279 = tape K 128 (fun j => v/10^(j+1)) := by
  rw [Nat.shiftRight_eq_div_pow]
  change (v/10^0 + K*tape K 127 (fun j => v/10^(j+1)))/K = _
  rw [Nat.add_mul_div_left _ _ (by decide +kernel : 0<K)]
  have hx : v < K := hv.trans (by decide +kernel)
  simp only [pow_zero,Nat.div_one,Nat.div_eq_of_lt hx,Nat.zero_add,pow_succ' 10, ← Nat.div_div_eq_div_mul]
  exact (tape_shorten 127 (v/10) ((Nat.div_lt_iff_lt_mul (by decide)).mpr hv)).symm

private theorem tape_sub (n v : Nat) :
    tape K n (fun j => v/10^j) =
      tape K n (fun j => v/10^j%10) + 10*tape K n (fun j => v/10^(j+1)) := by
  induction n generalizing v with
  | zero => simp [tape]
  | succ n ih =>
    simp only [tape, pow_zero,Nat.div_one,pow_succ' 10,← Nat.div_div_eq_div_mul]
    have it := ih (v/10)
    simp only [pow_succ' 10, ← Nat.div_div_eq_div_mul] at it
    rw [it]
    have hv := Nat.mod_add_div v 10
    linear_combination -hv

private theorem dig_mod (n v : Nat) :
    tape K n (fun j => v/10^j%10) ≡ bcd n v [MOD Z] := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih =>
    simp only [tape,bcd,pow_succ' 10,← Nat.div_div_eq_div_mul,pow_zero,Nat.div_one]
    exact (((by decide +kernel : K ≡ 16 [MOD Z]).mul (ih (v/10))).add_left _)

private def reciprocals : Nat := tape K 128 coeff

private def quotientMask : Nat := rep 128 K (U-1)

/-- Compute all decimal quotients in parallel, subtract adjacent ones to obtain digits,
    and reduce modulo the radix relation to pack them in hexadecimal positions. -/
def bulk128 (x : Nat) :=
  let q := Nat.land (Nat.shiftRight (Nat.mul reciprocals x) 851) quotientMask
  Nat.mod (Nat.sub q (Nat.mul 10 (Nat.shiftRight q 1279))) Z


set_option maxRecDepth 3000 in
private theorem bulk_ok (v : Nat) (hv : v<M) : bulk128 v = bcd 128 v := by
  let C := tape K 128 coeff
  let H := rep 128 K (U-1)
  let q := Nat.land (Nat.shiftRight (Nat.mul C v) 851) H
  have eq : q = tape K 128 (fun j => v/10^j) := by
    change ((C*v) >>> 851) &&& H = _
    dsimp only [C,H]
    rw [Nat.mul_comm _ v,tape_mul,extract]
    · exact tape_ext _ _ _ (fun j hj => quotient_correct v j hv hj)
    · intro j hj
      obtain ⟨_,_,h⟩ := table_bound ⟨j,hj⟩
      refine ⟨(Nat.mul_le_mul_right _ hv.le).trans_lt h, ?_⟩
      rw [quotient_correct _ _ hv hj]
      exact (Nat.div_le_self _ _).trans_lt (hv.trans (by decide +kernel : M<U))
  have hvv := tape_sub 128 v
  have hq : q - 10*(q >>> 1279) = tape K 128 (fun j => v/10^j%10) := by
    rw [eq,shifted_quotients _ hv,hvv, Nat.add_sub_cancel_right]
  have hmod := dig_mod 128 v
  rw [Nat.ModEq, Nat.mod_eq_of_lt ((bcd_bound _ _).trans (by decide +kernel : 16^128<Z))] at hmod
  have comp : (q-10*(q >>> 1279))%Z = bcd 128 v := hq ▸ hmod
  exact (show bulk128 v=(q-10*(q >>> 1279))%Z by
    unfold bulk128
    have hc : C=reciprocals := rfl
    have hm : H=quotientMask := rfl
    show _ = Nat.mod (Nat.sub q (Nat.mul 10 (Nat.shiftRight q 1279))) Z
    dsimp only [q]
    rw [hc,hm]).trans comp



def seeds : Nat → Nat → Nat → Nat :=
  Nat.rec (fun _ _ => 0) fun _ prev x f =>
    Nat.add (bulk128 x) (Nat.shiftLeft (prev (Nat.mod (Nat.mul x f) M) f) 516)

private theorem seed_correct (n k g : Nat) :
    seeds n (pow3 k % M) (pow3 g % M) = packed ((line n k g).map pow3) := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    have e : (pow3 k % M * (pow3 g % M))%M = pow3 (k+g)%M := by
      rw [pow3, pow3, pow3, pow_add, Nat.mul_mod (3^k) (3^g)]
    change bulk128 (pow3 k%M) + (seeds n ((pow3 k%M*(pow3 g%M))%M) (pow3 g%M) <<< 516) = _
    rw [e, ih, Nat.shiftLeft_eq, Nat.mul_comm _ (2^516), bulk_ok (pow3 k%M) (Nat.mod_lt _ (by decide +kernel : 0<M))]
    change bcd 128 (pow3 k%M) + B*_ = bcd 128 (pow3 k) + B*_
    rw [show bcd 128 (pow3 k % M) = _ from bcd_mod 128 (pow3 k)]

def mp : Nat → Nat → Nat :=
  Nat.rec (fun _ => 1) fun _ prev k => (prev (k/2))^2 * (if k%2=0 then 1 else 3) % M

private theorem mp_ok (n k : Nat) (h : k < 2^n) : mp n k = pow3 k % M := by
  induction n generalizing k with
  | zero =>
    have : k=0 := by simpa using h
    subst k
    decide +kernel
  | succ n ih =>
    rw [pow_succ] at h
    change (mp n (k/2))^2 * (if k%2=0 then 1 else 3) % M = 3^k % M
    rw [ih _ (by omega)]
    have e : 3^k = (3^(k/2))^2 * (if k%2=0 then 1 else 3) := by
      by_cases p : k%2=0
      · rw [if_pos p, mul_one, ← pow_mul]; congr 1; omega
      · rw [if_neg p, ← pow_mul, ← pow_succ]; congr 1; omega
    exact ((Nat.mod_modEq _ _).pow 2 |>.mul_right _).trans (congrArg (· % M) e.symm : _)

def spread (n : Nat) := Nat.div (Nat.sub (Nat.shiftLeft 1 (516*n)) 1) (B-1)

private theorem rep_factor (n v : Nat) : rep n B v = rep n B 1 * v := by
  induction n with
  | zero => simp [rep]
  | succ n ih => simp only [rep,ih]; ring

set_option maxRecDepth 3000 in
private theorem rep_geometric (n : Nat) : rep n B 1 * (B-1) + 1 = B^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [rep, pow_succ']
    rw [← ih, add_mul, one_mul, mul_assoc, mul_add, mul_one]
    have : 0 < B := by decide +kernel
    omega

private theorem spread_ok (n : Nat) : spread n = rep n B 1 := by
  change ((1 <<< (516*n))-1)/(B-1) = _
  rw [Nat.shiftLeft_eq, one_mul, pow_mul, ← show B = 2^516 from rfl, ← rep_geometric,
    Nat.add_sub_cancel, Nat.mul_div_cancel _ (by decide +kernel : 0<B-1)]

private theorem aligned (lo z : Nat) : (lo*D) &&& z = (lo &&& (z >>> 512))*D := by
  simp only [D, ← Nat.shiftLeft_eq]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
  by_cases hi : 512 ≤ i
  · simp [hi, show 512+(i-512)=i by omega]
  · simp [hi]

def drive (twice : Bool) (digits body hi : Nat) : Nat → Nat → Nat → Nat :=
  Nat.rec (fun _ a => a) fun _ next x a =>
    let y := step digits body x
    next (if twice then step digits body y else y) (a + (hi &&& (hi - marked digits x)))

private theorem drive_eq (t : Bool) (digits body lo : Nat) (n x a : Nat) :
    drive t digits body (lo*D) n x (a*D) = scan t digits body lo (lo*D) n x a * D := by
  induction n generalizing x a with
  | zero => rfl
  | succ n ih =>
    simp only [drive,scan]
    rw [aligned, ← Nat.add_mul]
    apply ih

/-- A lane checks an arithmetic progression. Adding modulo the lane radix minus one
    adds all lanes, and the tile size bounds the sum strictly below the modulus. -/
def tile (t : Bool) (l w k : Nat) :=
  let mask := spread l
  (drive t (mask*ones) (mask*(D-1)) (mask*D) w
    (seeds l (mp 31 k) (mp 31 (w*stride t))) 0 >>> 512) % (B-1)

private theorem len_line (n k g : Nat) : (line n k g).length = n := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih => simp [line,ih]

private theorem len_cover (n s : Nat) (xs : List Nat) : (cover s n xs).length = n*xs.length := by
  induction n generalizing xs with
  | zero => simp [cover]
  | succ n ih => simp [cover,ih,Nat.succ_mul,Nat.add_comm]

private theorem mem_line (n k g i : Nat) (h : i < n) : k+g*i ∈ line n k g := by
  induction n generalizing k i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => simp [line]
    | succ i =>
      apply List.mem_cons_of_mem
      simpa [Nat.mul_succ,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using ih (k+g) i (by omega)

private theorem mem_cover (s n k i : Nat) (xs : List Nat) (h : k ∈ xs) (hi : i<n) :
    k+s*i ∈ cover s n xs := by
  induction n generalizing xs k i with
  | zero => omega
  | succ n ih =>
    rw [cover, List.mem_append]
    cases i with
    | zero => simpa using Or.inl h
    | succ i =>
      right
      have h' : k+s ∈ xs.map (·+s) := List.mem_map_of_mem h
      simpa [Nat.mul_succ,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using ih (k+s) i _ h' (by omega)

def domain (t : Bool) (a b : Nat) :=
  (Finset.Ico a b).filter fun k => k%stride t = (if t then 1 else 0) ∧ good k = true

def Bound (t : Bool) (a b c : Nat) := (domain t a b).card ≤ c

private theorem merge {t : Bool} {a b c x y : Nat}
    (h : Bound t a b x) (j : Bound t b c y) : Bound t a c (x+y) := by
  have inc : domain t a c ⊆ domain t a b ∪ domain t b c := by
    intro k hk
    obtain ⟨hi,p⟩ := Finset.mem_filter.mp hk
    obtain ⟨l,r⟩ := Finset.mem_Ico.mp hi
    by_cases hc : k < b
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨l,hc⟩,p⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega,r⟩,p⟩)
  exact (Finset.card_le_card inc).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add h j))

set_option maxRecDepth 3000 in
private theorem certify (t : Bool) (l w k c : Nat) (hk : k<2^31)
    (hw : w*stride t < 2^31) (hs : w*l < B-1)
    (hp : k%stride t = (if t then 1 else 0))
    (ok : tile t l w k = c) : Bound t k (k+w*l*stride t) c := by
  let s := stride t
  let xs := line l k (w*s)
  let all := cover s w xs
  have len : xs.length = l := len_line _ _ _
  have inc : domain t k (k+w*l*s) ⊆ (all.filter good).toFinset := by
    intro j hj
    obtain ⟨hi,phase,gd⟩ := Finset.mem_filter.mp hj
    obtain ⟨lo,up⟩ := Finset.mem_Ico.mp hi
    have pe : j%s=k%s := phase.trans hp.symm
    let v := (j-k)/s
    have hspos : 0<s := by cases t <;> decide
    have ej : j = k+s*v := by
      rw [show s*v=j-k from Nat.mul_div_cancel' ((Nat.modEq_iff_dvd' lo).mp pe.symm)]
      omega
    have vlt : v < w*l := by
      apply Nat.lt_of_mul_lt_mul_left (a:=s)
      rw [Nat.mul_comm s (w*l)]
      omega
    have hwp : w>0 := by cases w <;> simp_all
    have hl : v/w < l := by apply (Nat.div_lt_iff_lt_mul hwp).mpr; rwa [Nat.mul_comm]
    have hx := mem_line l k (w*s) (v/w) hl
    have mem := mem_cover s w _ (v%w) xs hx (Nat.mod_lt _ hwp)
    have eq : k+w*s*(v/w)+s*(v%w) = j := by
      calc
        _ = k+s*(v%w+w*(v/w)) := by ring
        _ = j := by rw [Nat.mod_add_div, ← ej]
    exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨eq ▸ mem, gd⟩)
  have ca : (domain t k (k+w*l*s)).card ≤ all.countP good := by
    rw [List.countP_eq_length_filter]
    exact (Finset.card_le_card inc).trans (List.toFinset_card_le _)
  have num := scan_sound t w xs 0
  simp only [len,Nat.zero_add] at num
  have eq : tile t l w k = all.countP good := by
    simp only [tile]
    rw [show (0:Nat) = 0*D by simp, drive_eq, Nat.shiftRight_eq_div_pow]
    change (_ * D / D) % (B-1) = _
    rw [Nat.mul_div_cancel _ (by decide +kernel : 0<D)]
    simp only [spread_ok, ← rep_factor]
    rw [mp_ok _ _ hk, mp_ok _ _ hw, seed_correct]
    change _ = all.countP good % (B-1) at num
    rw [num, Nat.mod_eq_of_lt]
    apply lt_of_le_of_lt List.countP_le_length
    simpa [all,len_cover,len] using hs
  exact ca.trans (by omega)

def series (t : Bool) (l w : Nat) : List Nat → Nat → Prop
  | [], _ => True
  | c::cs, k => tile t l w k = c ∧ series t l w cs (k+w*l*stride t)

private theorem series_bound (t : Bool) (l w : Nat) (cs : List Nat) (k : Nat)
    (hw : w*stride t < 2^31) (hs : w*l < B-1)
    (hk : k+cs.length*(w*l*stride t) < 2^31) (hp : k%stride t = (if t then 1 else 0))
    (ok : series t l w cs k) : Bound t k (k+cs.length*(w*l*stride t)) cs.sum := by
  induction cs generalizing k with
  | nil => simp [Bound,domain]
  | cons c cs ih =>
    obtain ⟨head,tail⟩ := ok
    let jump := w*l*stride t
    have up : k+(cs.length+1)*jump < 2^31 := hk
    rw [Nat.add_mul, Nat.one_mul] at up
    have h1 := certify t l w k c (by omega) hw hs hp head
    have ph : (k+jump)%stride t = (if t then 1 else 0) := by
      dsimp [jump]
      rwa [Nat.add_mul_mod_self_right]
    have h2 := ih (k+jump) (by change k+jump+cs.length*jump < _; omega) ph tail
    have out := merge h1 h2
    change Bound t k (k+(cs.length+1)*jump) (c+cs.sum)
    rw [Nat.add_mul, Nat.one_mul, Nat.add_comm (cs.length*jump), ← Nat.add_assoc]
    exact out

private theorem absent_of_digits (d x : Nat) (h : ∀ i < d, x/10^i%10 ≠ 7) : absent d x := by
  induction d generalizing x with
  | zero => rfl
  | succ d ih =>
    change (decide (x%10 ≠ 7) && absent d (x/10)) = true
    rw [Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨by simpa using h 0 (by omega), ih _ ?_⟩
    intro i hi
    simpa only [Nat.div_div_eq_div_mul, pow_succ'] using h (i+1) (by omega)

private theorem finish (t : Bool) (a b c : Nat) (hb : 1000000000 < b)
    (ha : ∀ k : Nat, 40000 ≤ k → k%stride t = (if t then 1 else 0) → a ≤ k)
    (hc : Bound t a b c) :
    ((Finset.Icc 40000 1000000000).filter fun k =>
      k%stride t = (if t then 1 else 0) ∧ ∀ i : Fin 128, 3^k / 10^i.val % 10 ≠ 7).card ≤ c := by
  apply (Finset.card_le_card (t:=domain t a b) ?_).trans hc
  intro k hk
  obtain ⟨hi,phase,ds⟩ := Finset.mem_filter.mp hk
  obtain ⟨lo,up⟩ := Finset.mem_Icc.mp hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨ha _ lo phase, by omega⟩,phase,
    absent_of_digits _ _ (fun i hi => ds ⟨i,hi⟩)⟩



private def totals0 : List Nat := [
  0,1,0,1,0,0,0,0,0,0,0,0,1,0,1,0,0,0,0,0,0,1,0,0,0,0,2,0,1,0,0,0,0,0,0,0,0,1,1,0,0,0,0,2,0,0,0,0,
  0,1,1,1,0,0,0,2,0,0,0,1,0,0,1,1,0,0,1,0,1,0,1,0,1,2,0,0,0,0,0,1,1,2,1,0,0,0,0,0,0,0,0,0,1,0,0,0,
  0,0,1,1,0,0,0,1,0,0,1,1,0,0,0,0,0,0,0,0,0,2,0,0,0,1,0,1,1,0,2,1,0,0,0,0,0,2,0,1,0,0,1,1,0,0,0,0,
  0,1,1,0,0,4,1,0,2,0,0,1,0,0,0,0,1,0,2,1,0,1,0,2,0,0,1,1,1,0,0,0,0,0,0,0,1,0,1,0,0,1,0,0,0,1,2,1,
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,2,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,1,1,0,1,0,0,0,1,0,1,0,
  1,0,2,0,0,0,1,0,0,1,1,0,1,0,1,1,0,0,0,0,0,1,0,0,3,1,0,1,0,0,0,1,2,1,0,4,0,2,0,2,0,1,0,1,1,1,0,1,
  1,0,0,1,0,0,0,0,0,0,0,0,0,2,0,1,0,0,1,1,1,1,0,1,0,1,1,0,0,0,0,0,0,1,0,0,0,0,1,0,1,0,0,0,1,0,0,0,
  0,1,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,1,1,0,0,1,0,0,1,0,0,1,0,1,1,1,1,0,0,1,0,0,1,1,0,0,0,0,0,1,0,0,
  0,0,1,0,0,0,0,1,1,0,0,0,0,0,0,1,1,0,0,0,0,0,0,2,1,0,0,1,0,0,1,0,0,1,0,0,1,0,1,0,0,0,0,0,1,0,1,0,
  0,0,0,0,1,1,0,1,1,0,0,0,0,0,0,0,0,0,0,0,0,1,1,0,1,0,0,1,0,0,0,0,0,1,3,0,0,0,1,1,1,0,0,1,0,1,1,0,
  1,0,0,1,0,0,1,0,1,0,0,0,0,1,0,0,0,1,1,0,0,0,0,0,0,1,0,0,0,0,0,0,0,1,2,1,1,0,1,1,0,0,0,0,0,0,1,1,
  0,0,1,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,1,0,1,1,0,0,0,1,0,1,0,1,0,2,0,0,0,0,1,0,0,0,0,0,0,1,0,
  0,0,0,0,0,0,0,0,0,0,2,0,0,0,0,0,0,0,0,2,0,1,0,0,0,0,1,0,2,0,0,1,0,0,2,0,0,0,0,0,0,1,0,0,1,0,0,0,
  0,1,0,0,1,0,0,0,1,0,0]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
private theorem checked0 : series true 384 512 totals0 40001 := by
  iterate 635
    refine And.intro ?_ ?_
    · decide +kernel
  trivial

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
private theorem range0 : Bound true 40001 499424321 227 := by
  exact series_bound true 384 512 totals0 40001 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) checked0

private def totals1 : List Nat := [
  0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,2,0,1,0,0,1,0,1,0,1,0,1,0,0,0,0,1,1,0,1,0,0,0,0,
  0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,1,1,0,0,0,0,1,0,0,1,0,0,0,0,0,0,1,0,0,
  0,1,0,0,0,0,1,0,1,3,0,1,0,0,0,1,0,0,0,0,0,0,0,1,0,1,0,0,2,0,0,0,0,0,0,1,0,0,1,0,0,0,0,0,1,1,0,0,
  0,1,0,1,0,0,2,0,0,1,0,0,1,1,0,0,0,1,1,1,1,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,1,0,
  0,0,0,0,0,1,0,0,0,1,0,0,1,0,0,0,0,0,1,0,0,0,0,1,1,0,0,0,0,2,0,0,0,0,0,1,0,0,1,0,0,0,1,0,0,1,0,0,
  0,0,0,0,1,1,0,0,0,0,0,3,1,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,1,0,0,1,0,0,0,0,0,0,1,0,0,0,
  1,1,0,1,1,0,0,0,1,0,0,1,0,0,0,0,1,0,2,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,1,0,0,0,0,0,1,0,2,0,1,0,
  1,0,0,0,1,0,0,1,0,0,1,0,0,0,1,0,0,1,0,1,1,0,0,1,1,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,1,0,1,1,1,1,0,1,
  1,0,0,0,1,0,0,1,0,1,1,1,0,0,0,0,0,0,0,1,1,0,0,0,0,0,1,0,0,1,0,1,0,0,1,0,0,0,0,1,0,1,0,0,0,0,0,0,
  0,1,0,0,0,0,0,0,0,1,1,1,1,0,0,0,0,0,0,0,2,0,1,0,0,1,0,0,1,0,0,1,0,0,0,0,0,0,2,0,0,1,1,0,0,0,1,0,
  1,0,0,0,0,1,0,0,0,0,0,0,0,0,0,1,1,0,0,0,1,1,0,0,0,1,1,1,0,0,1,0,0,0,0,0,0,0,1,0,0,0,1,0,2,0,0,0,
  1,0,1,0,2,0,1,0,2,0,2,0,1,1,0,0,1,2,1,0,1,0,0,1,1,0,0,0,2,0,0,0,0,0,0,2,1,0,1,0,0,0,0,1,0,0,0,0,
  0,1,0,1,1,0,0,0,1,1,0,1,0,0,0,0,1,2,0,1,0,1,0,0,1,1,0,0,1,0,2,2,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,
  0,0,0,0,0,2,1,0,1,0,2,0]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
private theorem checked1 : series true 384 512 totals1 499424321 := by
  iterate 636
    refine And.intro ?_ ?_
    · decide +kernel
  trivial

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
private theorem range1 : Bound true 499424321 999595073 197 := by
  exact series_bound true 384 512 totals1 499424321 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) checked1

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
private theorem part2 : Bound true 999595073 999998529 0 :=
  certify true 197 512 999595073 0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 16000000 in
private theorem part3 : Bound true 999998529 1000000001 0 :=
  certify true 1 368 999998529 0 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

private theorem batch : Bound true 40001 1000000001 424 := (merge range0 (merge range1 (merge part2 part3)))

end DecimalOrbit

theorem OMA.solution : OMA.R_oeis_a131615_R1_H1_R1.H2 := by
  exact DecimalOrbit.finish true 40001 1000000001 424 (by decide) (by intro k lo hp; change k%4 = 1 at hp; omega) DecimalOrbit.batch
