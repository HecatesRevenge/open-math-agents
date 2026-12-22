import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1

-- Step `Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H4.R1.H1.R1.H2`, first proved by @skhakim. Its statement is the merged step
-- `Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H4.R1.H1` (proofs/Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H4.R1.H1.lean by @saphitv)
-- with 1 more hypothesis, so that proof is copied below unchanged (its final theorem renamed) and applied.

-- Credit: @fastnormal1 for the finite clause encoding and Lean resolution verifier.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/99fadacd13a361230271adf615f194aaa5de7da2/proofs/Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R1.H3.R1.H1.lean (via LTS Wiki)

/-!
# A packet case by compact linear resolution

We assume a packet table on sixteen labels with the fixed values listed in `pins`,
and that the table has no cup-cap witness. These assumptions give a set of clauses
over the variables `turn a b c` (the value `h a b c`): the packet stripes, no positive
five-chain, no negative six-chain, no (4,4) witness, no (3,5) witness, and the pins.

Every clause is named by a 28-bit code and rebuilt by `premise`; `premise_sat` proves
it once for all codes. Clauses are pairs of bit masks. The certificate is a stream of
references: each derived clause is the linear resolvent of the clauses it names, and is
computed by the kernel, not stored. Derived clauses live in a binary trie. The last
derived clause must be empty.
-/

namespace CC8

abbrev Lit := Nat × Bool
abbrev Clause := List Lit

def flip (l : Lit) : Lit := (l.1, !l.2)
def Holds (v : Nat → Bool) (l : Lit) : Prop := v l.1 = l.2
def Sat (v : Nat → Bool) (c : Clause) : Prop := ∃ l ∈ c, Holds v l

abbrev P := Fin 16
abbrev Table := P → P → P → Bool

def turn (a b c : P) : Nat := 256*a.val + 16*b.val + c.val
def digit (n : Nat) : P := ⟨n%16, Nat.mod_lt _ (by decide)⟩
def value (g : Table) (n : Nat) : Bool := g (digit (n/256)) (digit (n/16)) (digit n)
def lt (x y : P) : Bool := Nat.blt x.val y.val

theorem lt_sound {x y : P} (h : lt x y = true) : x < y :=
  @Nat.le_of_ble_eq_true (x.val + 1) y.val h

theorem value_turn (g : Table) (a b c : P) : value g (turn a b c) = g a b c := by
  have ha := a.isLt; have hb := b.isLt; have hc := c.isLt
  unfold value turn
  congr 1 <;> apply Fin.ext <;> simp only [digit] <;> omega

def stripe (x y z : Nat) : List Clause :=
  [[(x,false),(y,true),(z,false)],[(x,true),(y,false),(z,true)]]

def quads (a b c d : P) : List Clause :=
  let x := turn a b c; let y := turn a b d; let z := turn a c d; let w := turn b c d
  stripe x y z ++ stripe x y w ++ stripe x z w ++ stripe y z w

def trueRow : Clause := [(0,true),(0,false)]

def pins : List Clause :=
  [[(1656, false)],
   [(1929, false)],
   [(1383, true)],
   [(2202, true)],
   [(3294, false), (2748, false)],
   [(3294, false)],
   [(1691, true)],
   [(291, false), (3038, false)],
   [(291, false)],
   [(1931, false)],
   [(1385, true)],
   [(3038, true)]]

def premise (code : Nat) : Clause :=
  let tag := code % 16
  let a := digit (code >>> 4)
  let b := digit (code >>> 8)
  let c := digit (code >>> 12)
  let d := digit (code >>> 16)
  let e := digit (code >>> 20)
  let f := digit (code >>> 24)
  if Nat.beq tag 15 then pins[code/16]?.getD trueRow
  else if Nat.blt tag 8 then
    (if lt a b && (lt b c && lt c d) then (quads a b c d)[tag]?.getD trueRow else trueRow)
  else if Nat.beq tag 8 then
    (if lt a b && (lt b c && (lt c d && lt d e)) then
      [(turn a b c,false),(turn b c d,false),(turn c d e,false)] else trueRow)
  else if Nat.beq tag 9 then
    (if lt a b && (lt b c && (lt c d && (lt d e && lt e f))) then
      [(turn a b c,true),(turn b c d,true),(turn c d e,true),(turn d e f,true)] else trueRow)
  else if Nat.beq tag 10 then
    (if lt a b && (lt b c && (lt c d && (lt a e && (lt e f && lt f d)))) then
      [(turn a b c,false),(turn b c d,false),(turn a e f,true),(turn e f d,true)] else trueRow)
  else if Nat.beq tag 11 then
    (if lt a b && (lt b c && (lt a d && (lt d e && (lt e f && lt f c)))) then
      [(turn a b c,false),(turn a d e,true),(turn d e f,true),(turn e f c,true)] else trueRow)
  else trueRow

theorem trueRow_sat (v) : Sat v trueRow := by
  cases h : v 0 <;> simp_all [Sat, Holds, trueRow]

theorem read_sat {v} {db : List Clause} (hm : ∀ c ∈ db, Sat v c) (i : Nat) :
    Sat v (db[i]?.getD trueRow) := by
  cases h : db[i]? with
  | none => exact trueRow_sat v
  | some c => exact hm c (List.mem_of_getElem? h)

def Packet (g : Table) : Prop := ∀ a b c d : P, a < b → b < c → c < d →
    (g a b c = g a b d ∧ g a b d = g a c d) ∨
    (g a b c = g a b d ∧ g a c d = g b c d) ∨
    (g a b d = g a c d ∧ g a c d = g b c d)

theorem quads_sat {g : Table} (hp : Packet g) {a b c d : P} (ab : a < b) (bc : b < c)
    (cd : c < d) : ∀ r ∈ quads a b c d, Sat (value g) r := by
  have pa := hp a b c d ab bc cd
  intro r h
  simp only [quads, stripe, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at h
  revert pa
  rcases h with h|h|h|h|h|h|h|h <;> subst r <;>
    simp only [Sat, Holds, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp,
      exists_eq_left, value_turn] <;>
    cases g a b c <;> cases g a b d <;> cases g a c d <;> cases g b c d <;> first | decide | simp

theorem clause_of {v : Nat → Bool} {c : Clause} (h : (∀ l ∈ c, v l.1 = !l.2) → False) :
    Sat v c := by
  refine Classical.byContradiction fun hn => h ?_
  intro l hl
  obtain ⟨i, t⟩ := l
  have hne : v i ≠ t := fun e => hn ⟨(i, t), hl, e⟩
  cases hv : v i <;> cases t <;> first | rfl | exact absurd hv hne

theorem premise_sat {g : Table} (hp : Packet g) (hg : ∀ r ∈ pins, Sat (value g) r)
    (n5 : ∀ a b c d e : P, a < b → b < c → c < d → d < e →
      ¬ (g a b c = true ∧ g b c d = true ∧ g c d e = true))
    (n6 : ∀ a b c d e f : P, a < b → b < c → c < d → d < e → e < f →
      ¬ (g a b c = false ∧ g b c d = false ∧ g c d e = false ∧ g d e f = false))
    (n44 : ∀ a b x y u v : P, a < x → x < y → y < b → a < u → u < v → v < b →
      ¬ (g a x y = true ∧ g x y b = true ∧ g a u v = false ∧ g u v b = false))
    (n35 : ∀ a b x u v w : P, a < x → x < b → a < u → u < v → v < w → w < b →
      ¬ (g a x b = true ∧ g a u v = false ∧ g u v w = false ∧ g v w b = false))
    (code : Nat) : Sat (value g) (premise code) := by
  unfold premise
  dsimp only
  split
  · exact read_sat hg _
  split
  · split
    next h =>
      simp only [Bool.and_eq_true] at h
      exact read_sat (quads_sat hp (lt_sound h.1) (lt_sound h.2.1) (lt_sound h.2.2)) _
    next => exact trueRow_sat _
  split
  · split
    next h =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨h1, h2, h3, h4⟩ := h
      apply clause_of; intro hc; apply n5 _ _ _ _ _ (lt_sound h1) (lt_sound h2) (lt_sound h3) (lt_sound h4)
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        value_turn, Bool.not_false] at hc
      exact hc
    next => exact trueRow_sat _
  split
  · split
    next h =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨h1, h2, h3, h4, h5⟩ := h
      apply clause_of; intro hc; apply n6 _ _ _ _ _ _ (lt_sound h1) (lt_sound h2) (lt_sound h3) (lt_sound h4) (lt_sound h5)
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        value_turn, Bool.not_true] at hc
      exact hc
    next => exact trueRow_sat _
  split
  · split
    next h =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
      apply clause_of; intro hc; apply n44 _ _ _ _ _ _ (lt_sound h1) (lt_sound h2) (lt_sound h3) (lt_sound h4) (lt_sound h5) (lt_sound h6)
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        value_turn, Bool.not_true, Bool.not_false] at hc
      exact hc
    next => exact trueRow_sat _
  split
  · split
    next h =>
      simp only [Bool.and_eq_true] at h
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
      apply clause_of; intro hc; apply n35 _ _ _ _ _ _ (lt_sound h1) (lt_sound h2) (lt_sound h3) (lt_sound h4) (lt_sound h5) (lt_sound h6)
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        value_turn, Bool.not_true, Bool.not_false] at hc
      exact hc
    next => exact trueRow_sat _
  exact trueRow_sat _

/-! ## Clauses as bit masks -/

/-- A clause: bit `i` of `p` is the literal `value i`, bit `i` of `q` is its negation. -/
structure Cl where
  p : Nat
  q : Nat

def CSat (g : Table) (c : Cl) : Prop :=
  ∃ i, (c.p.testBit i = true ∧ value g i = true) ∨ (c.q.testBit i = true ∧ value g i = false)

def taut : Cl := ⟨1, 1⟩

theorem taut_sat (g : Table) : CSat g taut := by
  cases h : value g 0
  · exact ⟨0, Or.inr ⟨by decide, h⟩⟩
  · exact ⟨0, Or.inl ⟨by decide, h⟩⟩

theorem tb_or (x y i : Nat) : (Nat.lor x y).testBit i = (x.testBit i || y.testBit i) :=
  Nat.testBit_or x y i

theorem tb_and (x y i : Nat) : (Nat.land x y).testBit i = (x.testBit i && y.testBit i) :=
  Nat.testBit_and x y i

theorem tb_one (u i : Nat) : (Nat.shiftLeft 1 u).testBit i = decide (u = i) := by
  show (1 <<< u).testBit i = _
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]

def addLit (c : Cl) (l : Lit) : Cl :=
  cond l.2 ⟨Nat.lor c.p (Nat.shiftLeft 1 l.1), c.q⟩ ⟨c.p, Nat.lor c.q (Nat.shiftLeft 1 l.1)⟩

def ofClause : Clause → Cl
  | [] => ⟨0, 0⟩
  | l :: ls => addLit (ofClause ls) l

theorem addLit_mono {g : Table} {c : Cl} (l : Lit) (h : CSat g c) : CSat g (addLit c l) := by
  obtain ⟨i, hi⟩ := h
  obtain ⟨x, t⟩ := l
  refine ⟨i, ?_⟩
  cases t
  · show ((c.p).testBit i = true ∧ _) ∨ ((Nat.lor c.q (Nat.shiftLeft 1 x)).testBit i = true ∧ _)
    rw [tb_or]
    rcases hi with h | h
    · exact Or.inl h
    · exact Or.inr ⟨by rw [h.1]; rfl, h.2⟩
  · show ((Nat.lor c.p (Nat.shiftLeft 1 x)).testBit i = true ∧ _) ∨ ((c.q).testBit i = true ∧ _)
    rw [tb_or]
    rcases hi with h | h
    · exact Or.inl ⟨by rw [h.1]; rfl, h.2⟩
    · exact Or.inr h

theorem addLit_hit {g : Table} (c : Cl) (l : Lit) (h : Holds (value g) l) : CSat g (addLit c l) := by
  obtain ⟨x, t⟩ := l
  refine ⟨x, ?_⟩
  unfold Holds at h
  cases t
  · show ((c.p).testBit x = true ∧ _) ∨ ((Nat.lor c.q (Nat.shiftLeft 1 x)).testBit x = true ∧ _)
    rw [tb_or, tb_one]
    exact Or.inr ⟨by simp, h⟩
  · show ((Nat.lor c.p (Nat.shiftLeft 1 x)).testBit x = true ∧ _) ∨ ((c.q).testBit x = true ∧ _)
    rw [tb_or, tb_one]
    exact Or.inl ⟨by simp, h⟩

theorem ofClause_sat {g : Table} : ∀ (cl : Clause), Sat (value g) cl → CSat g (ofClause cl) := by
  intro cl
  induction cl with
  | nil => intro h; obtain ⟨_, hl, _⟩ := h; exact absurd hl List.not_mem_nil
  | cons l ls ih =>
    intro h
    obtain ⟨x, hx, hv⟩ := h
    show CSat g (addLit (ofClause ls) l)
    rcases List.mem_cons.mp hx with e | hx'
    · subst e; exact addLit_hit _ _ hv
    · exact addLit_mono l (ih ⟨x, hx', hv⟩)

/-! ## Resolution on masks -/

theorem pow2_of_and_pred : ∀ R : Nat, R ≠ 0 → R &&& (R - 1) = 0 → ∃ u, R = 2 ^ u := by
  intro R
  induction R using Nat.strongRecOn with
  | ind R ih =>
    intro h0 h
    rcases Nat.mod_two_eq_zero_or_one R with hk | hk
    · have hR : R = 2 * (R / 2) := by omega
      have hk0 : R / 2 ≠ 0 := by omega
      have : (R / 2) &&& (R / 2 - 1) = 0 := by
        apply Nat.eq_of_testBit_eq; intro i
        have := congrArg (fun x => x.testBit (i + 1)) h
        simp only [Nat.testBit_and, Nat.zero_testBit] at this ⊢
        rw [Nat.testBit_succ, Nat.testBit_succ] at this
        rwa [show (R - 1) / 2 = R / 2 - 1 by omega] at this
      obtain ⟨u, hu⟩ := ih (R / 2) (by omega) hk0 this
      exact ⟨u + 1, by rw [hR, hu, Nat.pow_succ]; omega⟩
    · have : R / 2 = 0 := by
        apply Nat.eq_of_testBit_eq; intro i
        have := congrArg (fun x => x.testBit (i + 1)) h
        simp only [Nat.testBit_and, Nat.zero_testBit] at this ⊢
        rw [Nat.testBit_succ, Nat.testBit_succ] at this
        rw [show (R - 1) / 2 = R / 2 by omega] at this
        simpa using this
      exact ⟨0, by omega⟩

/-- the lowest set bit -/
def low (c : Nat) : Nat := Nat.xor c (Nat.land c (Nat.sub c 1))
/-- `x` is a power of two inside `c` -/
def single (c x : Nat) : Bool :=
  Nat.beq (Nat.land x (Nat.sub x 1)) 0 && (!Nat.beq x 0 && Nat.beq (Nat.land c x) x)
/-- `a` without the bits of `x` -/
def drop (a x : Nat) : Nat := Nat.xor a (Nat.land a x)

theorem tb_drop (a x i : Nat) : (drop a x).testBit i = (a.testBit i && !x.testBit i) := by
  show (a ^^^ (a &&& x)).testBit i = _
  simp only [Nat.testBit_xor, Nat.testBit_and]
  cases a.testBit i <;> cases x.testBit i <;> rfl

theorem single_bit {c x : Nat} (h : single c x = true) : ∃ u, x = 2 ^ u ∧ c.testBit u = true := by
  unfold single at h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨h1, h2, h3⟩ := h
  have hx0 : x ≠ 0 := fun e => by rw [e] at h2; exact absurd h2 (by decide)
  obtain ⟨u, hu⟩ := pow2_of_and_pred x hx0 (Nat.eq_of_beq_eq_true h1)
  refine ⟨u, hu, ?_⟩
  have h3' : Nat.land c x = x := Nat.eq_of_beq_eq_true h3
  have := congrArg (fun y => y.testBit u) h3'
  simp only [tb_and, hu, Nat.testBit_two_pow_self, Bool.and_true] at this
  exact this

/-- resolve on a variable that is positive in the first clause and negative in the second -/
theorem resolve_core {g : Table} {ap aq bp bq u : Nat} (_hau : ap.testBit u = true)
    (_hbu : bq.testBit u = true) (ha : CSat g ⟨ap, aq⟩) (hb : CSat g ⟨bp, bq⟩) :
    CSat g ⟨Nat.lor (drop ap (2 ^ u)) bp, Nat.lor aq (drop bq (2 ^ u))⟩ := by
  cases hv : value g u
  · obtain ⟨i, h | h⟩ := ha
    · have hi : u ≠ i := fun e => by subst e; rw [hv] at h; exact Bool.false_ne_true h.2
      refine ⟨i, Or.inl ⟨?_, h.2⟩⟩
      show (Nat.lor (drop ap (2 ^ u)) bp).testBit i = true
      rw [tb_or, tb_drop, Nat.testBit_two_pow, h.1]; simp [hi]
    · refine ⟨i, Or.inr ⟨?_, h.2⟩⟩
      show (Nat.lor aq (drop bq (2 ^ u))).testBit i = true
      rw [tb_or, h.1]; rfl
  · obtain ⟨i, h | h⟩ := hb
    · refine ⟨i, Or.inl ⟨?_, h.2⟩⟩
      show (Nat.lor (drop ap (2 ^ u)) bp).testBit i = true
      rw [tb_or, h.1, Bool.or_true]
    · have hi : u ≠ i := fun e => by subst e; rw [hv] at h; exact Bool.false_ne_true h.2.symm
      refine ⟨i, Or.inr ⟨?_, h.2⟩⟩
      show (Nat.lor aq (drop bq (2 ^ u))).testBit i = true
      rw [tb_or, tb_drop, Nat.testBit_two_pow, h.1]; simp [hi]

/-- Linear resolution step: the first clash, positive in `a` first. No clash keeps `a`. -/
-- The first test reads all four masks, so the kernel evaluates them here and no chain of
-- unevaluated clauses builds up.
def resolve (a b : Cl) : Cl :=
  let c1 := Nat.land a.p b.q
  let c2 := Nat.land a.q b.p
  cond (Nat.beq (Nat.lor c1 c2) 0) a
    (cond (Nat.beq c1 0)
      (let x := low c2
       cond (single c2 x) ⟨Nat.lor (drop b.p x) a.p, Nat.lor b.q (drop a.q x)⟩ taut)
      (let x := low c1
       cond (single c1 x) ⟨Nat.lor (drop a.p x) b.p, Nat.lor a.q (drop b.q x)⟩ taut))

theorem resolve_sound {g : Table} {a b : Cl} (ha : CSat g a) (hb : CSat g b) :
    CSat g (resolve a b) := by
  obtain ⟨ap, aq⟩ := a
  obtain ⟨bp, bq⟩ := b
  unfold resolve
  dsimp only
  cases Nat.beq (Nat.lor (Nat.land ap bq) (Nat.land aq bp)) 0
  case true => exact ha
  cases Nat.beq (Nat.land ap bq) 0
  · cases hs : single (Nat.land ap bq) (low (Nat.land ap bq))
    · exact taut_sat g
    · obtain ⟨u, hu, hcu⟩ := single_bit hs
      show CSat g ⟨Nat.lor (drop ap (low (Nat.land ap bq))) bp, Nat.lor aq (drop bq (low (Nat.land ap bq)))⟩
      rw [hu]
      rw [tb_and] at hcu
      simp only [Bool.and_eq_true] at hcu
      exact resolve_core hcu.1 hcu.2 ha hb
  · cases hs : single (Nat.land aq bp) (low (Nat.land aq bp))
    · exact taut_sat g
    · obtain ⟨u, hu, hcu⟩ := single_bit hs
      show CSat g ⟨Nat.lor (drop bp (low (Nat.land aq bp))) ap, Nat.lor bq (drop aq (low (Nat.land aq bp)))⟩
      rw [hu]
      rw [tb_and] at hcu
      simp only [Bool.and_eq_true] at hcu
      exact resolve_core hcu.2 hcu.1 hb ha

/-! ## The clause database: a binary trie keyed by `index + 2 ^ D` -/

inductive DB where
  | e : DB
  | n : Cl → DB → DB → DB

def DB.get : DB → Nat → Cl
  | .e, _ => taut
  | .n v l r, k => cond (Nat.beq k 1) v
      (cond (Nat.beq (Nat.land k 1) 0) (DB.get l (Nat.shiftRight k 1)) (DB.get r (Nat.shiftRight k 1)))

/-- A node whose new left (right) child is evaluated before the node is built: the trie never
holds a chain of pending updates. -/
def DB.nl (v : Cl) (l r : DB) : DB :=
  match l with
  | .e => .n v .e r
  | .n a b c => .n v (.n a b c) r

def DB.nr (v : Cl) (l r : DB) : DB :=
  match r with
  | .e => .n v l .e
  | .n a b c => .n v l (.n a b c)

def DB.set : Nat → DB → Nat → Cl → DB
  | 0, t, _, _ => t
  | f + 1, .e, k, x => cond (Nat.beq k 1) (.n x .e .e)
      (cond (Nat.beq (Nat.land k 1) 0) (DB.nl taut (DB.set f .e (Nat.shiftRight k 1) x) .e)
        (DB.nr taut .e (DB.set f .e (Nat.shiftRight k 1) x)))
  | f + 1, .n v l r, k, x => cond (Nat.beq k 1) (.n x l r)
      (cond (Nat.beq (Nat.land k 1) 0) (DB.nl v (DB.set f l (Nat.shiftRight k 1) x) r)
        (DB.nr v l (DB.set f r (Nat.shiftRight k 1) x)))

def Good (g : Table) : DB → Prop
  | .e => True
  | .n v l r => CSat g v ∧ Good g l ∧ Good g r

theorem get_sat {g : Table} : ∀ (t : DB) (k : Nat), Good g t → CSat g (t.get k)
  | .e, _, _ => taut_sat g
  | .n v l r, k, h => by
    have h' : CSat g v ∧ Good g l ∧ Good g r := h
    unfold DB.get
    cases Nat.beq k 1
    · cases Nat.beq (Nat.land k 1) 0
      · exact get_sat r _ h'.2.2
      · exact get_sat l _ h'.2.1
    · exact h'.1

theorem nl_good {g : Table} {v : Cl} {l r : DB} (hv : CSat g v) (hl : Good g l) (hr : Good g r) :
    Good g (DB.nl v l r) := by
  cases l with
  | e => exact ⟨hv, trivial, hr⟩
  | n a b c => exact ⟨hv, hl, hr⟩

theorem nr_good {g : Table} {v : Cl} {l r : DB} (hv : CSat g v) (hl : Good g l) (hr : Good g r) :
    Good g (DB.nr v l r) := by
  cases r with
  | e => exact ⟨hv, hl, trivial⟩
  | n a b c => exact ⟨hv, hl, hr⟩

theorem set_good {g : Table} {x : Cl} (hx : CSat g x) :
    ∀ (f : Nat) (t : DB) (k : Nat), Good g t → Good g (DB.set f t k x)
  | 0, t, _, ht => ht
  | f + 1, .e, k, _ => by
    unfold DB.set
    cases Nat.beq k 1
    · cases Nat.beq (Nat.land k 1) 0
      · exact nr_good (taut_sat g) trivial (set_good hx f .e _ trivial)
      · exact nl_good (taut_sat g) (set_good hx f .e _ trivial) trivial
    · exact (⟨hx, trivial, trivial⟩ : CSat g x ∧ True ∧ True)
  | f + 1, .n v l r, k, h => by
    have h' : CSat g v ∧ Good g l ∧ Good g r := h
    unfold DB.set
    cases Nat.beq k 1
    · cases Nat.beq (Nat.land k 1) 0
      · exact nr_good h'.1 h'.2.1 (set_good hx f r _ h'.2.2)
      · exact nl_good h'.1 (set_good hx f l _ h'.2.1) h'.2.2
    · exact (⟨hx, h'.2.1, h'.2.2⟩ : CSat g x ∧ Good g l ∧ Good g r)

/-! ## The certificate stream

A block is a number whose top set bit marks its end. Tokens are read low bits first, as groups of six
bits: five value bits and a continuation bit. Token 0 ends a derived clause, token 1 is a new premise
whose 28-bit code follows, token `v + 1` refers to the entry `v` places back. -/

def rdv : Nat → Nat → Nat → Nat → Nat × Nat
  | 0, s, v, _ => (v, s)
  | f + 1, s, v, sh =>
    cond (Nat.beq (Nat.land s 32) 0)
      (Nat.lor v (Nat.shiftLeft (Nat.land s 31) sh), Nat.shiftRight s 6)
      (rdv f (Nat.shiftRight s 6) (Nat.lor v (Nat.shiftLeft (Nat.land s 31) sh)) (sh + 5))

-- The test on the resolvent makes the kernel evaluate it at once (a tautology is replaced by `taut`).
def join (acc : Option Cl) (c : Cl) : Option Cl :=
  match acc with
  | none => some c
  | some a =>
    let r := resolve a c
    cond (Nat.beq (Nat.land r.p r.q) 0) (some r) (some taut)

def KEY : Nat := 262144

structure St where
  db : DB
  n : Nat
  acc : Option Cl
  last : Cl

def St.ok (g : Table) (t : St) : Prop :=
  Good g t.db ∧ (∀ c, t.acc = some c → CSat g c) ∧ CSat g t.last

/-- The tokens of one block. -/
def inner : Nat → St → Nat → St
  | 0, t, _ => t
  | f + 1, t, s =>
    cond (Nat.beq s 1) t
      (match rdv 8 s 0 0 with
       | (v, s') =>
         cond (Nat.beq v 0)
           (match t.acc with
            | none => inner f t s'
            | some c => inner f ⟨DB.set 20 t.db (Nat.add t.n KEY) c, t.n + 1, none, c⟩ s')
           (cond (Nat.beq v 1)
             (let c := ofClause (premise (Nat.land s' 268435455))
              inner f ⟨DB.set 20 t.db (Nat.add t.n KEY) c, t.n + 1, join t.acc c, t.last⟩
                (Nat.shiftRight s' 28))
             (inner f ⟨t.db, t.n, join t.acc (DB.get t.db (Nat.add (Nat.sub t.n (Nat.sub v 1)) KEY)),
               t.last⟩ s')))

/-- All blocks. The test on the counter makes the kernel finish a block before the next one. -/
def outer (blk : Nat → Nat) (NB F : Nat) : Nat → Nat → St → St
  | 0, _, t => t
  | f + 1, j, t =>
    cond (Nat.blt j NB)
      (let t' := inner F t (blk j)
       cond (Nat.beq t'.n 0) (outer blk NB F f (j + 1) t') (outer blk NB F f (j + 1) t'))
      t

theorem join_sat {g : Table} {acc : Option Cl} {x : Cl} (ha : ∀ c, acc = some c → CSat g c)
    (hx : CSat g x) : ∀ c, join acc x = some c → CSat g c := by
  intro c h
  cases acc with
  | none => simp only [join, Option.some.injEq] at h; subst h; exact hx
  | some a =>
    simp only [join] at h
    cases hb : Nat.beq (Nat.land (resolve a x).p (resolve a x).q) 0
    · rw [hb] at h; simp only [cond_false, Option.some.injEq] at h; subst h; exact taut_sat g
    · rw [hb] at h; simp only [cond_true, Option.some.injEq] at h; subst h
      exact resolve_sound (ha a rfl) hx

theorem inner_ok {g : Table} (hprem : ∀ code, Sat (value g) (premise code)) :
    ∀ f t s, St.ok g t → St.ok g (inner f t s) := by
  intro f
  induction f with
  | zero => intro t s h; exact h
  | succ f ih =>
    intro t s ht
    obtain ⟨hdb, hacc, hlast⟩ := ht
    rw [inner]
    cases Nat.beq s 1
    · simp only [cond_false]
      generalize rdv 8 s 0 0 = r
      obtain ⟨v, s'⟩ := r
      dsimp only
      cases Nat.beq v 0
      · cases Nat.beq v 1
        · exact ih _ _ ⟨hdb, join_sat hacc (get_sat t.db _ hdb), hlast⟩
        · have hc := ofClause_sat _ (hprem (Nat.land s' 268435455))
          exact ih _ _ ⟨set_good hc _ _ _ hdb, join_sat hacc hc, hlast⟩
      · cases ha : t.acc with
        | none => exact ih _ _ ⟨hdb, hacc, hlast⟩
        | some c =>
          exact ih _ _ ⟨set_good (hacc c ha) _ _ _ hdb, (fun _ h => by cases h), hacc c ha⟩
    · exact ⟨hdb, hacc, hlast⟩

theorem outer_ok {g : Table} (hprem : ∀ code, Sat (value g) (premise code)) (blk : Nat → Nat)
    (NB F : Nat) : ∀ f j t, St.ok g t → St.ok g (outer blk NB F f j t) := by
  intro f
  induction f with
  | zero => intro j t h; exact h
  | succ f ih =>
    intro j t ht
    rw [outer]
    cases Nat.blt j NB
    · exact ht
    · simp only [cond_true]
      have h' := inner_ok hprem F t (blk j) ht
      cases Nat.beq (inner F t (blk j)).n 0
      · exact ih _ _ h'
      · exact ih _ _ h'

def empty (c : Cl) : Bool := match c with
  | ⟨p, q⟩ => Nat.beq p 0 && Nat.beq q 0

def start : St := ⟨.e, 0, none, taut⟩

theorem refute {g : Table} (hprem : ∀ code, Sat (value g) (premise code)) (blk : Nat → Nat)
    (NB F G : Nat) (h : empty (outer blk NB F G 0 start).last = true) : False := by
  have hs := (outer_ok hprem blk NB F G 0 start ⟨trivial, (fun _ h => by cases h), taut_sat g⟩).2.2
  generalize (outer blk NB F G 0 start).last = r at h hs
  obtain ⟨p, q⟩ := r
  simp only [empty, Bool.and_eq_true] at h
  have hp : p = 0 := Nat.eq_of_beq_eq_true h.1
  have hq : q = 0 := Nat.eq_of_beq_eq_true h.2
  subst hp hq
  obtain ⟨i, hi | hi⟩ := hs <;> simp at hi

end CC8

namespace CC8

def blocks : Nat → Nat
  | 0 => 0x42d42ac016d0bf12c0f8008532604016912216a16b16c16d16f13b0a612c584945c45d4d603d44b4f0a71c1bc1cc2c84a82a0575b962a0510b97538043b6dd6010bb5c4bd80ef684c85e450059459859c5a05a45ad22c217125d1260a41350ee0ba12e004c04ec4bc712e005942dc806e06f0700a30ae005883ec5905941a01b04b540fe0ab0dc97580553298e810ec0aa97ca63a0438439838c3904e0013e0f713f1601611621631642c4a82b83e859c5a8372e1601305083a428860632029829c013e13f0b00670680690aa0a707d07b0a5004ec3d04f04f44fc5805842ec84c49c3dc5902e59460107d505989131754ca3b043941f41f82e5d520100652110428028420ab06306407f07d130004d84dc4e04e44e84ec4f0018c8541061b87ca6b05d2e58e8113b13c13e344fc372e12010edb748076dfe9ac10f2fa6321907e9950a4112675ca63a05d3298e8197ca65a044e849c3725d201125120127123128004ac4b04b44ba990c86411310b9654805d72992810fb0fa004942f849849c4a04a44a84afb73ea6c100edc9507fb725a41fedc949042f44a44a81904ac4b04b7fb65da411c4b84bc365d4e0112f12c0065321054c9906c112fa97f65b04018c84c1142a43841902f41943a800fa0fb0fc0fd0fe0ff12006cb87c96b041c848803b72dc1a96321906a5be8ec1fa9631907ea58c241a96f43b0773b2e28100cb943043721d60100c876304484b07dfa9642907ea590e410ac0764218041d90ca01fa9421907d0c84241a9432190616e50a8175c943a041f01981d800e70e80b96428042a060dc854804e85b962a061728ca8128f07621080400e10e30e40b27c3a02e594a010af08752180421d50a01521630b04019484c1542631b07ea5886410b184b962a0400b9527631a041ad0858c2c1fa32109042150860175ca32a0551d8ca8107a002bc1a000000fc10af0b00b10b20b30b40b96328054c9d86c175b963a042f0032a584100ca963041a82a01ac1942c432e596010b4008532404372dd601b97ca6b04372a620106d06b00cb7630403b729410b4681b0371d4a0138190194a06d54c963a041ac37150a010da975805509d86c1076321760b07d8c842410b9732806a5fd8ec1001e1107a07b290c9d86c14c2e5d0e0100b9765040077fa9641907ea590241527641a04c85902c1180072f64320905b643210906a5fd92c10690852108050752961b040069000001f041a41a81ac1b01b41bbfb6a4e41feda949041b80261d8c106f07100a9635042ea50e0100a964507b6a5da4106f85b963a0612e58e810b964380616e592810ba9758042ea5d20106b0084326041b099753219041a8214c82010dc754805d5258ec10854328050c9842c1432961b0500145565c371d4e0175c964a061ee5928161a0c965480421d50e0171950c864165321090421d0ca010843208042108420174c963a054c9842c10dc742807ea584241742961b040000000f04000017c1000006f04000023c1000009f0400002bc100000bf07b73d96c100b8763061ee5968100b9652042e594e0100edcb507d94c86410dcb6580421d4ca0100cb76105d7258e81fedc769040371d501
  | 1 => 0x5d6e5928107312d009c48a87909c89cc9d09d49d89ddf060fedc639044815a87b96b049dc9e09eee9f71ac112030372ea201341cc7a905e1eea5a81a96c43b048a3fb710e41ca93219061db712c1876932b045f72a590e412381a322a0c69c7f32a5886411b10fe10480026426526626726826926a743d06c5b26c26d00edb8405dfdb7639043b61d601131876dc3b05cedc321905d008f898098899114bf6ea52411c3b402a1d8c1876a93b061daa52c11a60ecfdba769045bc7bff2590e4122a1751fc14023cfc96319072a58c641207008dc8e403258cc1c9632190403258d412324c842410ba9658076ebf26c1fdba93907f258c24175a932a045e0617a17c008b08b48bc8c3f2a58e41ca96309045d48c82b421d086011761780ba75480460f60e174b962a05d6d8ca81a96c32b076dbf0ec1180221224225dbfca7a048a29d70cac1db7fc6b07f0c8424100fc6350401fb1b41fc1fd1fe1ff220221fedca3907fb729a41fedca9907fb728241fedca19042abfb729241fedcba904032e8cc100cba0304032e84c10a11ad1f916a1fa1341fb0ca965804032ea44100cba23041d47f21dae8ec1876ba0b061dae86c10edb838043b6e120107b07c17500ba961061dae8ac106f1f7832ba1b047e03881a019dc503c018818e5b290e810e81313c7d03ec1a44886a4217b130204c8a2c4d0c136382b8d2401e417d1e51e61e71e81e912300cb96005f0085424045f87a87ac2e594201647c40194c04113116c1211f20875308046a42a0c87282c112e975ca3b044afb73e8ec1c96fa3b05d770ca81edfc97a043b5d5201006dc6e46e86ec6f06f419c18690c842410064321046fda06706116b85b642a0401b316c1b41b51b61b71b81b91270a054916f1bb1bf0b90770a213f2c5d43c83f41b01b8c0a40a5144f5113e1a3975a63b041ca5f2992810730aa138174327641a050006bc5a06c46c86cc6d039402990d41406985a9213a1a01721a517a201bc2941c04d4c9d84281132961ca0b0469458858c1d44c029c4b86fc01ab1641ac1ad1ae1af1b01b112b341e091671b31b40720a51b706f07a0e11370ef0753c2e5d4a01962ca1b045ec5b43cc6805d41c43b840fd07707907adbfa97a041e81ee5d298ec107d07e006a06ae58f282c1963ca1b0439c1f83a83b05f401a31a51a61a71a81a907b1ab1ac1ad1ae205982e990e01964ca1b042946c0a2cc341c8e7001a00f31a21a31a41a51a660372596010cba9880659328ec11a51a61a71a80edb658044a802a590c100cba43041fa1dae92c11a81c2bc3e5d7290e81fa432190403e99141db6fa4b04199d6d90e813c01730e6174175176177178179a96ca4b07f6e1da4100fedb2043f82905e43b43b6e1601dcedb8a07fb728a410fd0a307e0e1db28ac107a0a40ad122
  | 2 => 0x4be472f33632f22ea37c0682f4229f258e81a97c63b045989a8cd8cc08ac4fb25fd8ec100da4c88af0da8dacdb4db802ea1c0132437137326212d2f4edca76904b9090e10f5a75c63b04994aac8bcdd7d9508641a97c65b04cfc4136137fc961090725fd96c136023900d8cbca9610904c98cf8033f2f836100ba754044e4b88ca552e58e812f90ba5428043ad50a01a54c63b0552a58e81ebfca5a0402ea58c1fca976904bec03352a833633733833933a33b0ba1e50fa0e733d33e3611b71e71e80f30fd0e9008752607fb7246410a6fedc909048cbfb724a412620f1137876c93b061db242c1876c94b061db24ac10652aa26300ca91304188b8821c8420126c3298b246c12216e9d2810a50a30af1240712751e407275527a007632004215082010ba73280509cc4281a73c91b040323326327329742a91b046c8bec4ea12e98a8106670194d00c809ccc88c90c94c981d86c09f423290be2785c1e8380761a1510fa7c02ff3233250730a5067327a7c964a041cc6e549d0c6810664002fe2ff3203212b92ef07632523f00a9652043729ca010dca65804a23e2ed6098421d08201542630b0698f242c114af96321905094c42811f7753a91b04c8802f72f80743552e98e8107500bc0bd0bd81ec1ac680af0689654b72a631a07e590c641f96310904150c420100bac8f8bb4bb8bbcbc0bc45ec1909a0af8bd08b85f42a4032a4cc11ed0aa70be61f729a81429d724ec1a64c93b0418ca101908b01c8accd336ebe5ac11d022a215430a0402e62e82e90be2ed87ba64a04021d51011c01d508c175a632a040150848122300af8b80b84b88b8cb9155c5b9c2e816374a632a045bdcfdba63905c7616e99281748a9f7802ba2bd2be2e03802e9d4812e1174db7f96b058f964309056a7c932a042e9c8601217430a0401d8848123e5884241200259094100764200402af2b02b12b22b32b42b52a12722631311b71c81602bb2a6fedc939045c83729d6010a8271a74c93b047f42e9d0a011fa421760b0402ab2ac2ad2ae2af27b9632109049949ee9f2596812b02b112c75a964a043729d2011ea6542109041f9d2a4ca81f9321090403e58d41db6f93b076fe5968154b632a043b6d5201009f07bc9f49f8a80a84a884b0306138c2a51bf2a812e260064407802e9d4a012670a11e21f8107841c01d01b90009e87b49ec9f09f89fca80c084a8a8ca98e3d80a0687dd5406c114c027906c741881806bc027827a27c27d27e1280622a11720b0101a81ac1b3f2588641754a93b047806ec9bc6f8027527727927a27b12506d449f8a805bc2b46fc01950c4126d3c6f06e729d50e41
  | 3 => 0x50dd0e50eaebb6e2812bf1eb00dcba2061eea1a811eb23100a876104e9c7c9070ab07e47d07e09d9f0064311046e8d9837190a0143700c964507250c864100ca94705bca4321905b365087d87dc7a06b9d3631aa3ba3700108d09109509909d0a10a46fc6e50ad0b4aa0d886ebf10c864100db76104edc6e803f19141edafc4b04ebfb5ff1ac175da43a043b5d4a0100fecff0ff4ff8ffd0810843a4bec3acaac29108cdd109109c032e44c106b1b81ae06d1ba220132144981e85f04d458c3b6d4e012b4532b91b05d6e98e8142600fd8da4fe0fe4fe8fecff09880190c8c13720ee3fd3fe3383ff27a33200ca943043bcbdc3423344176dbe52c113c2a02ae00fc8fd4fd8fe05984e8fe8c2adf943219044e803e5914100fbcea0d88fc0fc4fc8fccfd0fd45a01e310c84241326943210904fd8fe0fe40194c8c11a0876943b04fe87c401d8c9013670e31a00e51bc1bd1aec96f43b05d6a50e8126a13c2e8a7c943a0403e637f3e83e93ea3eb3ec2761ab0eb96580661ee5ac12761ac00b985205f0af859432a07fae50e41876b94b04bd84540150c9013ab054210804e884dc59443448c600ef4cc0ef8efcf80f84f88f8c9b46885bcf98f9cadc988fa49bc5ec6945c4ec9617d1e30a922a0f533a008752205085a632a05212000ca633044ee16e98a8120580eacdf47e031761381ab85a932a046b003b73bb3bd0cefc9c85dbf6dd8a413272f71b113f00edcee4ee83f4590ef8abc4f821d50201546210a0403b23b33b43b63b73b82342ba2626ccaceecaecef8280494284288b845c0598032e4cc100cb92304b845c06da1dae4ec1876b92b04280398390bbc29403b00b9342f003ac3ad3ae3af3b03b13b207823c104f8ed4ed8a988c4ee08f85a87acde05805b0bd06cbf6d8c6410e385b632a042d8a0b900ea4ea8eaceb4eb8ebc8e41d44ecec8ecc8b8ed48ec59c4f7f6d90e4136c1681ae1f5f96421907259086410be0e12280ec0f90e000e94be0e98e9cea0ea4ea8eacbe40190c881348d0eb0eb49f8ec002590d411371bb2351613753671a936516337a36f3200bb37b0084324049c3298c86412712c690d00c643504031951411c3d45e4ca74c63b041801a05fdd5298ec12cb8950a586c1602ea55201ca9f65b0403793322ec37a37b37c37d37f2ed26700ba87704cd0e80e909a04b3f6dd864117afdb7609045f3f18c82412f2243c45d9d2a58e817ff2a58641fca960905c0b9610805136a2f7321960b072a7d8ec10ba932804036d3262e036e36f3703713722e1185329376378132366
  | 4 => 0x53ad3b13b53b8036e1c4137706b4ef4604f04f136c37974ba88c02b4a98a5c99c7ccff50e05807e821eb1c4f8cd0b98585212a36926623a204dc04e64e74e84e94ea4eb06afed876904726543e4ee6c03b721c13660ec8758048d84ce1d324ec11c613c2241250a852180498216e4ca810138138538d39018cab53a152e40a87528049007642204ca82a1d0a010a85208061d370ec1527640a07fb70c241964c30b0404b9964c32b044c0ae43e004b44b64b84ba26636444d983bd9012cd2d52dd2e471823632653654180ee012c92d12d52d92dd2e163624ba4bb20d902a1d52014752600a8542804dac7e49bc6f108404af4b14b52742612773004ae4b04b14b24b34b43eb4b64b73a82fa4a31ba4a21f723d369012b52bd2c12c52c92ccb33d4b54b614cfd08d1b8da04dd0882a14ca01a8b965a0402a1d5011c9bc9c839418404a94ab4ac4ad4ae4af0a96548052c42a1d4e010087532049ac8e02ea14e010edba88042fc9b11e4a4781ff0128d0f0fd929129529929d2a12a4af05b4fdd198543f4ab4ac18df402e9d9c13a842142e0edba78043f4ff91d8a608f51d52c0cec7754962b048bcb20ceca2a1304b8d011fd0e0fc928128528928d2912941c01c4cbd0ed2a002e595013784aa07233042a07307400ba8720402ea14812a20730b73f926406106c4714d1c12accd82e9d4e01265d50864143d2291f50b9542807190c8641333162a95c64b069d7192c12770ba95380448d4ca586c1011ccf991d11d51d91dd1e11e43c4c8e1ee58e8147b47d47e2303760672322783ef1aa0617c990bd07b3f6ea464113f0dca73805d52a46c1732a91b06993246c1087320804bacc95042811a634046a3bd46b46c46d46e46f4703e02fa3be0f34724763252fc1fe0f50f442b2703bf4333e43e71091be4203fe3ef3fb42d165ca96409043f88eff259024123b0119d1a51a91ad1b5d6a58e813bc3ba46e130321269fc632190448099bf2a592410f24274323508b2a7d92c101188ed518d1991a07a03ad1a91b87d83b46ac826824fc8efc6d82e9d0e0114d804bc5903da9d3246c1f964109044e8c9d04281010f4fd90fd181185188afc010c84c13f84643e80e723f0e6fdb7649050c9d82c13ea3e51cddcff7f1908641426f64321906a5f192c108ac08a87b0f80043b2b80f4c97f64b04fb0bd40439fc96419072a590641225224010c4fa8e910c90cd0d10d50d90dc03b6e98100edba404afc010c8541
  | 5 => 0x55dc1a1b0f51d3a95e95ed1ad1e95f5d0e736027d0eb56657f0a8543804fc91e02988f91c11fd0d01858cb246c147f4a053332f87dc63a046be1db246c107206d4e23be0e2b64c91b04194056b56c56d56e56f5705713b71770ef5100db9658055cd2b55d0fbd29c380c845a50cb186c1432c91b040310c8c10aa46afedc619048d0ca02eee1f71ac13e73f732313f78c94580bf8c9a16e50e8117b06d00db943052910cb042c1ed9fc4b07fb7042410ed965806d93706c1962dc1b053b51f01f4053c53d53e53f5605615624c60e0147565566568202c81fd5a8a2d1b61db10ec117223447c6cb3ff30bedc7bb73e52c116a510e8ef258f106c16d2951e01e405384f153953a53b53c53d53e3cac45ac5b11c003fb70c100b8765054fd58158803f72dc116bedcf43b055885ac032e184122cfedc86905246332e1f10ec1431edfcb8a04ec8bc112e58f102c1321c40b0485d8c28187dc32a042a1c8601014a91f54ad4b14b54b94bd4c0ee803fb6c013ba0ab077594c54c94cceb8eecef0b9d2a0e510e8ba5298d182801b028cf906cc3bc9c85d11f84e88d48881f84e4985b643a061f250e813909c498ea48fedc409049964c40b041b41ad1905f07111990f405244bd52552652752852952a3b447d52d52e3a92e207e0672e43b13bd1322c4d048c4e9d6e50e814334233a52f232013adb6f43b047ed0e82a1cca0146287dc43a0658b106c1fedc4190404fd4ff5205215225232af06f96432190473ac5255265273a107912e1223ae37e0a100c9643043d4ba83a03d84c14a833b62633a8134db6fc4b04af83e4abcac004f94b24fb4fc4fd4fe4ff12f3aa0ff52152437b2fc3fd2e80fa0763208043dcab8ba8af216a50e8113047127d4ad0bb013d93e13e93ed3f021744ff5212a80682a30730ad4ea52507c0a4013d53dd3e13e53e93ec1e4e953f53f81ace9c1bd2d91ac1a8ec11a85fc04f6061062091a05c85c404f34f44f54f64f74f84f93a33034fc4fd3782b13ae3755818cacceb0b8a5b10ca812ef2a92f12ab42816b19d7918cad0acc04f14f24f34f54f64f71bf2643f11e13a1075291a93e93ecdd83e0585084588abc19cf84eb140611322b1754b92b05d6e4ca814251c5a1d0ae46c175b642a052167642c91b07b73e5ac187dc64a0404e94eb4ec4ed4ee4ef12c22b3794f336e26226824dec9a858004e84e94ea
  | 6 => 0x14ae4af3ba0a83e13ae47e0076432046814b0eecebc5e0ba4ba93ecbac2bee9f25ac10b32ee56f1ba0fb53b2cbc48a88ac4c0f12f0d6c16a86b9d6990a8136d1ba14085a642a048fee9b712c1017d57e6e1d906411a8181d90c20185a643a04010c40415ba286d0bb8bb005f15f35f42792291753640fa1b122a5b92eb4612e91b32fc641c90b044944017b95857bd7c17c57c97cd7d01a0d0792210a60a83bd5f65f75f85f94734a03ac07a3a51ed432ca1b04ec8dfc2a0ebc8890e47e47b45c8eb4fe05a837190e015fb5293ad56937f1ed1e60f522300fc965047b879879c2a8b914b07a02b0b9861cef5f741888903d61ea50e81062564a73dc1b055fc21cc4201534c9631090405395e85ea5eb5ec106d41817bc34783a40721e43a6017954e17a4dac7a87f87a571e737a0eda98806a5b712c1017895ed4d578d79179579979d7a053b13b03b2701b50b47d93e818d7ad4957b47dcecc1b8e9cdd0ff87e02bc7e81817c44fcfb8dd54fc33783b45aea770ec16191fa3b74d4942f149c2cc05e15e33391f72b92bb642ec2c82cc2d29f70ca8132b016f95dd4c56fd78178578978d79033ad3ac3ae607a81a579d7a47cca47037c06a5a13a33705ed1f437e36f13b087d4dc4fa53fcadd4ecae4dd0ec123d3f5157437752a0e10a6016fd7810e94a4eb15cc7d13f13f90d405bc52f5bd5be5bf5e05e15e25819ceb0ea8ead7917953fd7991841a0e84db8800c6431052f86ec880db04e17a8aa0db8ac4d85d6990e81a75c43b047c842dd7710e8136d1bd36eed7fa6b054d1188f8d184fcc05b656f5295b75b85b95bb5bc0613a641788da003250c410613691ebedcfa4b042dc2bd0f81f0fc133e0931c40b054c0ae8da5caa4c6813a4ba9c43b0405b10b233a0b31eea7712c1207a07016bd6c16cc36a5960175a962a053ad5894f05ea593106c1edafc9b042b43b69d601a7dc43a0405a75604fa5a85a95aa5ab5ac5ad0635525635b04ea5b3339533512bfb7258e41374375b8dc97a054edc63190771b90ec13ef1ba4a6365076310807f90c8641e432109052f53856bdaedc3109042965d710ec1962c31b0771bf92c13f30fdc9880539c032a608153033036c85a962a06ebf726810fba85804057657757957a57c196883fb6e201440372e081db87639051ecd84d8803718d411a926b334072301880571572573574575576
  | 7 => 0x19876439059e99ed9f508d9fc7846d0e5e21e22b46353a42eb1b54be1b61b11b0375019c19c59c99cd9d19d59d859d3c95e01a17a59e59e95e59f003f72c0133d3e233e56f33f57e0dcb838054c94f44fc9d4af99f15f8afd5fc19cb80abcb84d8169122cda441a437a3ee0a76328041d1084ffc78c6f46c025be2b01be6313a02e71b14ba1b21ad1ac371019bc43eb1ac1ad019ad9b19b59b99bd9c19c46a1e5e46746756771a91f02bb42b67933c33d3fd1bb1ae16b0fe0fd5bc1bc18c87242c1521760b046a46a8b80fa2d8f242c1edcf93b044ec4f04f4066666766866a66b66c3371ea66f6706721bc4260087542046a19cd6dad9324ec12a70c6a468c5ed90f246c11783674b01a30198d99199d9a0ecd09d8c68166b66d17666f85dc64a06d8f246c10ed852804ad4063d63e63f6606616626635e233617a42d54da559d9956d999999d3883bcae85ec01d0c801172edf965a051b08ec988fecaf03bc01d0c90175dc63a05189a1705ae2bc4a234c0dca858046b6a1f25ac185dc63a0402a1d1010ed8548042a10ca01854b92b0613718e812740ed84280610ae46c1018b98c18c98cd8d06908906ac894f84032584ba73a057e17cd53718e816240ed5428056b8062962a62b62c62d62e62f0b40a3716898c948d8d4fb8eed1811852ed2f02d52ad7f8ef54e8bdcdf0be14a4be57f502fb0bd2fd2302fa2fc5b3832b91b047a04439150c4bf48d43bfb73d92c12371f0121086b5857c0189d8a18a58a98ac6e0e808fd2a18bd5a58c46dd8d4bd46e54a54a86eccc86f04f186c057862662762a2ef4a757d5215a242c0189189589989d8a18a58a90d42a594a010a96538045ed50ad07c62b62e5f74a43e73b44b53e00ae5f62f02f15223b65333e242b2f70bb22f242d8ce848d6b0788612708563137c1b45255261b332e1b51381b75c6e140188588988d89189589989c4501ec362962b4a623a4a30ad188848c4bbc8c82ebb5fe5ac10692250188588988d8908cd8a18a88e17d58b805fe5ff6206216226236240780a912344f9589d8a92c12c42a8f8cec1280452f3b22ec2ed4fe2ee0b214bc86f8690e915cc33c8c80378320371017f17f57f97fd8818858884847841d829cf3e3625628
  | 8 => 0x406ee6a76f06f16f26f34a83250fb965807ee4c864133e01badbb5bc1bc52b1bd55c18f1132e53836601ba9badbb1bb9bbdbc1a803892e1881bcd9e91ec6995f12a1ab92a82b72590c641964c31b07fb70c641854dc3b0529cfed8c848006e567e6e66e76e96ea6eb1e847c0bd4b54b36ee1ad1311f44762fb1a157726a62447722522863101b919f5b95b99b9dba1ba5ba800c840c10bb4b34b10fd3206ec6264b447447d17f4fb5754a12683214a347549a9cd117e51f261d90241479521640b044b4884c8006e06796e16e26e46e56e6070964c43b057d0ae51c0bf05d9ba1ba55911db250842410042103045e72590424156e2612fa46e1ff66c1fc5295fb5f62fbb64dc3b045e4893fb650e41421c30b045ee5b710a8101ae1ae5ae9af00190c90122242616d57d4784ba2659370ec157f1771f5ed9fc3b047d4036e4cc101ad1ad9adc2a1506012226ba5ab5f9748841f551d886810a8421807258842415f801ab5ab9abdac1ac5ac9acc6914bd6d5e0a56266b65b66b97d080ded6b4df4df16f15c729cc86413a917d2fc5bc2fd5bd24bf8bb4bfcdf9094181788f98361a8d08420b30624601e243e22242c1ef061012990857f10897e806aa6ab6ac6ad6ae6af6b066e06163e42347a1e73f06236b36b452f5b36b65b21e800dba6104be56e0de847421bf43a4293f34281ea5173e51e91ff43d0b03a13f53fe3f601aa9ab1ab5e6b13a03f44683fd3f567f643c90b046f806a76a93f1425426060edaf96b0439c3f406a46a56a66a86a96aa17b07c5265ac397f5ab5ab9ac163f75a43743733725685736b21755b42f54642e52f75ba681851fd0a8fb14fc207337c2e73f967b1bb0621b93a84f163a01a8da99a9c021d504107a00cba70059e0032e1c413f53713f6095b01817c57bc067f6a06a16a26a36a46a5b876319044e840766a71d4c44c19a81916bedf718e8107313184b732a041cd9d588005ec0dc632804dd18c7242c1375019eceb0dd0e90dc97a4067767867967a67b67c67d1ad42806f3a34f957f2be5775f06a05a06a33ea5a653b5a72e75a82b82e95ad2c61ed2bd42b62d0dc8528041f51c4ff179d788ea83008754604dbd9b0dc4fa8fac0676638854c63b04e98ea0067262b6736746766776781f7363
  | 9 => 0x61ea59681975c64b05ae5af02d08420176cb4d972a0612a58a81ed97539043eea1201bafed9a04076d76e76f77177277309dd9de4384b9cbcd4c93fc5d1484076c76d76e76f77077177216453c53a0622ddd54f53f42a462282e313f5fe52a46473052c21494791a883c964309052dd2e1b06b2b52b401dae9f64ca817021ab2b52b267e0b101da5daddb54a95b02d02d48a807677207682624fe0a313f5375354f82391b3a7c432a044e4df12c88e8076576676776976a76b13d5334f609db88859ed48d4b1495c813f86e53f13ec076952d4ff1bb1b801d8dd91d9928c1d9ad12d1490abd49407626fb76376476576676776866113a5315325304d86fe76b76d72e0755334f31f0378b876309041981f93b93fc6b4ae04d03c54853e149d4f148948caa8255bedac1b90401d81be5d89d9508d4ec6e1bf1a8c2fcf6ec6a653a6af0ba521805d524cac15fe723974c32b0509c2e5d0601182e5886010ac962c30b0421504201417620a0400aa621c30b0552a58a81a5dc62a043b69520101cd01e99fc566f47e27c217640a040731732733734735184a13fd3f9ce5cec1b81b5bf13842f05a92f448dc9c5d94ad39da859fc40f01a84a6409e40318c0c1077223a7dc42a051e8072f732099e99a93d93a069068407315215251a31a001cac00000bc172b72c72d72e72f73038029d94011214f84f77323600bd4ba66a1e5196ed39c74e96682384e54b31ad4e017d0634e21a063f0eda658044a64dc3b049f43e8db4a9148ae9b70ec167746c56501c95c9dca5ca8aa9cb92dc9d5b6766e956401c91c99ca1ca5ca92a9cb52dc99ca852d807237247257267277287296b90fb4f24f11dcb19bd2d13ba58f0c6c11ea13c4ee1be708945d93805e53885e92ed90ae6f9a74dc3b0420f44c9c92cd9c89c407217234fb4ef3376714763f93fa427630a04fe8fee58f042c11361bf01bf5ad9bf9bfdc81c85c89c8c2806acccd3b13b53adae5c997dd4d56bd6c12ec5a504aeca97639058b52f12cd8f52f52d56265876c31b045fd8e9995ac4c6f46633f526c2720ee4e13be4a13e06ab518e1098c4281642c31b072a4c4241a5dc64a05d4a4c6c16796bb6b03e016e0eda528069f71928152a961a051a65870c2c1427610a0406f06f16f26f46f51d2f9be51d88cd28438d2882ea14a01
  | 10 => 0x101fd5fd9fddfe1fe5fe978978d87fd6ee5a5374739461a654219071950864173a5e9f71968100c6313056f04a97889908c0301d89fc1fd19c55a5db12f55ad3913b807ef5be5b92650e7554c95b298f706c154ab807ec73f7ed7ee7ef7f07f242f0df95da4459bdaa5b18ec10fe57c72c2a75a762373501fb1fb9fbd7914a9fcd4a407e97ea7eb7ec7ed7ee7ef5bb4ef23d593c537f20854b92a566b5a75b85a90fc72a1829d59007e873b7ea7ec7ed765553c1d84032a48c10d0e1d52a4ac14390dc9c07e67e87ea48f5762fb5b342c4f153f52956101f91cddf95f99f9dfa1fa5fa8a806f1d8514ec39fb1fb5fb99a5fc17f118c6ac83e44311b90dcba7804666553dbac965a054d52c14f92dd2e4dd538859ee9b24ec15252734ed1651e26b162a74ba53a046a14caa46c17ee01efdf81f85f89f8df916b96b5ca29ee596817e67206b76e056726133d546320a05fac8cc3d82d69d770ec11fb0eda748054e13fa4cb042c10b427a4b9a62dc1b0407b777072a7b87b97ba7bb7bc7bd26373412e3729e811ae7727bf5f66f96b07e22721099098d4c1d8bb71942416eb5a32305a410990a23223160d815dc8d1eb1be99f8c5b72374bf4726f94be6fb07977b47f5407b476d0ab7277b57b67b77b87ba0ac7314bc5281ac7707e0068760260270db8764904984981ba5aefb7190e412b85a122d5a0548b89848bdea55d08c44248d10ed4e16b4b72308fd45c9a37c77747c4807b176a7b27b37b47b57b7588f5bb99c5db49b48fdcf462602a56fe573256acb720a97c32b041d0c77547a2c8e88e418cd38f01ebdda1ec1ec5ec9ecded1ed43fb6ea014c8e98c2eb725e817697b57b66f07b926923b23a2b373932c22aedc6309048ec8acf6e900ba976057915b48b6e1f0cac129bddbc09f9691bb82e5c860127f0ab06d975c32b054e99c5be52882d50860185a964a06d765d28122f22e6371bf8ec1d97e32b07f8c8424101e85ce9e89e8de95e99e9c2d08b51ddcf5ea9eb5b888bc8ba5cb0c6c100c97650488ee1f192c1094c0bb8b8dbbc4f8f84077d73677f7a17a27a33210fedb58048a05ec83b173822a7ab728197cd995ba1bb5cc82d4842013be223b5d972a044e88902e5d0a0133b65d0e4101deddf1df4bec3fb6d2012ef
  | 11 => 0x58bd6f42a0ef95e07e04e56900060fc18600618418625a75bd061995e56f1e858cc0060f4183e0618018610618928c78c18200a00619418683d5f4dc81e87e002ea598177f5a5ba9c63b057955d80060ec183d060f8182506189ccd790795df98cd6d80060e1eac1839060e8183c060f4183e32f7b50a50a206d061208c01861061907a81f16c9ae9d81ec13c54fd6ad49d499ce1bf0ca54f95bd4b51957e15817fddb95c8308456c1e036e1bf001838060e4183a060ec183c060f5c8c1ec18607310618d3c01d5dfddf1788182357d0775693d4b40060d81837060e01839060e8183b060f0ba15888b8183e06181aed2dcdb10d8db48dc182d144001835060d81837060e01839060e8183b079088b4183d060f8183f6ba061841cdfe55ed0d47c57d41d57815a87cd5a0dac8d9d36c110e8182c0d5d8b9c0060d01835060d81837060e01839060e88b0183c060f5ddc183e6b9060810d07816fc182b53d7795615620618dcdcb99580da88d5d3718e810ed74280407a4060c81833060d01835060d818376207ae07e07b066685060e9dd1cac1d5dd95c1cd0ec5f77953a061809ad4ed4f84d0499d4e986c12f1129064ba6dc1b042e98ca0100182d7a0060b8182f060c01831060c818332a82255fd5fb5fc7aa07a0770625818367701600715be73076e4e63ad2e948183c6bf5eb5ff5335a85ed0e920b1265f35b87f91859c4523089f1d8d798cc0ca0bd49ecab000e2164085430804856053d26500182a060ac182c060ba1e98ca8124633873f5e05e2001828060a4182a060ac182c060b4182e12732e2a72205f85f7060c7fb71924113a2e37686b95e52ab5e71c34fd001827214b4526e5bd001825060994dcffc9d09ccc816f89ddcec9084fcdb84f881800fe0ff56a0018230609018250609c1828060a4ff419c182f3a306126327313d36c5ba2a713ca75dc4b056ec9d21ee58a810764108043b69ca014f5941c30b05caa5068101ff1ff5ff818200608418225b25f47b95b85e82b81f4060956cdab96e9ced6f1ec96d5cc96ddfb9ce5f81495fa048d6a84948edfca7a05aec499081d5370ec175dc64a044cc48407f876b7f97fa7fb7fc7fd7fe1f077506534188a6f200742130446f65e55e600754270569c4a4ac959159daa11c5ee95c5f89ecd7896c9691cf9cd4032a5dc14ef7ab6b50fc1200fe
  | 12 => 0x418aa062ac9f460818ad062bdeb818b16ac11ab5ab9ac5ce5abdac018b36b37726b672c6b86b46b5062d5ae48e1da5dd1ebdcb5afdae9aedb8018b77f67bb2a17217297e2061a418717f476d7f206094ba400629018a50629818a7062a018a9062a821418ad77e7ad062c1aac36ac6ad6b07386ae6af7e94f16b27716b572b6b76b36b44f26b823776877372c6be6b96ba6bf2a06fc7217ee7ec061f400628c183c0629018a50629818a7062a018a91e1117f0183f062ac18ac7e6062b5df5eb018af6aadcecbaa05aa9aadab9ab1ab46d4182e23e7e77a5062c1ac1dbdacdca5ac5b95ac9dac019508c1062c018b16b52347657707296b66b76bc6e5062cc9f4aedbf5f9df95af9fb1b99b9dba1ba5ba8006281fcc18a10628818a30629018a506299ff43b43a81a49e19062a5f8dde818ac0e45b76384200be5f372266e63133c73263e66055ed96061c9ef41864259c97ecb8021d506016613e8ba9c32b045c1f915058c2c17e1087410804bc59f8032589415f7921c30b05d2a486810018787eb061e4187a061ec187c061f4187e670c632109058a19c2a5b28ec1061f8187f7b906281bedef1f8f28c842414757b97e4206a96dc3b0442b1678edafc3b059e1d768ca814756bb019cdae01ddae80061c41872061cd8c8ee59c81d99b9ae44d9d7718a8113a00186e0609defc4c4182a17300a9752040061b0186d2646252d88d8880061ac1824061b0186d061b8186f061c018711fb4e92b15a26260af061d1eb98896f98f4facaf5bb4aad1958b4ed0ede58f0c2c177f7b01ad7ae75a942a040061a01869061a8186c061b4cfc2d42c91109801825061c501d5b802a1d4012230e277d56f5f220b0fdb85804df0c8807b8061981867061a01869061a81b818227e20b20af061b9ea16f95adda15b418740a10c7b1ea5eac4dc23ae63513a0ab6360ac5e3001865061a5b996f94cd7815bd6a000618c18640619418660619c1868061a58e429c8ed6f01820061ac186d6e8061bd8d178828569024636330a35e31fd7796e576b26457d5327275a91fa060bdaa97b9ab0006189fec18630619018660619c18683394a31a1cb87649048fdee8186a061b47cddc4684cc9d85e95885b8cad97e8dc17e000618018610618818630619018650619818245b9061a42147f1295e917c57ad5f0bf03d97f9b8888d4bc8846e80061801861061881864061958d5683b7298e410a27b2
  | 13 => 0x6d7725281b5dc74a0771ff9ac1942c61b0650f186c1246d94e63b047a6d7650a810019630659019670ba743961b04193e1e56b6062d14a10c681bafed7a06e9ff9ac11e3fe6321906d75d0a81d74e63b040064e418f2064e8193b6eb32547e063d4c9c19371429840a1001938064e4193a064f0193e0b1060d87ac6acf9018ac3e23f4edc6329056d2eb7262815b4984c63b06a2e59281322001933063b01934064d41936064dc1938064e42b178e1da586c17241a51b73be063b8193b064f818a6062f149c0372d4813ed17f062f418763be060dd4edc61090418bb060e01a81e25d3186c106a625972c61b04025d49412418bd752c61b04d38aacef42810c8ca1d06814a1b8dc75a0418ed0a107ddc7e64b046f2e31d0e8100fba84043ee0ca01001925062f819260649c1928064a4192a064ac1f95062ec6a8ec5bdc6ac18e1064c52d0187f3e11731ac0cec81a821a81ddd844256b73af1b83ae14ea8e9400649018bd064981927064a01929064a82a5e997b8ec018e00793e0172062c002a5d941062b47a01c9ad4eb46d8eb01ec1e818e62684297743a80a9732804e8b65f90ec10019200648419220649018b0060a3b71906414251a217a06e0706b12310018fe062dc18ff064801921064881923064901dcde818ec6f007332b961a0418b9064a52b1fecc0629cea81825edc96090419418ee062fc1ac1cdab914002d4c9811a1062c88a5706e3037294a01175061bc8b02e94ca01528731a069725ce8153a961a05cc6582c10b53108040063cc18ac063d018f5063d818f7063e018f96e5367141a018af063fea5ee5ac106c005321304186637e0a9753805fe018a7680063bc18a8063c018f1063c818f3063d018f50683632019018ab063ec1a45d418a537c5c02d4c901061a1fd935d80638018b1194c451018bc065b5c943a07727992c10018eb0629018ec063c019018e233f5785818a70655d35a561ac018e94300018c18b5196c96bc0063a418eb063b018ed062061b51e12b85dc724b3e9319ecf0018e80628418e9063a818eb063b018ed063b8184b99184cf1d3a40629018f4477060bc18bb71886413747e53ee1f18ac17ee5bc40187dbac975a04c0054326041868062e45c802d0c901b4c972a06d325ce81ed9721905cca586c154efd521cca810b85328059be16a58e810ba8548040062e81873062ec18bc062f418be062fc18e04d7f0cb8f57f061d818e651688d9dee3b725da417e1edc964907b7258641062a4187a284c85564061842d50ca01b5ca74a06d725d28156e062c99e4fe40062cc18b4062d42a1d0e0167766456c1e40ca7438054a1d068174a961a040062b81867062c018b1062c82e150a01db87619041878061a2e365d681060d7990c8641060d81835d97e64b040062a018a9062b018ad062b891018b43343357b077532306b00dca970402a58cc12fa0018a50629818a7062a018a9
  | 14 => 0x163e53c061c1ce5ef9eaccac3475975c63b04a941a270fa063f00067dc19f8067e419fa067ec18ff160161066e9dc89c83edd52586c1067885a8ca1506810678c5b2e329d6810ba8328044a1ab6a3250e81b8c943a04372a0a0100b8326060aa586810b82108040067b019a5067b419ee067bc19f0067c419f21655419b77be6b427723f478066a019f8065805852a01911e418f2dc63219041960063cc495d5318ec13c4941d0196e49b809e019e327a27c27d084c84a5e12b12f16012e0019e90668819ea067ac19ec067b419ee162061ada13e4a51267bb562065b419a556c064f40325d841066f43dc9d819e10b953280418ed6599848612a58e810702781d1bc4ad1b84a819af065f04f2e37256810bc0a00aad95e63b0765f98ec1b4d952a0438654b186c1060d42c800678449802ea1501854962b04c0dc985804c3500ae0019bc065d419bd066f819e1067884d419a76a4065e14fc19e86a15645b10f8954c63b0448eeb7256810019b9065c8192c066e819bb066f019bd066f819bf13252f26422c465007543504197406791e404b51d0192d46530193c43552d0671202660680a3985c63b042a615201364badc85a043ee952010ba54080499951d84281548210a07b661da410a1b4d982a0660b186c10019ad066b819b1066cd0a448819b90e543a0f7062d40066b019af066c019b24380848419305ee5710019ab066b019ad066b819af066c44908d87f88c10dc2066dd4e835a007b1204671f943873d0b9062cd2ad811ff01f02b5ffc8b960fa064d40066a81963066ac19ac066b419ae066bc19b012352777c23522f4360659819b6063f94e5057f00dcb42041e51947dd0d81935062bc2dc38c18b15839130f300c9613059f90901e4d14f4ae3e100dc645042a419371a87f8064f48b7b7104241064b50ba5cb106c142f22c23844006690193d0669419a60669c19a8066a419aa0fd0b9641804196622842f775064fc18f75320f843f064bc89418a90bd06d0a5365d318ec122f14183c0f9065bc18f7537065ac2d4c8201c97321904396d765ce814290f72320019a0066883dc1975063c81970006432005bb40065f01935065f4197e065fc19a00668419a20f522142876e064e019a8063c14ac2e58c6010f04374280aa0649c18a10063103042d018a20a97428041924987621904ec4032588c12a76e8064859c5b9c388150c82011f11f27ea420063f48a7b65cc641001974064b418e7065d41976065dc1978065e4197a0ed6245b71e71f94207661bf00dcba704184192f065ec197d0639c18d0bd08019a1064fc2f818ff757c0190788032e1cc1066897c07d7b721da4100b9644047ac1967b5dc84a042e50ca013375f1842c61b042a610a015155620ba8428049f4fd558aa1318ec1282dc7c82c9d0b186c13f2
  | 15 => 0x41a285290668a98c84241068b0657b0688819a312a3eeedc640904183f060b04a968078019b8068f41a2e069981a656fe0b1063c50c84734067ddcc01a3f7645221c7c05c42e371f98ec1065dc0325ccc1064e00069dc1a78069e41a7a069ec1a7d1f02e21a753306a8c19eb0fd4f4524067f798c84241065f819630a3edca609046e42e148601321a60b042f419b3dcaf63b053e05df72798ec172285c932a040069bc1a28067881a70069c41a72069cc1a751e82fa4fb077506068ac1a7b0678c3d439c7914adce419f32ba067ed3f019754ec0646342fd067b99064f06a5ac46b576b60661aa6f3060b4ca73a041a2e76407b732a61b0419419c3ee15201067cc19cbeee1ff9ac10a9130001a6a0688c19bd069ac1a6c069b41a6e069bc1a701e32f54f60723c1a265355ed066f802e58d010ef1be52506289ccc19ed00a97610403b719414e400ba86705b62b2f4720ed6321905a9c19e20ae068c16066e81a2a1ab07f4aa5718ec11ac6ea0aa0a01a80b8540806a1758ec10b10feda8805c884c81a21165b4da92a0402e4c981a92c61b042e484201001a3c067d41a3d068f81a3f069801a621b567f2e14e80643019f8069901a680e24f8061d5c98193a1a44e94b95bb065901929edc962904690695a8819fe19bac18ae975a64b06e32a5e816f90ba973807b72a5a417ad1792a27326ba0ba1ae068945b19c40068d819ef066a41a37068e01a39068e81a3c6796e61250b4067e5f953c87f0b067ec19f20698849c01908441066c0032a5c4106780491384031885413b427e063b4193b064802f45b838ca6419a81f67293421a6779177405f82d868018ad006adad837c6980068c419a4068c81a33068d41a36068dc6a92f595b40b74ed4ad6fb5b94ae6060e15258ec10761a406c001a2f067a019a2068c01a31068c81a33068d01a351a8063bd9c8ad12ec18686f9062c419eb068dc1a3b0668c2d403261c411a34ea27c4bb00ba760042ea61601067c419b80fc064c82f12a418f9063985999cd1066842d859d4c9c882f419ef38187f066a40372a401edca61905b90036a608100a9613065ca986c10fed988045e5db05a831710a917206281d0a986c12ad001a24066f41a25068981a27432a61b0419ad17adcae64b0419be85ca43a0419ad3ac066b214a586c11782a62a70019ff066e01a20068841a221785e9066ec1973066ac3a419aa6b5066a419a616a0aa0b2061cc2e2a5318ec10ef0ba9428042e40067f019b5065bc19fd067f819ff17526b0fe061b4187b066e01970edca6490419a70e5065e019a26b10019fb067f019fd067f819ff1732a70688c1a25065b83f039018fe0c1a290019f9066c819fa067ec19fc067f419fe067fc5c8fe1294e066d41a2206894196d4b506e06695298f224
  | 16 => 0x419f2169174566572234181aa006be41aa17a5061c0337a12506b8d4e65421905db891c006ba01aa106ba81aeb06bb01aed06bb89841e86dcdcc706a901af1068f18e12901a3d069d018ad061e88b819b137a17e22d1ab1ac501a621ad376069fb5d798ec1069fad35d4a81001ae506b981ae806ba41aea23e067b53908bc1abb259c85b4c953a04888dc9da50b8c954a045e4d0fe001ae2069ec1a3506b8c1ae406b941ae606b9c1ae823b063edeb15b91101a7e06ba81aeb064881aed066f05a19855f81ab60608418bd068fccb41a6e53f32e06adc1a3a066addf41ab977f06bc42ac1aa8185854f88b3727996c166e223a7c953a05eec006afc1a78068c81ae006b841ae206b8c1ae406b948e01a3e0a9063e1ea4da95ace069ec1ae706ba01aea066e41aeb068cd8f82ea6120157a06ac818b9069a95ac19e406acc19a7066ac5b42987e0c0b516e069f87e41aed0b70b6e653219041ab3532a61b042df72b996c1d97e65b05ec002950d410b3b8ca54a04d9c2e10ca0136584ca53a0610a586c10dc842804006acc1ab406ad41ab706ae48b15bc1abf13953056076e06680bf9be81f4192207b001ab2069ac1a2506acc1ab406ad41ab606ae08acc94cdd4f81903069b81abe06899984689756e581a31068f94fc8f180698dd068dc7d419ba656c81a395b8335061dc1a7576c069981aa909df01f029c1e828c1a72064b07f42a8cb82b43c0022a0f61fc73e1fd001ab0069a41a2306ac41ab206acc1ab406ad41ab622932333553c062081a6c6ed06ae41abb06af01a2463f555b146ee0a5068f01aa653d23a06985b068d47cc7d1de819b813f5d6c01a370f51f51605b633306188353a0f23e2479069cc43636f50699060ee46806a9c7ec732c372204bd4b06d4181d84930a38b40d0eb3d1001aaf069a01a2206ac01ab106ac81ab306ad01ab5228068b0cd14ec1841a6b06ae81abb0688d8f85fd456b4c1a3b06a954f08e41a60681a340a0066dc4f965af068d84fd6d4cc81861009873705d901a71069ca60c84241069847c402ea15810dc8328041aa21f600c8531043d371798ec12c7c46b991f673a7e0743960b05cedf91dc8da8c8e9724ca8147000dca5006a324ca810feda58042ea08601eda8769048610c281b5da84a042ec0069fc1a3806a801aa106a881aa306a901aa51f8064843726120132352a401a3a06aa819f20d4e93e82068a94ac8a01a2f241a230a5141a250698d690c85da01a612f9068c859c1a750bc0fd2fa001a7d068d819f0069f81a7f06a801aa106a8c7d83a36e1d8241538068e01aa8067c18ac4881a214f9
  | 17 => 0x16e706ca818b17b40096413058edc8dcbdec11eb2ea5064100c6415056a90b046e806cb9ba4031840c1754a61b057c85323066c0006cc01b3106cd0a73a942a05ce990a8153ba64dc1b041d9082015ed942c10b04006ca81b2b06cb01b2d06cb81b2f06cc0a8c4068a5fe5fe0193b5296a306ccc1a336b9068c9ffc1933068b81a39068ed6f81a7f6a4063bc18bc0ecba88054c1abc18a36ba06295af1ed9af8206bf81afd52d6bb62e6bf6eb53b63f53e001b2a06cb0a841aff069f01afa7a57a6001b2706b801b2806ca41b2a06cac1b2c06cb4a80de96cc1d8198306b8c1b3006cc81a2106ccdbf01a6c06bed9dd38d5eca841ab35b406bf018ec062e49b419f0068bdf849b09c42541afd591001b2806ca81b2b27f26a06cbc4cc1b356e1001b2506af81b2606c9c1b2806ca41b2a06cac9f81d96c41901ae106cb81b30067fc1b31069e46ac1a6a06be59d5385784dc01ab15b206be818b726b0bf5a22019ee068b49a83842c01afb062881b3433c12e5a122a0b5753960b05ed48614c28174c932a042801f8372a120113c06bb8c754a047c75d63b04006bf81ab706bfc1b2006c841b2206c8c1b242772d43715aa06d741aba06c9c1b29067e01b2a06cb59e1bcd6e81a6306bc92e87f01896ac81818b006bcc9908bc699eb8c1ef346d95e80325d4c1975c61b0771f996c13ee371d2811b0064135001af906ac81afa06bec1afc06bf41afe06bfc9c8e916941a1806ad41b2206c9019f306c95aa16d41aed669063ac1aa5756981aee062ac19e20688498c5c95d47a81af46ae06bc42d0c82011791330cea9f3ab001af706ac01af806be41afa06bec1afc06bf49c1af01af03a52273a25a306658406acc1b20068e81b2206c8da99dd88d41a3e16f5b3667063a47d48a1b5a4132231062a419ff3a92323aa7ed78e9ad365ce81089805bd5c879c5dc1af16ab001af506bd81af706be01af906be9e956c5a881b201e64991e8555c4006bd01aad06bd41af606bdc1af806be41afa26d0a637f3675a04c1ab006bf419ee06c801a6817a068e41ae86644b02695b06af06a81685ba419fa06ba418b9062988e81a6957122e063bc19bd067f08e41a6e0fd17e06aa95c08fa16a5868106aa823a106bb0e3a33a51b71b61b834006bc81af306bd01af606bdc9ad9ac19fa1f723c06beca77742a961a051bac954a042e90820135912a1a5428510a050a1d4681751960b04006bac1aa406bb01aed06bb81aef06bc01af12640098747041f0dd55d8906a981af3067901af6068f85c01a2f06af8182963a4a61625a6069d95dc19f006afc1ae1061f08c159c89019b3
  | 18 => 0x4006e9c1ba82ff0a05bea7dc63a041af9666632c10b04006e8c1ba507d06cf97e8206ce4196a06ccc1b3a771061841b6606dc0006e901ba52fb06cd81af606d941b3373b001ba106ce8be81e81b6d876963b0401d90c013fa7fd001b7e06cdc1b7f06e801ba106e881ba306e90bdc1e0197057d5f20754cd0c1b3a06bc84d8ab41881b7406eac1a20077480150c8017fc06dd55ad8e08843060a81af27bf06dd81b787f85692ae1e626a06589be81930065e0eb4f917d0183c060ec4001b7c06cd41b7d06df81b7f06e801ba106e88bd41d8ab0c065b95ed7c01cd12c1b3806bc04d0aac1801b7206ea419fe07541fed5a88821d2e4ec11b41f4060a01af006dd1fd959c1bad06dacab02ac9a019602706f808183a0d7c8192c3e24783ab001a713ee06de018f0001b7906cc81b7a06dec1b7e07316c07206e825ee59681060dc1aaa1f75ef06ea90803b690a0122fa4dc53a06eb71d2810ba432804006dcc1b2c06dd01b7506ddc1b782ec06d62f5ef067d41b2f1f95f062e1ac06bfc7c81ba53fb07a22b001b7206cac1b7306dd01b7506dd81b7706de0bac1b01b341ad065915c57981a4706cb81b7b066a8a841b7f198b97b81b7906b9d8b4a8dbb14cb186c1076060c01923328751a0579c5f83b6a1201a8dc53a04006db41b2606dbc1b7106dc81b732e650b881b7806da019a506d941b2f001b6c06db81b6f06dc01b7106dc9cc55adb9418c206dd41a7006d8419ee063f9b895e5b997f5606b85f9cb841b30067f8006dac1b2406db01b6d06db81b6f06dc01b712e40656e87616ef45cc09ec193d56956a6e45bf06206c9d8d81b7406dd41a7406dddbe9d89c801ab227a3c1b60067b418c1b791f406cfd66394e063a381a7c06cb93063e9bd01b3306b801a26068ae1db186c1876a91b04af9a8d893fb6a4641067ea1db706c1063eaeb7196812c1b2a6270ba5438051c8ced1bdc9418bb0eda538050dd8828153a972a0658b042c1972c10b050b001d080c1060e4006cf81b3f06d801b6106d881b6361991ee41b693380698b194c8641063c15a9cac75b46e30eda73804db0006cec1af406cf01b3d06cf81b3f06d801b6155ae14e818615af481b64068fc1b36066f661d8424106abc26b56607286b6216c43250cce5fb001b3906bc81b3b06cf01b3d06cf81afc064adac81af506d89b889a01b2e26a06cb4f9818b43ad6bf001b3806ce41b3a06cec1b3c06cf4ac527b663e066ddbf41b6106d8c18e53327b3068f01b3306cb14ad5951f461d4dd90a816ed5f86bd1cca4006cdc1b3806ce41b3a06cecabd06fb064a019675356af060f16a8d06cfdb94193f068e81b2b066e018aa
  | 19 => 0x172206fe9ccb186c172385dc73a056a4006f941b7e06f981be706fa41bea06faccf82fdd893dc1a15201ba106fb89ac1941bf45d989a801b711ee976c61b041aad06da08a4006f8c1b7c06f901be506f981be806fa42f59ed8dc1986d9ea9eb01b7706dfc1af53325bd06dbc1bf5065d41b6e7607af2b563a2b91f1a8dc43a043b6a160166906ddd3bcad93b6eb71d681a5dc43a04b9c006ef81bbf06f801be206f8c1be43370b867a061381be706cc81a70065f01bed069801b7f065f9de4406e9dccc1b3806e85cd56c418a1066e4b98363609e0629818a34ac06d8890786d9fc006ef41b7606f801baa7664ea0a477d06d9c006ef01b7506ef81bbf06f841be23350b67ae630065b8c381b7806cc18cc1d53b81a3e06da17c81d0277806d801b7f221701b6606dbc1b677a8001bbb06ef01bbd06ef81bbf06f801be13340b5060e5b858bde06f901b2f060e0ed41bea677776069b4197906df0197b06e91cc01b357325ae0658490c18b6081b6b06dc5a3656325d8cc006ee81bbb06ef01bbd3330b4065cc19a106cb9af41b750d8c96001bb906dc81bba06eec1bbc06ef41bbe06efccc82cd9d58b5c237068a81be206cb41a6b065dc1be87b34f806de8197977406da81ba272e06ccc19727305ac06dbdaf1ad019a0061f18cb106c100c9413041b722bfa5dc63a061da506c14e1068a538e587102c1001bb306db01bb406ed41bb606edccb02b578018317a14f86b9501b2776254c990c68162924eb1dc98a97acd062b5dd4a2cc673001bb106ec81bb306ed01bb506ed81bb732a0ab06ac02a018a0061fc1ab10678818b706ee41b2a06ee81bbb06ae81bbd76006ae41bb006f801ae1066e818b906efc1ae0069d5db01be27f206f841ae206dc8192506f8c18a366506de9c98186606dec1b3572772806ccc1965065d81b325b8091062b0182f77806889dc5dc9dd16f5dcd799b9c006ec01bb106ec81bb406ed41bb63290aa068c81ab806785306ee41ab906ef0187f06afc1a74066e41ba406b841b7106dd16d018a206de5c941b7c7777267277700659019755b7001baf06da01bb006ec41bb206ecc1bb406ed4ca02a41a3162b069bc19a1623481bb8069841bbe06dc1da81b7872406ca5c95c99cb108c1935066a81b7a3cd627081b7206d8dce01b7c06d941d81b6606ce48a1dbd9a92f0006eb81b6706ebc1bb006ec4c9c2a0182c6b47a13c1b2240ea1db8206d913c81b3f3384f34ed2819ff062a4006eb41bae06ebc1bb13260a7752941b05ac9cef6ea506413a5065c81b3b4f000431030578c506295db4c9d90281a74dc1b06593042c1668
  | 20 => 0x41c37070e01c39070eceb84bc8a1ec8182b0b86c18c306fc41b67060b1fe81c2e061e0df52dc1c671018b4061dd22796f006fdc8981d8ab81a6d37b33d36032c37a0b85318040070cc1bec070d41c363ac06ee01bef06e9c1bbf06ee41bba063a80070c81beb070cc1c34070d41c36070dc1c383ab12c6ee075067941a630b500a9767041bed070e81ba5069a41ae37f6062e81a3a071801bf37b606e9c18b00b100ba756041c29063e01bfb33806ed861c1b2f06bc018e7fc9760904cb81bb4001c2e070bc1c30070c41c32070cc1c343a71280b151eac2070dc1ba27f36e9070f449dba819e17e9062ec1a6606b8018f1064981bf033606fe818ad063d81c274fc3b8079001c2e070bc1c30070c41c32070cce9849c1bac0b04cb7aa7a9070d80372e8017f137006e981c3b0ac7e7063d0372952014f9103333a5c963a041b2906ba91f81bf5068940070a81c2e123468063b01b2847d001c2806f841c29070a81c2b070b01c2d3a11221fb004321105fb01be3070c01b7b06ce41d81bb3070d81c3906294306facec41bad06fcc8c0906bc01a7e23e06832f07248f216fe9770ca814e8001c2506ef81c260709c1c28070a41c2a070acdf83fc1bfe061a07e01bbb7ea06f841b682ab062901b3706db01bb106f9c1c371f3068f5b84bf1a89d5318ac122d06bb400708c1c24070941c260709c1c28070a5be8df03f41be43680a8063241c2b070b41c2f06dddec81ae73be178369070c41b2906cac6a1afccac1c331f106c88e070d4ab59fc3061993bcd993c5da5dc73a040070841bba070881c23070901c2537a0fb06e98c87182c106ef01b747af06eb01ba606e9fb73d8ec1973c60b06a370ca81218730a045e8006fec1bb406ff01bfd06ff81bff07080dd03d41ac19ed66f07e15e06edc1c242a1069f41b4ca81c2a6786b61bfb718a4106e981808cc9cd72236b200c760304a8c1beb06ef01ba30a975280567e136706e8c1be15f2066a9f90ba8cf59bcbb982265c006fdc1bb006fe01bf906fec1bfc06ff5bb8dc03c43c1006766b07a681bb3070801e1e989f41e41ae506dc41a79069070999d1acbfb71824106e88187406b981bb722f26f4c7fc9d5cc0ec41c2812606afd1f9cc82901b7a2ae1858019a82317732ac23b0a2428731a045842885e10ea58681fc9876904192866a731c60b041f05001bf106fc81bf306fd01bf506fd81bf736a0eb72e06fe9e81cbc36a1d6016f006c8803b6a141241c210792a9371ce8100ed854041e97901e55371ce810edba58042950ca01a5b964a04006fa01ba106fa41bea06fac1bec06fb41bee3610e20e106b60b101ba477706ad81a6a6a3065e9cf81ab82216e873d
  | 21 => 0x5cf81841c3e24196c071a01aba3ea28507190c070999e40072841c3a06fd01ca307290fe85ec18c1bfe066e41801c3d06fd4196b064841c2d071981af8112ca97649041c246bd481c304c186f06ef41c63071902071b101818686775d6001c7f070e01ca1072882060a01c3b070a41869070ac1c2a001c7e070dc1bf1071fc1ca0072885e01801ab4070e81968ca97619041b2006fe81aad06aa00071f01c35071fcfd41c260fd1630fe071a40071ec1c3406fb81c7c071f41c7e071fc1ca007284fd05d5968f070dc1ca3072941b2006fbc03fb714106ac8f88187afec9769041c3b0d8cb286c1060d01aa3061ec1bf545290d068980071dc1c3056e06fa81c78071e41c7a071ec1c7c071f4fc05c59064f9306cdc1af90076542041c32071f9fe41ca006bec1bea065809a4abc1c6b070881876070ec1ca806bb4196106fcc1a7e069f41aa106a821db286c1876ca0b041bf806b99ff01b662ba6be00ec95204c00e9750040071c41c2a06f901c73071d0fa85ac1bee066a41c2d06f951f4193c063c6a5f71ac17fb6ad0fda9880403fb69c1fea54390403a9d4011198d98953698e810609fb6bf1ac1001c69071ac1c6c071b41c6e071bcf8858c03b5d581101c70071c81aed06ef0192f061a01824061ac00719c1c2006ee81c68071a41c6a3e0161249b819f8461722edcfa6b048e45070881bba064c01c2b0a306ce01b7806fc93a01bea071e01abd76c064accec1c29070a81c7906ae41be80c1bf106fc01c3206c9c192d069b81be3063f0193106fb7b7f2968107f63c07a001bb7071944f8182e06ad01be1069b000718c1bfc071901c650719c4f5bfc223606ffd0f5bf89a81b7506fbd395da41aba071d41c2733a1e733806fe40071881bfb06ed41c63071901c65071981c683bb13c101af423506ff81c6e2e8064b0edc79dbf8036e1cc16ee06dcc1bed3a94e31a42366be43b6fc06826877d06cb81c732ba2eb070981afb069a41bb606ef8e9418f7060ac1be806fb01be607b06fac1f18b8a9018a40ef1ad1ab63284dc73a040070fc1bf8071801c61071881c63071901c657363b81390e2065181bfb0719c1c68071a41c6b7ee071b9ebc1c1ed9cfc1beb071b41bb57b40073213041c6e06be41bff071c1de01b223f977a06d9878dbe81c01b3d06f8dbe4195ae818a10a42108041dcb9ccc1a529a4b972a054a83b6e9201681f0d8c0070e81c3b070f01c3d070f81c3f07181cc4ecc4d019ff067b1399ab82f41801c62071901c665ec06eb8d7b70fcba88041c684dff81c67feda76905abdfcc29c1c680da75480418b518189e7c33ccfc20a80708c1b3606fedaccfc80070dc1c3b3af130063f81c2106bd81a6706cd41a3f34c001c3506fb81c36
  | 22 => 0x41cef070f40072f81cbf435071981c30064e41ca8064e81ca0001cbb072f01cbd072f81cbf073801ce14341b506be41ba80738c1ce4073981bb50739c1c2f361073ac1b7f06ea81caf064073b41c7c071f41cb0072946d01cb30c1cb906cc0d881cb6201cea753ca1b040072e41cba072ec1cbc072f41cbe072fd0c86cc1ce10738c1b3e073941c2d062e41ce7073a41ceb072d41bae06eadc8c1d12a129c0072e01c71070ac1cb9072e81cbb072f01cbd072f90c46c8b081c74073841ce306ec81ce4070b01bfd070d41c6453a06ef81ae006afc1ae306e841ba506cc01afc06eb81ba70739d3981c22072b81cb1001cb7071c01c2a072e01cb9072e81cbb072f01cbd4301b107918a141c73072fc1ce0060e81ce106ec41b3c070ac186633d06bc019a1064dc1bfc072ac1ce62f10718c18b706ef41836581ba0069cc1ab2009753704afc1b252243374600699c1872071f01aee06da0186b062e41c20071dc4cc1aff072bddddd4f706c115390214c42014a333b18197506b064e5bc4193a140072cc1c6c070981cb4072d41cb6072dc1cb8072e50b06b41d4f8c032a5941141c6e072e81cbb06bc81b79072f01cbd06eb01b37070981861065f01b7c064c81ca6070f818b2072a05d81a6e0729c1b7b1ab071e8196f06bd01c7827b06bcccc4ccd49c186e0619ddb818b5072b41aea065cc1bfc060fc1cab060fb25d08641a9dc65a051fdbb5d3698e81066001cae0719c1c21072bc1cb0072c41cb3072d109c6a01c01b43081c6a072e41c2206ec81ab9070e81ca406ed01c2b061f41a6a071c41c7206fb41b01ae606fe072f706da01c7a53b060dc0072b41c66072bc1cb0072c909822a0071a41cb8070841bb1641c3952f581b2d070881c7006d9c192e53a001cac071941bff072b41cae072bc1cb0072c41cb24251a606e06b27f071a01cb5070801976071b41c38072ec1c260085322041a41ae3071b41c72108c50d4ad01c70081c2806acc1ab506db58070c81c30001caa0718c1cac072b508c1c6606ff81c36ca97609050cc1c2e064fc1c30001ca8071841bfb072a41caa072ac1cac072b41cae4211a206a070f81bfe067072841c64072c01cb206cb41bfc06b84197206d8d4a818a80609df881e4472b06bb0ac54d41c7306abc18640709419e0062ac192806bdc1c6e00c974504232b071cc1922071ac0072981ca7072a01ca9072a81cac3ff1a006806ff018a1062881a3d06294182f072b81abf06d8418a3071a418257e0061d418266e2068fc1c36001ca5070f81ca60729c1ca83fe17f0672780647c1c6106fe4196f070c549c1c6a06bf08070a4196a141aad06ac01ab13a1db292c1081c3406c901c67071a01c70070b81b7d070bc1af4001ca3070f01ca4072941ca7072a4ff05f4194bb001d50c41321678
  | 23 => 0x41cf806fa81b29066e81c6d066b01975061bc1976069981977065cd3d80073bc1ca8071881cf0073c41cf2073cc1cf4073d51a07a42c58341b38072ac1cf8061c81be91700718c19b9071b01c7b070d05c41bf50719c1aab066c01bb8065c01bee1c197176b0fa7aa066b01b270c1c39073a019ab066bc1974073d92f8197574dc53a04aac5f8ca00073b41c60073b81cef073c01cf1073c919879c2bcb283b81cf5073d81870073e01c6106c9819b7071a81ce3071cc186c07194c9c3bc1ae800c960304aa51f02ea54a01070bd486582c1001ce9072881c3c073ac1cec073b41cee073bc2ac77a5670065e4ee1ac52dc1ca5073c81cf4071981b2106dec1bef38cc81cf84b8071d41aa5070cc1cbf1ad06ec81ce20669819a9001ce8070ec1ce9073a81ceb073b01ced073b91847882a91181a79073c01cf1073c81be206db41c3c066c81c657a4063a01c2d06fb91c8594197477a5c1aa406c81ea418eb066d81968070c81b3106efc1ce1081b624f7066a03066a52dc1cf7061d5a061d01fd9725001c3a073a01ce9073ac1cec073b51807842a50141cf0073c8db41c6407388db81c3f073d81be64dd8d406de41ca8001ce6071fc1c390739c1ce8073a41cea073ac1cec43f1e00a8101a77072881cee073bc1cf006f801b6b070e8db019b00718de881c72063981c2b163065c9506de01baf4f57a7063a419660729c1b3506cbd24cdb419a706698196b4b5065b185c1f5c8c0073941c38073981ce7073a41cea1bf0a70c1ced073b81afe066bc1c62070a81864070f4a881ae0065ac19a0065a93accf81b2e7a06ad001c37073981ce743d0a6081c38066b81c61071a81973065d81975065dc00738c1c7c073901ce5073981ce7073a01ce943c1bd0a53003b728c106ba81ae906bb41aec06bb81cea073ac1cec073b41beb073b858c1c36066b003b2e90106eb81b68073bc1be706bc01af167406e941bb006da41cf136a06bd81af706bf01cf36bd06ef41bb806e843267071c81cb7964ca0b041cef0728c1ca406ed01c74072a81cac072ac0072fc1c78070c81ce0073841ce20738c1ce4073950e06e42841bac0739c1ce8073a41cea06fa01ceb160070cc19a906fb99c81ba306eb81ced06f941b6206fc01ca0072841cef36806bbc1b01ac1cf106be81b766bb072981c75072e05072a841b8081be3070d01b3f072bc1ca206edc0072f81c77072fc1ce0073841ce20738c1ce44371b80a006eac1ce60739c1ba5073a01b6306f9c1cea13f070c81bed06e881bad062f81ced06ea01cec06706fbc1c7f367073b81ac1a81ca7501cf06ba081ca17e406cf92e01c6e6a6070f818e306ec9ca01bb0001cbd072f81cbf073846dc1caa06bec1bb5073941b32073b41c74
  | 24 => 0x1001c73074841d220748c1d24074941d264791fa0e2069785103081d29074ac1c74071f41ce3070981c7806af018ef060981bff070913e9df01be0074bc1bb2070fc1cb6072dc91819256e8001cff072e01c72074801d21074881d23074901d251f90e106874e10308192b062a018e80749c1d28062881bf906ce019e9071f018e4073d0fb81c256f9061f81c7706aec2841cf30728c1bfe0739018a777b062a41bb1062ac1c3e062b01cb5074b81cb606a9418aa5251419246e77687ba7b7001c71074801d210e070d0819e8071ec1cec062ec1cbc0738418bc0639c0071c02fdb101c7a066ac0071bc1cfe073fd1d42f9a2c1cb0071c01c79072fc1cad062d00073ec1c6e073f01cfd073f81cff074801d214741f50bd06464a201aac07a073a41d24071bc19e5071e1edc1cef072e41c214a57ad16406adc1bad064a019e97fe070e81bbb072c41cb20648148dd901d80071b41cfb073f01cfd073f81cff074811cc7d02f018d8241d23071b8e801c77070801c7206ad819bb06fe4dcce85dd9ed58e01bac141cbb070e41d290738c1cb00739c1cbd063a418f4083063fd46e27bb177001cf9073e81cfb073f41cfe073fdfc07cc1881ca906fe41d2207495aad2e41bb97ea16e06ae458c1ab27fc001cf8073e81cfb073f01cfd073f91c47c82e93f83074801d21074881b7d071b01b310749c18f8061dffb5d9241063e81ca7062cc1a7d066c80073d81c69073dc1cf8073e41cfa073ec7c02e1f505426073f81cff06ef41d2106fc01b2f071cc1ceb06f801bfa061d41c6e06ac81cea063941bf5072e41bb6061fdd4e58ac14fd0c187b4fb062800073d01cad0719c1cf5073d81cf7073e01cf9073e91b47b82d920c1cfc073f41bee17506cb419be071c41e41ce9071f85d81873071b01ce83e3469077061f4db419a206e981cb97af072d53f01cbd072f03b5d4e01061e53e4187e001cf2072ac1c65073cc1cf4073d41cf6073dc1cf846b1ec0b46d01eb073ec1875073f45cc1c6637806cac1c6f17406fe01c6a06106ab81bf1065c9db81bb206d941b2a06e901a38072d01c3c072f81cea072f4b0819a2379073b419a063032c074841ceb380073c41c64073c81cf3073d01cf5073d81cf746a1eb0b368f0c1cf9073e81cfc071941b2a071b81c3606fdc1870071a41aad066c81aec06fc0276d06fa01cef06ca41c3b073a8e0739d3dc1d20066b00073c01c63073c81cf4073d47a82c8e527
  | _ => 1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
theorem checked : empty (outer blocks 25 500 25 0 start).last = true :=
  by decide +kernel

end CC8

theorem ancestor_solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1.H1 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1.H1]
  intro h packet assumption0 assumption1 assumption2 assumption3 assumption4 assumption5 assumption6 assumption7 assumption8 assumption9 assumption10
  refine Classical.byContradiction fun hc => ?_
  refine CC8.refute (g := h) ?_ CC8.blocks 25 500 25 CC8.checked
  apply CC8.premise_sat (g := h) packet
  · intro row hrow
    have v1656 : CC8.value h 1656 = h 6 7 8 := CC8.value_turn h 6 7 8
    have v1929 : CC8.value h 1929 = h 7 8 9 := CC8.value_turn h 7 8 9
    have v1383 : CC8.value h 1383 = h 5 6 7 := CC8.value_turn h 5 6 7
    have v2202 : CC8.value h 2202 = h 8 9 10 := CC8.value_turn h 8 9 10
    have v3294 : CC8.value h 3294 = h 12 13 14 := CC8.value_turn h 12 13 14
    have v2748 : CC8.value h 2748 = h 10 11 12 := CC8.value_turn h 10 11 12
    have v1691 : CC8.value h 1691 = h 6 9 11 := CC8.value_turn h 6 9 11
    have v291 : CC8.value h 291 = h 1 2 3 := CC8.value_turn h 1 2 3
    have v3038 : CC8.value h 3038 = h 11 13 14 := CC8.value_turn h 11 13 14
    have v1931 : CC8.value h 1931 = h 7 8 11 := CC8.value_turn h 7 8 11
    have v1385 : CC8.value h 1385 = h 5 6 9 := CC8.value_turn h 5 6 9
    simp only [CC8.pins, List.mem_cons, List.not_mem_nil, or_false] at hrow
    rcases hrow with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · revert assumption0
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false,
        exists_eq_left, v1656]
      cases h 6 7 8 <;> decide
    · revert assumption1
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false,
        exists_eq_left, v1929]
      cases h 7 8 9 <;> decide
    · revert assumption2
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false,
        exists_eq_left, v1383]
      cases h 5 6 7 <;> decide
    · revert assumption3
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false,
        exists_eq_left, v2202]
      cases h 8 9 10 <;> decide
    · revert assumption4
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false,
        exists_eq_left, exists_eq_or_imp, v3294, v2748]
      cases h 12 13 14 <;> cases h 10 11 12 <;> decide
    · revert assumption5
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false,
        exists_eq_left, v3294]
      cases h 12 13 14 <;> decide
    · revert assumption6
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false,
        exists_eq_left, v1691]
      cases h 6 9 11 <;> decide
    · revert assumption7
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false,
        exists_eq_left, exists_eq_or_imp, v291, v3038]
      cases h 1 2 3 <;> cases h 11 13 14 <;> decide
    · revert assumption8
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false,
        exists_eq_left, v291]
      cases h 1 2 3 <;> decide
    · revert assumption9
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false,
        exists_eq_left, v1931]
      cases h 7 8 11 <;> decide
    · revert assumption10
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false,
        exists_eq_left, v1385]
      cases h 5 6 9 <;> cases h 11 13 14 <;> decide
    · revert assumption10
      simp only [CC8.Sat, CC8.Holds, List.mem_cons, List.not_mem_nil, or_false,
        exists_eq_left, v3038]
      cases h 5 6 9 <;> cases h 11 13 14 <;> decide
  · intro a b c d e ab bc cd de hx
    exact hc (Or.inl ⟨a, b, c, d, e, ab, bc, cd, de, hx.1, hx.2.1, hx.2.2⟩)
  · intro a b c d e f ab bc cd de ef hx
    exact hc (Or.inr (Or.inl ⟨a, b, c, d, e, f, ab, bc, cd, de, ef, hx.1, hx.2.1, hx.2.2.1, hx.2.2.2⟩))
  · intro a b x y u v ax xy yb au uv vb hx
    exact hc (Or.inr (Or.inr (Or.inl
      ⟨a, b, x, y, u, v, ax, xy, yb, au, uv, vb, hx.1, hx.2.1, hx.2.2.1, hx.2.2.2⟩)))
  · intro a b x u v w ax xb au uv vw wb hx
    exact hc (Or.inr (Or.inr (Or.inr
      ⟨a, b, x, u, v, w, ax, xb, au, uv, vw, wb, hx.1, hx.2.1, hx.2.2.1, hx.2.2.2⟩)))

theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1.H2 := by
  dsimp only [OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1.H2]
  intro h packet assumption0 assumption1 assumption2 assumption3 assumption4 assumption5 assumption6 assumption7 assumption8 assumption9 assumption10 _
  exact ancestor_solution h packet assumption0 assumption1 assumption2 assumption3 assumption4 assumption5 assumption6 assumption7 assumption8 assumption9 assumption10
