import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H2_R2_H3_R1_H1_R41

-- Step `Erdos1052.erdos_1052.R1.H2.R1.H2.R3.H2.R2.H3.R1.H1.R41.H4`, first proved by @YevhenDiachenko0. Its statement is the merged step
-- `Erdos1052.erdos_1052.R1.H2.R1.H2.R3.H2.R2.H3.R1.H1` (proofs/Erdos1052.erdos_1052.R1.H2.R1.H2.R3.H2.R2.H3.R1.H1.lean, pull request #113811 by @philip435)
-- with 2 more hypotheses, so that proof is copied below unchanged (its final theorem renamed) and applied.

/-!
For an admissible set of repeated odd primes, the unitary divisor-product identity forces
a uniform cardinality bound. When the binary exponent is at least 48, the sum of the
reciprocals of repeated odd primes exceeds 1/(4*10^12). The cardinality and reciprocal
bounds give a prime below 2^76. A checked finite search handles the simple odd primes
whose shifted factors all have multiplicity one. All arithmetic uses exact rationals.

The search starts with the empty set. It checks 474 states and 3414
proper-divisor witnesses. PR #87370 independently treats the 19-core
branch with a bound of 2^44. Here the rank bound also applies before
imposing the conditions on the odd cofactor or the residue of a.
-/


namespace UnitarySupport

-- Products are represented by numerator and denominator. Each denominator
-- used in a comparison is positive on the states reachable from the root.
structure Ratio where
  num : Nat
  den : Nat
  deriving Repr

def Ratio.times (x y : Ratio) : Ratio := ⟨x.num*y.num, x.den*y.den⟩
def one : Ratio := ⟨1, 1⟩
def pathRatio (r : Nat) : Ratio := ⟨r+1, r-1⟩
def unitRatio (r : Nat) : Ratio := ⟨r+1, r⟩

def mersenneBelow61 : List Nat :=
  [3, 7, 31, 127, 8191, 131071, 524287, 2147483647]

def upper (value : Ratio) (free : List Nat) (lower : Nat) : Ratio :=
  let tail : Ratio := ⟨2^61-2, 2^61-6⟩
  let roots := mersenneBelow61.foldl (fun acc r =>
    if lower ≤ r then acc.times (pathRatio r) else acc) tail
  let openPaths := free.foldl (fun acc r =>
    acc.times (pathRatio (max lower (2*r-1)))) one
  ((value.times ⟨40000000001, 40000000000⟩).times roots).times openPaths

def belowTwo (v : Ratio) : Bool := v.num < 2*v.den

def oddParts (free : List Nat) (hi : Nat) : List Nat :=
  free.foldl (fun choices r =>
    choices ++ choices.filterMap (fun w =>
      if 2*w*r ≤ hi+1 then some (w*r) else none)) [1]

def candidates (free : List Nat) (lo hi : Nat) : List Nat :=
  (oddParts free hi).flatMap (fun w =>
    (List.range 44).filterMap (fun i =>
      let q := 2^(i+1)*w - 1
      if lo ≤ q && q ≤ hi then some q else none))

inductive Trace where
  | stop
  | composite (factor : Nat)
  | split (hi : Nat) (children : List Trace)
  deriving Inhabited

def check : Nat → Nat → Ratio → List Nat → Trace → Bool
  | 0, _, _, _, _ => false
  | fuel+1, lo, value, free, trace =>
    match trace with
    | .stop => !belowTwo value || belowTwo (upper value free lo)
    | .composite d => 1 < d && d < lo-1 && (lo-1)%d == 0
    | .split hi children =>
      let choices := candidates free lo hi
      lo ≤ hi && hi+1 < 2^44 && belowTwo (upper value free (hi+1)) &&
      choices.length == children.length &&
      (choices.zip children).all (fun (q, child) =>
        let remaining := (free.filter (fun r => (q+1)%r != 0)) ++ [q]
        check fuel (q+1) (value.times (unitRatio q)) remaining child)

end UnitarySupport

namespace UnitarySupport

def c (n : Nat) : Trace := .composite n
def s (hi : Nat) (ch : List Trace) : Trace := .split hi ch
def st : Trace := .stop

def node0 : Trace := s 64 [c 3, c 5, st, st]
def node1 : Trace := s 256 [c 3, c 3, c 13, c 3, c 11]
def node2 : Trace := s 256 [c 3, c 13, c 3, c 5, c 11]
def node3 : Trace := s 208 [node2, c 3, c 3, c 5]
def node4 : Trace := s 256 [c 3, c 3, c 3, c 3, c 11]
def node5 : Trace := s 512 [c 3, c 7, c 3, c 7, c 3, st, c 5, c 3, c 11, c 3]
def node6 : Trace := s 208 [node5, c 3, c 11, c 5]
def node7 : Trace := s 248 [c 3, node4, node6, c 3, c 5, c 3, c 11, c 3]
def node8 : Trace := s 176 [c 3, node1, c 3, node3, node7, c 3, c 5, c 3]
def node9 : Trace := s 128 []
def node10 : Trace := s 256 [c 3, c 5, c 3, c 5, c 11]
def node11 : Trace := s 208 [node10, c 5, c 11, c 5]
def node12 : Trace := s 248 [c 3, node9, c 3, c 5, node11, c 3, c 11, c 3]
def node13 : Trace := s 128 [c 3, st, node8, c 3, c 3, st, node12, c 3]
def node14 : Trace := s 56 [c 3, node13, c 3, st, c 5, c 3]
def node15 : Trace := s 48 [c 3, node0, node14, c 3, c 3, st]
def node16 : Trace := s 64 [c 3, st, c 3, st]
def node17 : Trace := s 64 [c 3, c 3, c 3, st]
def node18 : Trace := s 48 [node17, c 5, c 3]
def node19 : Trace := s 56 [c 3, node16, node18, st, c 5, c 3]
def node20 : Trace := s 32 [c 3, st, node15, st, node19, c 3]
def node21 : Trace := s 256 [c 3, c 3, st, st, c 13, c 11]
def node22 : Trace := s 448 [c 3, c 13, c 11, st, c 5]
def node23 : Trace := s 316 [c 3, node22, c 13, c 11, st]
def node24 : Trace := s 256 [c 3, st, c 13, node23, c 11]
def node25 : Trace := s 160 [node24, c 3, c 3, st]
def node26 : Trace := s 448 [c 3, c 11, c 3, c 11, c 5]
def node27 : Trace := s 280 [c 3, c 3, c 11, st]
def node28 : Trace := s 256 [c 3, c 3, node26, node27, c 3, c 11]
def node29 : Trace := s 896 [c 3, c 7, c 3, st, c 3, st, c 11, c 3, c 5, c 3]
def node30 : Trace := s 1952 [c 7, c 3, c 3, c 5, c 3, c 5, c 3, st, c 7, c 3]
def node31 : Trace := s 1952 [c 7, c 3, c 3, c 5, c 3, st, c 5, c 3, c 7, c 3]
def node32 : Trace := s 1256 [c 7, c 3, node31, c 3, c 3, c 5, c 5, c 3, c 5, c 3]
def node33 : Trace := s 896 [c 3, c 7, c 3, node30, c 11, c 3, node32, c 3, c 5, c 3]
def node34 : Trace := s 976 [c 7, c 5, c 3, c 3, c 7]
def node35 : Trace := s 976 [c 7, c 5, c 3, c 5, c 7]
def node36 : Trace := s 1256 [c 7, c 3, c 3, c 5, node35, c 3, st, c 3, c 5, c 5, c 3]
def node37 : Trace := s 632 [c 3, c 7, node33, c 3, c 3, node34, c 11, c 3, node36, c 3]
def node38 : Trace := s 512 [c 3, c 7, node29, c 3, c 3, st, node37, c 3, c 11, c 3]
def node39 : Trace := s 448 [c 3, c 3, st, c 5]
def node40 : Trace := s 316 [c 3, node39, c 3, st]
def node41 : Trace := s 320 [node38, c 3, c 3, st, c 11, c 3, node40, c 3]
def node42 : Trace := s 248 [c 3, node28, node41, c 3, c 3, st, c 3, st, c 11, c 3]
def node43 : Trace := s 128 [c 3, node21, c 3, node25, c 5, c 3, c 3, node42, c 3]
def node44 : Trace := s 38848 [c 7, c 3, c 17, c 3, c 3, c 5]
def node45 : Trace := s 77696 [c 7, c 3, c 3, st, c 17, c 3, c 3, c 29, c 181, c 3, c 5, c 3]
def node46 : Trace := s 32764 [c 3, c 3, c 17, c 3, node45, c 181]
def node47 : Trace := s 32768 [c 3, c 7, c 59, c 3, c 3, c 17, c 5, c 3, c 3, node44, node46, c 3]
def node48 : Trace := s 262144 [c 3, c 3, c 3, c 3, st, c 11]
def node49 : Trace := s 1048576 [c 3, c 3, c 3, st, c 5, c 13, st]
def node50 : Trace := s 2097148 [c 3, c 5, st, st, c 3, c 3, c 13, c 5]
def node51 : Trace := s 2097152 [c 3, c 7, c 3, c 5, c 3, st, st, c 5, c 3, c 13, c 3, c 3, c 13, node50, c 3]
def node52 : Trace := s 2097148 [c 3, c 5, st, st, c 3, c 3, c 3, c 5]
def node53 : Trace := s 2097152 [c 3, c 7, c 3, c 5, c 3, st, st, c 5, c 3, c 13, c 3, c 17, c 3, node52, c 3]
def node54 : Trace := s 1048444 [node53, c 3, c 3, c 5, c 3, c 17]
def node55 : Trace := s 1048448 [c 3, node51, c 13, c 3, c 5, c 3, c 3, c 5, c 11, c 3, node54, c 3]
def node56 : Trace := s 2097148 [c 3, c 5, st, st, c 3, c 89, st, c 5]
def node57 : Trace := s 2096896 [c 3, c 5, st, st, c 13, c 89, node56, st]
def node58 : Trace := s 2097148 [c 3, c 5, st, st, c 3, c 3, c 89, c 5]
def node59 : Trace := s 2097152 [c 3, c 7, c 3, c 5, c 3, st, st, node57, c 3, c 13, c 3, c 3, c 89, node58, c 3]
def node60 : Trace := s 4062208 [c 7, c 3, c 3, c 3, c 13, c 3, c 5]
def node61 : Trace := s 3538564 [c 7, c 3, c 3, c 13, c 3, c 13]
def node62 : Trace := s 8124416 [c 7, c 3, c 3, c 17, c 3, st, c 3, c 5, c 13, c 3, c 5, c 3, c 5, c 3]
def node63 : Trace := s 3538564 [c 7, c 3, c 3, c 13, c 5, c 13]
def node64 : Trace := s 4194296 [c 3, c 7, c 5, c 3, node62, c 3, node63, c 3, c 3, st, c 89, c 3, c 13, c 3, c 5, c 3]
def node65 : Trace := s 4194304 [c 3, c 7, c 3, c 3, c 5, c 3, c 3, node60, c 3, node61, c 3, c 13, c 3, st, c 3, c 89, c 3, c 3, c 13, c 3, node64, c 3, c 5]
def node66 : Trace := s 8388544 [c 3, c 17, c 5, c 3, c 5, c 3, c 7]
def node67 : Trace := s 8124416 [c 7, c 3, c 3, c 17, c 3, node66, c 3, c 5, c 3, c 41, c 3, c 5, c 5, c 3]
def node68 : Trace := s 8388544 [c 3, c 5, c 3, c 5, c 3, c 7]
def node69 : Trace := s 7077128 [c 7, c 3, c 3, node68, c 3, c 5, c 3, c 41, c 3, c 5, c 13, c 3]
def node70 : Trace := s 8388544 [c 3, c 17, c 5, st, c 5, c 3, c 5, c 7]
def node71 : Trace := s 16777088 [c 3, c 47, c 17, c 3, c 5, c 3, c 3, c 1447, c 3, c 7, c 3, st, c 7, c 3]
def node72 : Trace := s 16248832 [c 7, c 3, c 47, c 3, c 17, c 3, c 3, node71, c 3, c 3, c 5, c 3, c 3, c 41, c 3, c 5, c 3, c 7, c 5, c 3, st]
def node73 : Trace := s 16777088 [c 3, c 47, c 5, c 3, c 3, c 1447, c 3, c 7, c 3, st, c 7, c 3]
def node74 : Trace := s 14154256 [c 7, c 3, c 47, c 3, node73, c 3, c 3, c 5, c 3, c 3, c 41, c 3, c 5, c 3, c 7, c 13, c 3, st]
def node75 : Trace := s 14154256 [c 47, c 3, c 3, c 7, c 7, c 197]
def node76 : Trace := s 16777088 [c 3, c 47, c 17, c 3, c 5, c 3, node75, c 3, c 5, c 3, c 3, c 1447, c 3, c 7, c 7, c 3]
def node77 : Trace := s 8388592 [c 3, c 7, c 3, c 5, c 3, c 17, node72, c 3, c 5, node74, c 3, st, c 3, node76, c 3, c 89, c 3, c 5, c 3, c 41, c 3, c 5, c 3, c 7]
def node78 : Trace := s 8388608 [c 3, c 7, c 3, c 47, c 3, c 5, c 3, c 17, c 3, node67, c 3, c 5, node69, c 3, st, c 13, c 3, node70, c 3, c 3, c 89, c 3, c 5, c 17, c 3, c 41, c 3, node77, c 3, c 5, c 3]
def node79 : Trace := s 4062208 [c 7, c 3, c 3, c 3, c 3, c 5]
def node80 : Trace := s 3538564 [c 7, c 3, c 3, c 3, c 13]
def node81 : Trace := s 4193776 [node78, c 3, c 7, c 3, c 5, c 3, c 3, node79, c 3, node80, c 3, c 3, c 13, c 3, c 3, c 89, c 3, c 17, c 3, c 41]
def node82 : Trace := s 2096896 [c 3, node65, c 3, c 13, c 3, c 5, c 5, c 3, st, st, c 11, c 3, c 13, c 5, c 3, c 89, node81, c 3, c 13]
def node83 : Trace := s 1243072 [c 3, node59, c 3, c 3, c 13, c 3, c 3, c 5, c 3, node82, c 3, st, c 11, c 3, c 13, c 5, c 3, c 89]
def node84 : Trace := s 1048576 [c 3, node49, c 3, c 3, c 13, c 3, c 3, c 5, c 3, node55, c 3, st, node83, c 3, c 5, c 11, c 3, c 13]
def node85 : Trace := s 4193788 [c 7, c 3, c 11, c 5, c 3, c 5, c 5]
def node86 : Trace := s 4194296 [c 3, c 7, c 5, c 3, c 3, c 11, c 3, c 5, c 3, st, node85, c 3, c 5, c 3]
def node87 : Trace := s 2096896 [c 3, c 5, c 3, c 3, c 13, node86, st]
def node88 : Trace := s 2097148 [c 3, c 5, c 3, c 3, c 3, c 3, c 5]
def node89 : Trace := s 2097152 [c 3, c 7, c 3, c 5, node87, c 3, c 5, c 3, c 211, c 3, c 13, c 3, node88, c 3]
def node90 : Trace := s 8388544 [c 3, c 17, c 3, c 3, c 137, c 3, c 7]
def node91 : Trace := s 8388592 [c 3, c 7, c 3, c 5, c 3, c 17, c 3, c 11, c 3, c 3, c 5, c 3, c 3, node90, c 3, c 13, c 3, c 137, c 5, c 3, c 7]
def node92 : Trace := s 4194304 [c 3, c 7, c 3, c 3, c 5, c 3, c 5, c 3, c 11, c 211, c 3, c 5, c 13, c 3, st, c 3, c 13, c 3, node91, c 3, c 5]
def node93 : Trace := s 17325316 [c 3, st, c 71, c 1447, st, st]
def node94 : Trace := s 17325316 [c 3, st, c 1447, st, c 3, st]
def node95 : Trace := s 16777088 [c 3, c 47, c 17, c 3, c 3, c 5, node94, c 3, st, c 3, c 1447, c 5, c 3, c 7, c 3]
def node96 : Trace := s 233832448 [c 7, c 5, c 3, c 3, c 3, c 13, c 5]
def node97 : Trace := s 935329792 [c 7, c 3, c 233, c 5, c 3, st, c 3, c 11, c 3, c 3, c 17, c 3, c 13, c 3, c 5, c 2239, c 3, c 5, c 5, c 3, c 17]
def node98 : Trace := s 2545811456 [c 3, st, c 43, c 3, c 3, st, c 3, st, c 3, c 7, c 17, c 3, c 5, c 3]
def node99 : Trace := s 4294967296 [c 3, c 37, c 3, c 3, c 5, c 5, c 3, c 9241]
def node100 : Trace := s 4294967296 [c 3, c 37, c 3, c 5, c 5, c 3, c 5, c 9241]
def node101 : Trace := s 4294955008 [node100, c 37, c 3, c 5, c 5, c 3, c 5]
def node102 : Trace := s 4294967296 [c 3, c 37, c 3, c 5, c 5, c 3, c 5, c 9241]
def node103 : Trace := s 4294967296 [c 3, c 37, c 5, c 5, c 3, c 5, c 5, c 9241]
def node104 : Trace := s 4294955008 [node103, c 37, c 5, c 5, c 3, c 5, c 5]
def node105 : Trace := s 4159667968 [node102, c 3, node104, c 5, c 3, c 3, c 5]
def node106 : Trace := s 2545811456 [c 3, node99, c 43, c 3, c 3, node101, c 3, node105, c 17, c 3, c 29, c 3, c 5, c 3]
def node107 : Trace := s 2147467232 [c 233, c 3, node106, c 3, c 43, c 3, c 5, c 3, c 3, st, c 17, c 3, c 29, c 3]
def node108 : Trace := s 1870659584 [c 7, c 3, c 233, c 3, c 5, c 3, node98, c 3, c 3, c 17, c 3, c 43, c 13, c 3, c 5, c 3, c 2239, c 3, c 5, c 3, c 31, c 3, node107, c 3, c 5, c 3, c 17, c 3]
def node109 : Trace := s 1272905728 [c 3, c 3, c 43, c 13, c 3, c 3, c 3, c 3, c 5]
def node110 : Trace := s 1108820224 [c 3, c 43, c 3, c 3, c 3, c 19]
def node111 : Trace := s 1272905728 [c 3, c 3, c 43, c 13, c 3, c 3, c 3, c 29, c 5]
def node112 : Trace := s 1108820224 [c 3, c 43, c 3, c 3, c 29, c 19]
def node113 : Trace := s 1073733616 [c 233, c 3, node111, node112, c 43, c 13, c 5, c 3, c 3, c 29]
def node114 : Trace := s 1073733632 [c 3, c 7, c 3, c 233, node108, c 3, c 5, c 3, c 3, c 5, c 3, node109, c 3, c 7, c 3, node110, c 3, c 17, c 3, c 43, c 5, c 3, c 13, c 3, c 13, c 3, c 5, c 17, c 3, c 2239, c 3, c 5, c 3, c 31, c 3, node113, c 3]
def node115 : Trace := s 519958528 [c 3, c 31, c 3, c 7, c 3, c 5, c 3, node97, c 3, c 5, c 3, c 2693, c 3, c 5, c 3, c 3, c 97, c 3, c 7, c 3, c 71, c 3, node114, c 3, c 11, c 5, c 3, c 11, c 3, c 1447, c 3, c 29, c 3, c 17, c 5, c 3, c 3, c 5, c 3, c 13, c 3, c 17, c 5, c 3, c 2239, c 3, c 5]
def node116 : Trace := s 233832448 [c 7, c 5, c 3, c 3, c 13, c 31, c 5]
def node117 : Trace := s 268433408 [c 3, c 7, node116, c 3, c 3, c 5, c 3, c 7, c 3, st, c 3, c 3041, c 3, c 17, c 5, c 3, c 13, c 31, c 3]
def node118 : Trace := s 134217472 [c 3, c 7, c 3, c 47, c 3, c 31, c 3, c 5, c 3, c 17, c 3, c 5, c 3, node96, c 3, c 11, c 3, c 5, c 3, c 2693, c 3, st, c 3, c 97, c 3, c 3, c 5, c 3, node115, c 3, c 5, c 3, c 59, c 3, c 3, st, c 3, c 71, c 3, node117, c 3, c 5, c 3, c 3, c 41, c 3, c 1447, c 3, c 29, c 3, c 5, c 3, c 7, c 3, c 5, c 3, c 13]
def node119 : Trace := s 16777216 [c 3, c 7, c 3, c 47, c 3, c 3, c 5, c 3, c 17, c 3, c 5, c 3, c 11, c 3, c 5, node93, c 211, c 3, c 5, c 3, st, c 13, c 3, node95, c 3, c 71, c 17, c 3, c 41, c 3, c 1447, node118, c 3, c 5, c 3, st]
def node120 : Trace := s 4193776 [node119, c 3, c 7, c 3, c 5, c 3, c 5, c 3, c 11, c 211, c 3, c 5, c 3, c 13, c 3, c 17, c 3, c 41]
def node121 : Trace := s 2096896 [c 3, node92, c 3, c 13, c 3, c 5, c 3, c 5, c 3, c 3, c 211, c 3, c 11, c 3, c 13, node120, c 3, c 13]
def node122 : Trace := s 2096896 [c 3, c 5, c 3, c 3, c 13, st]
def node123 : Trace := s 67108736 [c 3, c 31, c 5, c 3, c 3, c 11, c 3, c 5, c 3, st, c 5, c 7, c 3, c 5, c 3, c 5, c 3]
def node124 : Trace := s 64994816 [c 3, c 31, c 5, c 3, c 1531, c 3, c 3, c 5, c 71, c 3, c 5, c 7, c 3, node123, c 3, c 5, c 3]
def node125 : Trace := s 233832448 [c 7, c 3, c 3, c 3, c 3, c 229, c 5]
def node126 : Trace := s 935329792 [c 7, c 3, c 233, c 3, c 7, c 3, c 3, c 37, c 3, c 3, c 7, c 3, c 229, c 3, c 7, c 2239, c 3, c 5, c 5, c 3, c 17]
def node127 : Trace := s 467607808 [c 3, c 37, c 7, c 3, c 3, c 5]
def node128 : Trace := s 4294967296 [c 3, c 3, c 33601, c 13, c 3, c 3, c 5, c 59, c 107, c 3, c 5, c 9241]
def node129 : Trace := s 81465442304 [c 7, c 3, c 31, c 3, c 3, c 5, c 3, c 20897, c 5, c 3, c 7, c 3, c 3, c 17, c 3, c 5, c 5, c 3, c 7, c 3, c 3, c 5, c 3, c 17, c 5, c 3, c 281, c 3]
def node130 : Trace := s 34359738368 [c 3, c 7, c 3, c 31, c 3, node129, c 3, c 5, c 59, c 3, c 5, c 3, c 3, c 5, c 3, c 7, c 5, c 3, c 17, c 3, c 3, c 5, c 3, c 7, c 9241, c 3, c 5, c 3]
def node131 : Trace := s 20366360576 [c 7, c 3, c 3, c 5, c 5, c 3, c 3, c 17, c 5, c 3, c 5, c 3]
def node132 : Trace := s 3830643146752 [c 7, c 3, c 13367, c 3, c 47, c 3, c 3, c 7, c 3, c 11, c 3, c 1392851, c 3, c 5, c 3, c 3, c 5, c 3, c 3, c 7, c 3, c 5, c 3, c 7]
def node133 : Trace := s 2199023255552 [c 3, c 7, c 3, c 31, c 3, c 223, c 3, c 7, c 3, c 13367, c 3, st, c 3, c 5, c 3, c 7, c 3, c 5, c 3, c 47, c 59, c 3, c 5, c 3, c 20897, c 3, c 5, c 3, c 7, c 3, c 7, c 3, c 11, c 3, c 5, c 3, c 17, c 3, c 5, c 3, c 79, c 3, c 5, c 3, c 3, c 5, c 3, c 7, c 3, c 5, c 3, node132, c 3, c 5, c 5, c 3, c 11, c 3, c 5, c 3, c 13, c 3, c 5, c 3, c 9241, c 3, c 5, c 3, c 17, c 3, c 5, c 3, c 7, c 3]
def node134 : Trace := s 40732721152 [c 7, c 3, c 31, c 3, c 5, c 3, c 3, c 17, c 3, c 5, c 3, c 7, c 3, c 11, c 3, c 5, c 3, c 281]
def node135 : Trace := s 33277343744 [node133, c 3, c 7, c 3, c 3, node134, c 3, c 5, c 3, c 59, c 3, c 5, c 3, c 5, c 3, c 17, c 3, c 5, c 3, c 7, c 5, c 3, c 11, c 3]
def node136 : Trace := s 957660786688 [c 7, c 3, c 3, c 11, c 3697, c 5, c 5]
def node137 : Trace := s 549751472128 [c 3, st, c 3, c 7, c 3, c 31, c 3, c 223, c 3, c 5, c 3, st, c 3, c 5, c 3, c 7, c 3, c 5, c 5, c 3, c 59, c 3, c 5, c 3, c 20897, c 3, c 5, c 7, c 3, st, c 3, c 5, c 3, c 7, c 3, c 5, c 3, c 3697, c 47, c 3, c 5, c 3, c 7, c 3, c 5, c 3, node136, c 5, c 3, c 17, c 3, c 5, c 3, c 7, c 3, c 5]
def node138 : Trace := s 14963449856 [c 3, c 233, c 3, node130, c 3, c 7, c 37, c 3, c 5, c 3, node131, c 3, c 7, c 3, c 5, c 3, c 59, c 3, c 3, c 5, c 3, node135, c 3, c 5, c 5, c 3, node137, c 3, c 5, c 3, c 5, c 3, c 47, c 3, c 5, c 3]
def node139 : Trace := s 4294967296 [c 3, c 33601, c 59, c 3, c 5, c 7, c 9241]
def node140 : Trace := s 4294967296 [c 3, c 33601, c 59, c 5, c 7, c 5, c 9241]
def node141 : Trace := s 4159667968 [node140, c 3, c 3, c 3, c 7, c 5]
def node142 : Trace := s 4435252352 [node139, c 3, c 3, c 33601, c 3, c 59, node141, c 3, c 3, c 5, c 7, c 3]
def node143 : Trace := s 4294967296 [c 3, c 3, c 33601, c 13, c 3, c 3, c 5, c 59, c 107, c 5, c 5, c 9241]
def node144 : Trace := s 4159667968 [node143, c 3, c 3, c 13, c 3, c 3, c 5, c 3, c 107, c 3, c 5]
def node145 : Trace := s 4294967296 [c 3, c 3, c 33601, c 13, c 3, c 3, c 5, c 59, c 107, c 3, c 3, c 9241]
def node146 : Trace := s 4294967296 [c 3, c 33601, c 59, c 3, c 3, c 7, c 9241]
def node147 : Trace := s 8589934592 [c 3, c 7, c 33601, c 3, c 59, c 3, c 1447, c 3, c 17, c 7, c 3, c 5, c 3, c 9241, c 3]
def node148 : Trace := s 4159667968 [node147, c 3, c 3, c 5, c 7, c 5]
def node149 : Trace := s 4435252352 [node146, c 3, c 3, c 33601, c 3, c 59, node148, c 3, c 5, c 3, c 7, c 3]
def node150 : Trace := s 4294967296 [c 3, c 3, c 33601, c 13, c 3, c 3, c 5, c 59, c 107, c 3, c 5, c 9241]
def node151 : Trace := s 4159667968 [node150, c 3, c 3, c 13, c 3, c 3, c 5, c 3, c 107, c 5, c 5]
def node152 : Trace := s 4294933376 [c 3, node145, c 13, c 3, c 3, c 33601, c 3, c 13, c 5, c 3, node149, c 3, c 5, c 5, c 3, c 3, c 107, node151, c 3, c 5, c 3]
def node153 : Trace := s 4294933504 [c 31, c 3, c 7, c 3, c 233, c 3, node128, c 3, st, c 3, c 5, c 3, c 13, c 3, c 11, c 3, c 7, c 3, c 19, c 3, c 33601, c 5, c 3, node138, c 3, c 5, c 3, c 13, c 3, c 5, c 3, c 37, c 3, c 5, c 3, c 23, c 3, c 31, c 3, node142, c 3, c 5, c 3, c 5, c 3, c 7, c 3, c 5, c 3, c 13, c 3, c 113, c 3, c 107, c 3, c 2239, c 3, c 5, c 3, node144, c 3, c 17, c 3, c 5, c 3, node152, c 3, c 5]
def node154 : Trace := s 519958528 [c 3, c 31, c 3, c 7, c 3, c 5, c 3, node126, c 3, c 5, c 1531, c 3, c 11, c 3, c 7, c 3, c 5, c 3, node127, c 3, c 7, c 3, c 5, c 3, c 37, c 23, c 3, c 31, st, c 3, c 5, c 3, c 7, c 13, c 3, c 3, node153, c 3, c 229, c 3, c 5, c 3, c 2239, c 3, c 5]
def node155 : Trace := s 519958528 [c 3, c 7, c 37, c 3, c 3, c 3, c 5]
def node156 : Trace := s 467664896 [c 7, c 3, c 3, c 7, c 3, node155, c 3, c 37, c 229, c 3, c 19, c 3, c 5, c 3]
def node157 : Trace := s 519958528 [c 3, c 37, c 3, c 3, c 5, c 5]
def node158 : Trace := s 467607808 [c 3, node157, c 37, c 3, c 3, c 5]
def node159 : Trace := s 519958528 [c 3, c 5, c 7, c 3, c 37, c 31, c 3, c 3, c 5]
def node160 : Trace := s 10183180288 [c 7, c 5, c 3, c 5, c 3, c 5, c 5]
def node161 : Trace := s 8319336448 [c 3, node160, c 3, c 5, c 5, c 9241, c 5]
def node162 : Trace := s 8589934592 [c 3, c 7, node161, c 3, c 3, st, c 3, c 5, c 5, c 3, c 3, c 5, c 9241, c 3]
def node163 : Trace := s 20366360576 [c 7, c 3, c 5, c 3, c 5, c 3, c 17, c 3, c 3, c 5, c 5, c 3, c 5, c 3]
def node164 : Trace := s 16638672896 [c 3, c 7, node163, c 3, c 3, c 5, c 5, c 3, c 3, c 17, c 9241, c 3, c 5, c 3]
def node165 : Trace := s 10183180288 [c 7, c 3, c 5, c 5, c 17, c 3, c 5]
def node166 : Trace := s 8589934592 [c 3, c 7, node164, c 3, c 3, node165, c 3, c 5, c 3, c 5, c 3, c 17, c 9241, c 3]
def node167 : Trace := s 10183180288 [c 7, c 5, c 5, c 17, c 5, c 5]
def node168 : Trace := s 8319336448 [c 3, node167, c 3, c 5, c 3, c 5]
def node169 : Trace := s 10183180288 [c 7, c 3, c 5, c 5, c 17, c 5]
def node170 : Trace := s 8589866752 [c 3, node166, c 3, c 3, node168, c 3, c 5, c 3, node169, c 3, c 17, c 3, c 47, c 3, c 5, c 5, c 3, c 17]
def node171 : Trace := s 3740862464 [c 3, c 233, c 3, node162, st, c 3, c 5, c 3, c 37, c 3, c 5, c 3, c 3, c 5, c 3, c 17, c 5, c 3, node170, c 3, c 5, c 3, c 47, c 3]
def node172 : Trace := s 8589934592 [c 3, c 7, c 3, c 5, c 33601, c 3, c 13, c 3, c 3, st, c 3, c 19379, c 5, c 3, c 3, c 5, c 7, c 5, c 3, c 3, c 5, c 9241, c 3]
def node173 : Trace := s 8589934592 [c 3, c 7, c 33601, c 3, c 3, c 5, c 5, c 3, c 3, c 5, c 7, c 3, c 9241, c 3]
def node174 : Trace := s 4435252352 [node173, c 3, c 3, c 33601, c 17, c 3, c 3, c 5, c 4021, c 3, c 7, c 3]
def node175 : Trace := s 10183180288 [c 7, c 5, c 3, c 3, c 5, c 7, c 5, c 17, c 3, c 5]
def node176 : Trace := s 8589934592 [c 3, c 7, c 3, c 5, c 33601, c 3, c 13, c 3, c 3, node175, c 3, c 19379, c 5, c 3, c 3, c 5, c 7, c 3, c 5, c 3, c 17, c 9241, c 3]
def node177 : Trace := s 17179869184 [c 3, c 7, c 3, c 33601, c 3, c 7, c 3, c 5, c 3, c 3, c 5, c 3, c 3, c 17, c 3, c 7, c 3, c 5, c 9241, c 3, c 5]
def node178 : Trace := s 8870504704 [node177, c 3, c 7, c 3, c 33601, c 3, c 17, c 3, c 5, c 4021, c 3, c 5, c 5, c 3, c 17, c 7, c 3, c 5]
def node179 : Trace := s 8589866752 [c 3, node176, c 3, c 13, c 3, c 5, c 3, c 33601, c 3, c 3, c 13, c 3, c 5, c 3, st, node178, c 3, c 19379, c 5, c 3, c 3, c 17, c 3, c 7, c 4021, c 3, c 5, c 5, c 3, c 17]
def node180 : Trace := s 4159668224 [c 3, c 233, c 3, node172, c 5, c 3, c 13, c 3, c 7, c 3, c 19, c 3, c 3, c 5, c 3, c 13, c 37, c 3, c 5, c 3, c 31, c 3, node174, c 3, c 5, c 3, c 5, c 3, c 17, c 5, c 3, node179, c 3, c 5, c 3, c 4021, c 3]
def node181 : Trace := s 2217626176 [st, c 3, c 3, c 5, c 17, c 3, c 7]
def node182 : Trace := s 4294967296 [c 3, c 3, c 33601, c 13, st, c 197, c 3, c 3, c 3, c 5, c 3, c 3, c 9241]
def node183 : Trace := s 4294967296 [c 3, c 33601, st, c 3, c 3, c 3, c 7, c 9241]
def node184 : Trace := s 2217626176 [node183, c 3, c 3, c 5, c 17, c 5, c 7]
def node185 : Trace := s 4294933376 [c 3, node182, c 13, c 3, c 3, c 33601, c 3, c 13, c 3, st, c 3, c 197, c 5, c 3, c 5, c 3, node184, c 3, c 5, c 3, c 17, c 5, c 3]
def node186 : Trace := s 2147466752 [c 31, c 3, c 7, c 3, c 233, c 3, c 3, st, c 3, c 5, c 3, c 13, c 11, c 3, c 7, c 3, c 19, c 3, c 5, c 3, node171, c 3, c 5, c 3, c 5, c 3, node180, c 3, c 5, c 3, c 59, c 3, c 3041, c 3, c 7, c 3, c 5, c 3, c 5, c 3, c 37, c 3, c 5, c 23, c 3, c 31, c 3, node181, c 5, c 3, c 19, c 3, c 5, c 3, c 17, c 3, c 5, c 3, node185, c 3]
def node187 : Trace := s 536869888 [c 3, c 31, c 3, c 7, c 3, c 5, c 3, node156, c 3, c 5, c 3, c 11, c 3, c 7, c 3, c 3, c 5, c 3, node158, c 3, c 3, c 5, c 3, node159, c 3, c 59, c 3, c 3041, c 3, c 7, c 3, c 5, c 3, c 37, c 23, c 3, c 31, node186, c 3, c 229, c 3, c 7, c 5, c 3, c 19, c 3, c 5]
def node188 : Trace := s 233832448 [c 7, c 3, c 3, c 3, c 3, c 3, c 5]
def node189 : Trace := s 268433344 [c 31, c 3, c 7, c 3, node188, c 3, c 11, c 3, c 7, c 5, c 3, st, c 5, c 3, st, c 59, c 3, c 3041, c 3, c 5, c 3, c 23, c 3, c 3, c 5, c 3, c 13, c 17, c 3, c 5]
def node190 : Trace := s 134216704 [c 3, c 47, c 3, c 31, c 3, c 17, c 3, c 5, c 3, node125, c 3, c 1531, c 3, c 11, c 3, c 3, c 37, c 3, c 5, c 3, c 3, node154, c 3, c 5, c 3, c 59, c 3, c 5, c 3, c 7, c 3, c 5, c 23, c 5, c 3, node187, c 3, c 5, c 7, c 3, node189, c 3, c 229]
def node191 : Trace := s 67108736 [c 3, c 31, c 5, c 3, c 3, c 11, c 3, c 5, c 3, c 5, c 59, c 3, st, c 5, c 7, c 3, c 5, c 3]
def node192 : Trace := s 67108864 [c 3, c 7, c 3, c 47, c 3, c 31, c 3, c 3, c 5, c 3, c 17, c 3, c 5, c 3, st, c 3, c 7, c 3, c 1531, c 3, c 11, c 5, c 3, c 37, c 3, c 5, c 211, c 3, c 5, c 3, node124, c 3, c 5, c 59, c 13, c 3, node190, c 3, c 71, c 3, st, c 5, c 3, c 89, c 3, c 5, c 3, c 7, c 3, st, c 3, c 5, c 3, node191, c 3, c 5]
def node193 : Trace := s 16777088 [c 3, c 47, c 17, c 3, c 3, st, c 5, c 3, c 5, c 3, c 7, c 3]
def node194 : Trace := s 32497408 [c 3, c 5, c 7, c 7, c 3, c 5]
def node195 : Trace := s 33554176 [c 3, c 47, c 3, c 17, c 3, c 5, c 3, node194, c 3, c 5, c 3, c 7, c 3, c 7, c 3, c 7, c 3, st]
def node196 : Trace := s 16775152 [c 7, c 3, c 47, c 3, c 17, c 3, c 5, c 3, st, c 3, node195, c 3, c 3, c 5, c 3, c 5, c 3, c 7]
def node197 : Trace := s 8387584 [c 3, c 7, c 3, c 5, c 3, c 17, c 3, c 5, c 3, c 13, c 3, node193, c 89, c 3, c 5, node196, c 3, c 5]
def node198 : Trace := s 8388544 [c 3, c 17, c 3, c 3, c 3, c 5, c 7]
def node199 : Trace := s 4972288 [c 3, node192, c 3, c 7, c 3, c 3, c 13, c 3, c 5, c 3, st, c 3, node197, c 3, c 7, c 5, c 5, c 3, c 211, c 3, c 5, c 11, c 3, c 13, c 3, node198, c 5, c 3, c 89, c 3, c 5]
def node200 : Trace := s 2097152 [c 3, node89, c 3, c 7, c 3, c 13, c 3, c 5, node121, c 3, node122, c 3, node199, c 3, c 5, c 3, c 5, c 3, c 211, c 3, c 11, c 3, c 13, c 3]
def node201 : Trace := s 1048576 [c 3, c 3, st, c 5, c 211, st]
def node202 : Trace := s 1048576 [c 3, c 3, c 5, c 211, c 3, st]
def node203 : Trace := s 2097148 [c 3, c 5, c 3, c 3, c 3, c 5]
def node204 : Trace := s 2097152 [c 3, c 7, c 3, c 5, c 5, c 3, c 211, c 3, c 17, c 3, node203, c 3]
def node205 : Trace := s 1048444 [node204, c 3, c 5, c 211, c 17]
def node206 : Trace := s 1048448 [c 3, node202, c 13, c 3, c 3, c 5, c 3, c 211, node205, c 3]
def node207 : Trace := s 2097148 [c 3, c 5, c 3, c 89, st, c 5]
def node208 : Trace := s 2096896 [c 3, c 5, c 3, c 89, node207, st]
def node209 : Trace := s 2097148 [c 3, c 5, c 3, c 3, c 89, c 5]
def node210 : Trace := s 2097152 [c 3, c 7, c 3, c 5, node208, c 3, c 211, c 3, c 3, c 89, node209, c 3]
def node211 : Trace := s 4194296 [c 3, c 7, c 5, c 3, c 3, c 5, c 89, c 3, c 13, c 3, c 5, c 3]
def node212 : Trace := s 4194304 [c 3, c 7, c 3, c 3, c 5, c 3, c 211, c 3, c 5, c 3, c 89, c 3, c 3, c 13, c 3, node211, c 3, c 5]
def node213 : Trace := s 8388592 [c 3, c 7, c 3, c 5, c 3, c 17, c 3, c 5, c 3, c 89, c 3, c 5, c 3, c 41, c 3, c 5, c 3, c 7]
def node214 : Trace := s 8388608 [c 3, c 7, c 3, c 47, c 3, c 5, c 3, c 17, c 211, c 3, c 5, c 3, c 3, c 89, c 3, c 5, c 17, c 3, c 41, c 3, node213, c 3, c 5, c 3]
def node215 : Trace := s 2096888 [node214, c 3, c 3, c 5, c 211, c 3, c 3, c 89, c 17, c 3]
def node216 : Trace := s 2096896 [c 3, node212, c 3, c 13, c 3, c 5, c 3, c 211, c 3, c 5, c 3, c 89, node215, c 3, c 13]
def node217 : Trace := s 1243072 [c 3, node210, c 3, c 3, c 13, c 3, node216, c 3, st, c 5, c 3, c 211, c 5, c 3, c 89]
def node218 : Trace := s 1015552 [node200, c 3, node201, c 3, c 13, c 3, c 3, node206, c 3, node217, c 3, c 5, c 5, c 3, c 211]
def node219 : Trace := s 524224 [c 3, c 13, c 5, c 3, st]
def node220 : Trace := s 1048576 [c 3, c 3, c 3, st, c 3, st]
def node221 : Trace := s 1048576 [c 3, c 3, c 3, c 3, c 3, st]
def node222 : Trace := s 1048576 [c 3, c 3, c 3, c 3, c 17, st]
def node223 : Trace := s 1048444 [node222, c 3, c 3, c 3, c 17]
def node224 : Trace := s 1048448 [c 3, node221, c 13, c 3, c 5, c 3, c 5, c 3, node223, c 3]
def node225 : Trace := s 621536 [c 3, node220, c 3, c 13, c 3, c 5, node224, c 3, c 5, c 3]
def node226 : Trace := s 621568 [c 7, c 3, node84, c 3, st, c 17, c 3, c 5, c 3, c 13, c 5, c 3, node218, c 3, c 5, c 3, c 7, c 3, node219, c 3, c 5, c 3, node225, c 3, c 5]
def node227 : Trace := s 262144 [c 3, c 3, c 3, st, c 5, c 11]
def node228 : Trace := s 253888 [node227, c 3, c 3, c 3, c 5]
def node229 : Trace := s 4062208 [c 7, c 3, c 3, c 3, c 233, c 3, c 3, c 5]
def node230 : Trace := s 3538564 [c 7, c 3, c 233, c 3, c 3, c 13]
def node231 : Trace := s 4062208 [c 7, c 3, c 3, c 3, c 233, c 3, c 5, c 5]
def node232 : Trace := s 3538564 [c 7, c 3, c 233, c 3, c 5, c 13]
def node233 : Trace := s 4194296 [c 3, c 7, c 5, c 3, c 5, c 3, c 13, c 3, node231, c 3, node232, c 3, c 233, c 3, c 3, st, c 5, c 3]
def node234 : Trace := s 4194304 [c 3, c 7, c 3, c 3, c 5, c 3, c 3, c 5, c 3, c 3, c 13, c 3, c 3, node229, c 3, node230, c 3, c 3, c 233, c 3, c 13, c 3, st, node233, c 3, c 5]
def node235 : Trace := s 2097152 [c 3, node234, c 3, c 7, c 3, c 13, c 3, c 5, c 3, c 11, c 3, c 5, c 11, c 3, c 13, c 3, c 5, c 3, st, st, c 3, c 19, c 3, c 233, c 11, c 3, c 13, c 3]
def node236 : Trace := s 1048576 [c 3, c 3, c 3, c 3, c 3, c 3, st]
def node237 : Trace := s 4194296 [c 3, c 7, c 5, c 3, c 5, c 3, c 13, c 3, c 233, c 3, c 3, c 5, c 5, c 3]
def node238 : Trace := s 2097152 [c 3, c 7, c 3, c 5, c 3, c 5, c 3, c 13, c 3, c 233, c 211, c 3, node237, c 3]
def node239 : Trace := s 2031104 [st, c 3, node238, c 3, c 3, c 13, c 3, c 5, c 3, c 11, c 3, c 5, c 11, c 3, c 13, c 7, c 3, c 19, c 3, c 5, c 3, c 211, c 3]
def node240 : Trace := s 1048448 [c 3, c 7, c 3, node235, c 3, node236, c 17, c 3, c 5, c 3, c 13, c 3, st, c 3, c 5, c 3, c 11, c 3, c 11, c 3, c 5, c 3, node239, c 3, c 5, c 3, c 181, c 3, c 7, c 3, c 19, c 3]
def node241 : Trace := s 131072 [c 3, c 7, c 3, node48, c 3, c 17, c 3, c 5, c 3, node226, c 3, c 5, c 3, c 5, c 3, node228, node240, c 3, c 7, c 3]
def node242 : Trace := s 77696 [c 7, c 3, c 17, c 3, c 5, c 3, c 5, c 3]
def node243 : Trace := s 1048576 [c 3, c 3, st, c 5, c 13, st]
def node244 : Trace := s 8388544 [c 3, c 17, c 5, st, c 3, c 7]
def node245 : Trace := s 8388592 [c 3, c 7, c 3, c 5, c 3, c 17, c 3, node244, c 3, c 89, c 3, c 5, c 5, c 3, st, c 5, c 3, c 7]
def node246 : Trace := s 4061696 [c 3, c 7, c 5, c 3, c 13, c 3, c 89, c 3, node245, c 3, c 5, c 3]
def node247 : Trace := s 4194296 [c 3, c 7, c 5, c 3, c 3, c 5, c 11, c 3, st, c 89, c 3, c 5, c 3]
def node248 : Trace := s 4194304 [c 3, c 7, c 3, c 3, c 5, c 3, node246, c 3, c 5, c 11, c 13, c 3, st, c 3, c 89, c 3, node247, c 3, c 5]
def node249 : Trace := s 2030848 [c 3, c 5, c 13, c 89, c 5]
def node250 : Trace := s 2486144 [c 3, node248, c 3, c 7, c 3, c 13, c 3, c 5, c 5, c 3, node249, c 3, c 11, c 3, c 13, c 3, c 5, c 3, c 89, c 3]
def node251 : Trace := s 1048576 [c 3, node243, c 3, c 3, c 13, c 3, c 5, c 3, st, node250, c 3, c 5, c 11, c 3, c 13]
def node252 : Trace := s 8388592 [c 3, c 7, c 3, c 5, c 3, c 17, c 3, c 11, c 3, c 5, c 3, c 17, c 5, c 3, c 7]
def node253 : Trace := s 4194304 [c 3, c 7, c 3, c 3, c 5, c 3, c 5, c 3, c 11, c 3, c 5, c 3, node252, c 3, c 5]
def node254 : Trace := s 2030848 [c 3, st, c 3, node253, c 3, c 5, c 3, c 13, c 3, c 5, c 3, st, c 3, c 5, c 3, c 5, c 3, c 7, c 3, c 5]
def node255 : Trace := s 1048576 [c 3, c 3, st, c 3, st]
def node256 : Trace := s 621536 [c 3, node255, c 3, c 13, c 5, c 3, c 5, c 3]
def node257 : Trace := s 621568 [c 7, c 3, node251, c 3, st, c 17, c 3, c 5, c 3, c 13, c 3, node254, c 3, c 5, c 3, c 5, c 3, node256, c 3, c 5]
def node258 : Trace := s 262144 [c 3, c 3, c 3, c 3, c 11]
def node259 : Trace := s 253856 [c 3, node258, c 5, c 3, c 5, c 3, c 5, c 3]
def node260 : Trace := s 126944 [st, c 3, c 7, c 3, c 3, c 17, c 3, c 5, c 3, node257, c 3, c 5, c 5, c 3, node259, c 3]
def node261 : Trace := s 63488 [c 3, node241, c 3, c 7, c 5, c 3, c 17, c 3, c 5, c 3, node242, c 3, node260, c 3, c 5, c 3]
def node262 : Trace := s 19456 [c 3, c 23, c 3, node47, c 3, st, c 3, node261, c 3, c 59, c 3, st, c 3, c 5, c 3, c 5, st, c 3, c 5, c 3, st]
def node263 : Trace := s 32764 [c 3, c 3, c 19, c 3, c 181]
def node264 : Trace := s 32768 [c 3, c 7, c 71, c 3, c 3, c 19, c 17, c 3, node263, c 3]
def node265 : Trace := s 65528 [c 3, c 7, c 3, c 167, c 3, c 5, c 3, c 5, c 181, c 3]
def node266 : Trace := s 32768 [c 3, c 7, c 71, c 3, c 17, c 3, c 83, c 3, node265, c 3]
def node267 : Trace := s 15856 [node266, c 71, c 17, c 83]
def node268 : Trace := s 14272 [c 23, c 3, node264, c 11, c 3, c 71, c 7, c 3, node267, c 5, c 3, c 17]
def node269 : Trace := s 7936 [c 3, c 23, c 3, c 3, c 11, c 3, node268, c 3, c 5, c 7, c 3, st]
def node270 : Trace := s 7936 [c 3, c 3, c 3, st]
def node271 : Trace := s 7136 [c 23, c 3, c 11, c 3, c 3, node270, c 3, c 7, c 5, c 3]
def node272 : Trace := s 3584 [c 3, c 7, c 3, c 23, c 3, node262, c 3, c 11, c 13, c 3, node269, c 3, c 11, c 3, c 5, c 3, node271, c 3]
def node273 : Trace := s 2428 [c 23, c 3, c 7, c 5]
def node274 : Trace := s 1984 [c 3, c 3, node273, c 7]
def node275 : Trace := s 2428 [c 23, c 3, c 3, c 5, c 5]
def node276 : Trace := s 2432 [c 3, c 23, c 5, c 3, node274, c 3, c 3, c 5, node275, c 3]
def node277 : Trace := s 4856 [c 23, c 3, c 3, st, c 5, c 3]
def node278 : Trace := s 2432 [c 3, c 23, c 5, c 3, node277, c 3]
def node279 : Trace := s 1736 [c 7, c 3, node278, c 3, c 5, c 3]
def node280 : Trace := s 1024 [c 3, st, c 3, c 7, c 3, c 5, c 3, node272, c 3, c 5, st, c 3, st, c 3, node276, c 5, c 3, st, c 3, c 13, c 3, st, node279, c 3]
def node281 : Trace := s 304 [c 3, st, c 11, c 7]
def node282 : Trace := s 256 [c 3, st, node281, c 11]
def node283 : Trace := s 2048 [c 3, c 7, c 3, c 23, st, c 3, c 5, c 3, c 3, c 5, c 3, c 7, c 11, c 3, c 11, c 3, c 5, c 3, st]
def node284 : Trace := s 896 [c 3, c 7, c 5, c 3, c 5, c 3]
def node285 : Trace := s 608 [c 3, node283, c 3, c 7, c 5, c 3, node284, c 3, st, c 3, c 5, c 3, c 11]
def node286 : Trace := s 160 [node280, c 3, node282, c 3, c 5, c 3, node285, c 3, st]
def node287 : Trace := s 1024 [c 3, c 7, c 3, c 3, c 11, c 3, c 3, c 5, c 3, c 3, c 7, c 3, c 11, c 3, c 5]
def node288 : Trace := s 16384 [c 3, c 3, c 53, st]
def node289 : Trace := s 13312 [c 23, c 3, node288, c 3, c 7, c 3, c 5, c 3, c 53]
def node290 : Trace := s 5056 [c 3, c 23, c 3, c 3, node289, c 3, c 13, c 3, c 7]
def node291 : Trace := s 2560 [st, c 3, c 7, c 3, c 23, st, c 3, c 5, c 3, st, st, c 3, node290, c 3, c 7, st]
def node292 : Trace := s 832 [st, c 3, c 7, c 3, c 11, c 3, c 5, c 3, st]
def node293 : Trace := s 448 [c 3, st, c 3, node287, c 3, st, c 3, node291, c 3, c 11, c 5, c 3, node292, c 3, c 5, c 3, c 7]
def node294 : Trace := s 64 [c 3, node43, c 3, c 3, node286, c 3, node293, c 3, c 5]
def node295 : Trace := s 24 [node294, c 3, c 3, st]
def node296 : Trace := s 8 [node20, node295]
def node297 : Trace := s 3 [node296]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem finite_search : check 48 3 one [] node297 = true := by decide +kernel

end UnitarySupport

namespace UnitarySupport

def noProperDivisor (q : Nat) : Prop :=
  ∀ d, 1 < d → d < q → q % d ≠ 0

def nextFree (free : List Nat) (q : Nat) : List Nat :=
  (free.filter (fun r => (q+1)%r != 0)) ++ [q]

-- These are conditions on the ordered remaining primes, independent of any
-- particular search tree. A lower bound on the complete support product
-- implies the upper test cannot fall below two at an empty prefix interval.
def Fits (lo : Nat) (v : Ratio) (free : List Nat) (xs : List Nat) : Prop :=
  v.num < 2*v.den ∧
    (∀ k, lo ≤ k → (∀ p ∈ xs, k ≤ p) → belowTwo (upper v free k) = false) ∧
    match xs with
    | [] => True
    | q::qs =>
      lo ≤ q ∧ (∀ r ∈ qs, q < r) ∧ noProperDivisor q ∧
      (∀ hi, q ≤ hi → hi+1 < 2^44 → q ∈ candidates free lo hi) ∧
      Fits (q+1) (v.times (unitRatio q)) (nextFree free q) qs

theorem partner_of_mem {α β : Type} {a : α} :
    ∀ (xs : List α) (ys : List β), xs.length = ys.length → a ∈ xs →
      ∃ b, (a,b) ∈ xs.zip ys := by
  intro xs
  induction xs with
  | nil => simp
  | cons x xs ih =>
    intro ys
    cases ys with
    | nil => simp
    | cons y ys =>
      simp only [List.length_cons, Nat.add_right_cancel_iff, List.mem_cons, List.zip_cons_cons]
      intro len mem
      rcases mem with rfl | mem
      · exact ⟨y, by simp⟩
      · obtain ⟨b,hb⟩ := ih ys len mem
        exact ⟨b, Or.inr hb⟩

theorem checked_excludes (fuel : Nat) :
    ∀ (lo : Nat) (v : Ratio) (free : List Nat) (tree : Trace) (xs : List Nat),
      noProperDivisor (lo-1) → check fuel lo v free tree = true →
      ¬ Fits lo v free xs := by
  induction fuel with
  | zero => simp [check]
  | succ fuel ih =>
    intro lo v free tree xs prior success fits
    rw [Fits.eq_def] at fits
    obtain ⟨abundance, interval, step⟩ := fits
    cases tree with
    | composite d =>
      simp only [check, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at success
      exact (prior d success.1.1 success.1.2) success.2
    | stop =>
      have small : belowTwo v = true := by simpa [belowTwo] using abundance
      simp only [check, small, Bool.not_true, Bool.false_or] at success
      have lower : ∀ p ∈ xs, lo ≤ p := by
        cases xs with
        | nil => simp
        | cons q qs =>
          rcases step with ⟨leq, sorted, _⟩
          intro p hp
          rcases List.mem_cons.mp hp with rfl | hp
          · exact leq
          · exact Nat.le_trans leq (Nat.le_of_lt (sorted p hp))
      have bound := interval lo (Nat.le_refl lo) lower
      simp [success] at bound
    | split hi children =>
      simp only [check, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at success
      obtain ⟨⟨⟨⟨leHi, cap⟩, bound⟩, lengthEq⟩, subtrees⟩ := success
      cases xs with
      | nil =>
        have h := interval (hi+1) (by omega) (by simp)
        simp [bound] at h
      | cons q qs =>
        obtain ⟨leQ, sorted, prime, generated, tail⟩ := step
        by_cases inside : q ≤ hi
        · obtain ⟨child,mem⟩ := partner_of_mem _ children lengthEq (generated hi inside cap)
          have accepted := List.all_eq_true.mp subtrees (q,child) mem
          apply ih (q+1) (v.times (unitRatio q)) (nextFree free q) child qs _ accepted tail
          simpa using prime
        · have h := interval (hi+1) (by omega) (by
            intro p hp
            rcases List.mem_cons.mp hp with rfl | hp
            · omega
            · have := sorted p hp
              omega)
          simp [bound] at h

end UnitarySupport

namespace UnitarySupport

-- Subset products, expressed without generating a power set in the proof.
inductive SelectProduct : Nat → List Nat → Nat → Prop where
  | done (w) : SelectProduct w [] w
  | skip {w r rs u} : SelectProduct w rs u → SelectProduct w (r::rs) u
  | take {w r rs u} : SelectProduct (w*r) rs u → SelectProduct w (r::rs) u

theorem SelectProduct.le {w rs u} (h : SelectProduct w rs u)
    (pos : ∀ r ∈ rs, 1 ≤ r) : w ≤ u := by
  induction h with
  | done => exact Nat.le_refl _
  | skip h ih => exact ih (fun r hr => pos r (by simp [hr]))
  | @take w r rs u h ih =>
    have hr : 1 ≤ r := pos r (by simp)
    have hw : w ≤ w*r := by simpa using Nat.mul_le_mul_left w hr
    exact Nat.le_trans hw (ih (fun p hp => pos p (by simp [hp])))

theorem SelectProduct.cover {w rs u} (h : SelectProduct w rs u)
    (pos : ∀ r ∈ rs, 1 ≤ r) (hi : Nat) (small : 2*u ≤ hi+1) :
    ∀ (base : List Nat), w ∈ base →
      u ∈ rs.foldl (fun choices r => choices ++ choices.filterMap (fun x =>
        if 2*x*r ≤ hi+1 then some (x*r) else none)) base := by
  induction h with
  | done => simp
  | skip h ih =>
    intro base mem
    apply ih (fun r hr => pos r (by simp [hr])) small
    exact List.mem_append_left _ mem
  | @take w r rs u h ih =>
    intro base mem
    have tailPos : ∀ p ∈ rs, 1 ≤ p := fun p hp => pos p (by simp [hp])
    have ok : 2*w*r ≤ hi+1 := by
      rw [Nat.mul_assoc]
      exact Nat.le_trans (Nat.mul_le_mul_left 2 (h.le tailPos)) small
    apply ih tailPos small
    apply List.mem_append_right
    exact List.mem_filterMap.mpr ⟨w,mem,by simp [ok]⟩

theorem covers_next {q lo hi i u : Nat} {free : List Nat}
    (large : lo ≤ q) (small : q ≤ hi) (cap : hi+1 < 2^44)
    (positive : ∀ p ∈ free, 1 ≤ p) (hu : 1 ≤ u)
    (parts : SelectProduct 1 free u) (shape : q+1 = 2^(i+1)*u) :
    q ∈ candidates free lo hi := by
  have p2 : 2 ≤ 2^(i+1) := by
    exact Nat.le_trans (by decide : 2 ≤ 2^1) (Nat.pow_le_pow_right (by decide) (by omega))
  have room : 2*u ≤ hi+1 := by
    have h := Nat.mul_le_mul_right u p2
    omega
  have bits : i < 44 := by
    apply Classical.byContradiction
    intro hn
    have big : 44 ≤ i := by omega
    have h : 2^44 ≤ 2^(i+1) := Nat.pow_le_pow_right (by decide) (by omega)
    have hv : 2^(i+1) ≤ 2^(i+1)*u := by
      simpa using Nat.mul_le_mul_left (2^(i+1)) hu
    omega
  apply List.mem_flatMap.mpr
  refine ⟨u, parts.cover positive hi room [1] (by simp), ?_⟩
  apply List.mem_filterMap.mpr
  refine ⟨i, List.mem_range.mpr bits, ?_⟩
  have hq : 2^(i+1)*u-1 = q := by omega
  simp [hq, large, small]

theorem no_fitting_support (xs : List Nat) : ¬ Fits 3 one [] xs := by
  apply checked_excludes 48 3 one [] _ xs _ finite_search
  intro d hd hlt
  omega

end UnitarySupport

namespace UnitarySupport

def smallDivisors : List Nat :=
  [3, 7, 31, 127, 23, 47, 233, 223, 13367, 431, 2351, 6361, 179951]

theorem mersenne_table :
    (List.range 61).all (fun k =>
      let q := 2^k-1
      q < 2 || mersenneBelow61.contains q ||
        smallDivisors.any (fun d => 1 < d && d < q && q%d == 0)) = true := by
  decide +kernel

theorem mersenne_membership {q k : Nat} (hq : 2 ≤ q) (hk : k < 61)
    (factorFree : noProperDivisor q) (successor : q+1 = 2^k) :
    q ∈ mersenneBelow61 := by
  have h := List.all_eq_true.mp mersenne_table k (List.mem_range.mpr hk)
  have eq : 2^k-1 = q := by omega
  simp only [eq, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with (small | mem) | divisor
  · omega
  · simpa using mem
  · obtain ⟨d, _, ok⟩ := List.any_eq_true.mp divisor
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at ok
    exact False.elim (factorFree d ok.1.1 ok.1.2 ok.2)

end UnitarySupport

namespace UnitarySupport

def B (x : Nat) : Rat := (x + 1 : Rat) / (x - 1 : Rat)
def A (x : Nat) : Rat := (x + 1 : Rat) / (x : Rat)

theorem cross_le {a b c d : Rat} (hb : 0 < b) (hd : 0 < d)
    (h : a*d ≤ c*b) : a/b ≤ c/d := by
  have eb := Rat.div_mul_cancel (a := a) (show b ≠ 0 by grind)
  have ed := Rat.div_mul_cancel (a := c) (show d ≠ 0 by grind)
  apply Rat.le_of_mul_le_mul_right (c := b*d) _ (Rat.mul_pos hb hd)
  calc
    a / b * (b * d) = a * d := by rw [← Rat.mul_assoc, eb]
    _ ≤ c * b := h
    _ = c / d * (b * d) := by rw [Rat.mul_comm b d, ← Rat.mul_assoc, ed]

theorem one_le_B {p : Nat} (hp : 2 ≤ p) : 1 ≤ B p := by
  have cp : (2 : Rat) ≤ (p : Rat) := Rat.natCast_le_natCast.mpr hp
  have pos : (0 : Rat) < (p : Rat)-1 := by grind
  have E := Rat.div_mul_cancel (a := (p+1 : Rat)) (show (p : Rat)-1 ≠ 0 by grind)
  apply Rat.le_of_mul_le_mul_right (c := (p : Rat)-1) _ pos
  simpa [B] using (show 1*((p : Rat)-1) ≤ ((p+1 : Rat)/((p : Rat)-1))*((p : Rat)-1) by rw [E]; grind)

theorem one_le_A {p : Nat} (hp : 2 ≤ p) : 1 ≤ A p := by
  have cp : (2 : Rat) ≤ (p : Rat) := Rat.natCast_le_natCast.mpr hp
  have pos : (0 : Rat) < (p : Rat) := by grind
  have E := Rat.div_mul_cancel (a := (p+1 : Rat)) (show (p : Rat) ≠ 0 by grind)
  apply Rat.le_of_mul_le_mul_right (c := (p : Rat)) _ pos
  change 1 * (p : Rat) ≤ ((p+1 : Rat)/p)*p
  rw [E]
  grind

theorem B_antitone {p q : Nat} (hp : 2 ≤ p) (hpq : p ≤ q) : B q ≤ B p := by
  have cp : (2 : Rat) ≤ (p : Rat) := Rat.natCast_le_natCast.mpr hp
  have cq : (p : Rat) ≤ (q : Rat) := Rat.natCast_le_natCast.mpr hpq
  apply cross_le <;> grind

theorem charge_step {p : Nat} (hp : 2 ≤ p) : A p * B (2*p-1) = B p := by
  have cp : (2 : Rat) ≤ (p : Rat) := Rat.natCast_le_natCast.mpr hp
  have pos : (0 : Rat) < (p : Rat)-1 := by grind
  have eqn : 2*p-1+1 = 2*p := by omega
  have eqc := congrArg (fun n : Nat => (n : Rat)) eqn
  simp only [Rat.natCast_add, Rat.natCast_mul, Rat.natCast_ofNat] at eqc
  have eq : (↑(2*p-1) : Rat) = 2*(p : Rat)-1 := by grind
  unfold A B
  rw [eq]
  grind

def mass (f : Nat → Rat) : List Nat → Rat
  | [] => 1
  | x::xs => f x * mass f xs

theorem mass_append (f : Nat → Rat) (xs ys : List Nat) :
    mass f (xs ++ ys) = mass f xs * mass f ys := by
  induction xs with
  | nil => simp [mass]
  | cons x xs ih => simp [mass, ih, Rat.mul_assoc]

theorem mass_ge_one (f : Nat → Rat) (xs : List Nat) (hf : ∀ x ∈ xs, 1 ≤ f x) :
    1 ≤ mass f xs := by
  induction xs with
  | nil => simp [mass]
  | cons x xs ih =>
    have hx := hf x (by simp)
    have ht := ih (fun y hy => hf y (by simp [hy]))
    have h := Rat.mul_le_mul_of_nonneg_right hx (show 0 ≤ mass f xs by grind)
    simp only [mass]
    grind

def slot (k r : Nat) : Rat := B (max k (2*r-1))

theorem slot_ge_one {k : Nat} (hk : 2 ≤ k) (r : Nat) : 1 ≤ slot k r :=
  one_le_B (Nat.le_trans hk (Nat.le_max_left ..))

theorem filter_credit (f : Nat → Rat) (g : Nat → Bool) (xs : List Nat)
    (hf : ∀ r, 1 ≤ f r) : mass f (xs.filter g) ≤ mass f xs := by
  induction xs with
  | nil => simp [mass]
  | cons x xs ih =>
    have rem := mass_ge_one f xs (fun r _ => hf r)
    have cost := hf x
    cases hx : g x with
    | true =>
      simp only [List.filter_cons, hx, if_true, mass]
      exact Rat.mul_le_mul_of_nonneg_left ih (by grind)
    | false =>
      simp only [List.filter_cons, hx, Bool.false_eq_true, if_false, mass]
      have h := Rat.mul_le_mul_of_nonneg_right cost (show 0 ≤ mass f xs by grind)
      grind

theorem spent_credit (f : Nat → Rat) (g : Nat → Bool) (xs : List Nat)
    (hf : ∀ r, 1 ≤ f r) {r : Nat} (hr : r ∈ xs) (used : g r = false) :
    f r * mass f (xs.filter g) ≤ mass f xs := by
  induction xs with
  | nil => simp at hr
  | cons x xs ih =>
    have hfr := hf r
    have hfx := hf x
    rcases List.mem_cons.mp hr with he | ht
    · subst x
      simp only [List.filter_cons, used, Bool.false_eq_true, if_false, mass]
      exact Rat.mul_le_mul_of_nonneg_left (filter_credit f g xs hf) (by grind)
    · have rem := ih ht
      cases hx : g x with
      | true =>
        simp only [List.filter_cons, hx, if_true, mass]
        have h := Rat.mul_le_mul_of_nonneg_left rem (show 0 ≤ f x by grind)
        have eq : f r * (f x * mass f (xs.filter g)) = f x * (f r * mass f (xs.filter g)) := by grind only
        rw [eq]
        exact h
      | false =>
        simp only [List.filter_cons, hx, Bool.false_eq_true, if_false, mass]
        have tailPos := mass_ge_one f xs (fun r _ => hf r)
        have h := Rat.mul_le_mul_of_nonneg_right hfx (show 0 ≤ mass f xs by grind)
        grind

-- The roots are listed explicitly so that the Mersenne tail is charged once.
inductive ForestWith (rootOK : Nat → Prop) : List Nat → List Nat → List Nat → Prop where
  | nil (free) : ForestWith rootOK free [] []
  | root {p ps free roots} (ok : rootOK p) (rest : ForestWith rootOK (nextFree free p) ps roots) :
      ForestWith rootOK free (p::ps) (p::roots)
  | edge {p ps free roots r} (used : r ∈ free) (divides : (p+1)%r = 0)
      (distance : 2*r ≤ p+1) (rest : ForestWith rootOK (nextFree free p) ps roots) :
      ForestWith rootOK free (p::ps) roots

def MersennePrime (q : Nat) : Prop := noProperDivisor q ∧ ∃ j, q+1 = 2^j

abbrev Forest := ForestWith MersennePrime

theorem ForestWith.mem_of_root {ok f t rs} (forest : ForestWith ok f t rs) : ∀ x ∈ rs, x ∈ t := by
  induction forest with
  | nil => simp
  | root _ _ hi => grind
  | edge _ _ _ _ hi => grind

theorem forest_bound {ok free ps roots} (forest : ForestWith ok free ps roots) (k : Nat) (hk : 2 ≤ k)
    (small : ∀ p ∈ ps, k ≤ p) :
    mass A ps ≤ mass (slot k) free * mass B roots := by
  induction forest with
  | nil free => simpa [mass] using mass_ge_one (slot k) free (fun r _ => slot_ge_one hk r)
  | @root p ps free roots _ rest ih =>
    have pk := small p (by simp)
    have hp : 2 ≤ p := by omega
    have hm : max k (2*p-1) = 2*p-1 := Nat.max_eq_right (by omega)
    have ba := one_le_A hp
    have ih' := ih (fun q hq => small q (by simp [hq]))
    have filtered := filter_credit (slot k) (fun r => (p+1)%r != 0) free (slot_ge_one hk)
    have rootsGe : 1 ≤ mass B roots := by
      apply mass_ge_one
      intro q hq
      apply one_le_B
      exact Nat.le_trans hk (small q (by simp [rest.mem_of_root q hq]))
    have pGe := one_le_B hp
    have mid := Rat.mul_le_mul_of_nonneg_left ih' (show 0 ≤ A p by grind)
    have endpoint := Rat.mul_le_mul_of_nonneg_right filtered
      (Rat.mul_nonneg (show 0 ≤ B p by grind) (show 0 ≤ mass B roots by grind))
    simp only [nextFree, mass_append, mass, Rat.mul_one, slot, hm] at mid
    simp only [mass]
    calc
      _ ≤ _ := mid
      _ = mass (slot k) (free.filter (fun r => (p+1)%r != 0)) * (B p * mass B roots) := by
        rw [← charge_step hp]
        grind only
      _ ≤ _ := endpoint
  | @edge p ps free roots r used divides distance rest ih =>
    have pk := small p (by simp)
    have hp : 2 ≤ p := by omega
    have hm : max k (2*p-1) = 2*p-1 := Nat.max_eq_right (by omega)
    have ba := one_le_A hp
    have ih' := ih (fun q hq => small q (by simp [hq]))
    have charge := spent_credit (slot k) (fun r => (p+1)%r != 0) free (slot_ge_one hk) used
      (by simp [divides])
    have compare : B p ≤ slot k r := B_antitone (Nat.le_trans hk (Nat.le_max_left ..))
      (Nat.max_le.mpr ⟨pk, by omega⟩)
    have fr := mass_ge_one (slot k) (free.filter (fun r => (p+1)%r != 0))
      (fun t _ => slot_ge_one hk t)
    have cost := Rat.mul_le_mul_of_nonneg_right compare (show
        0 ≤ mass (slot k) (free.filter (fun r => (p+1)%r != 0)) by grind)
    have paid := Rat.le_trans cost charge
    have rootsGe := mass_ge_one B roots (fun q hq => one_le_B
      (Nat.le_trans hk (small q (by simp [rest.mem_of_root q hq]))))
    have mid := Rat.mul_le_mul_of_nonneg_left ih' (show 0 ≤ A p by grind)
    have endpoint := Rat.mul_le_mul_of_nonneg_right paid (show 0 ≤ mass B roots by grind)
    simp only [nextFree, mass_append, mass, Rat.mul_one, slot, hm] at mid
    simp only [mass]
    calc
      _ ≤ _ := mid
      _ = (B p * mass (slot k) (free.filter (fun r => (p+1)%r != 0))) * mass B roots := by
        rw [← charge_step hp]
        grind only
      _ ≤ _ := endpoint

end UnitarySupport

namespace UnitarySupport

def W (t : Nat) : Rat := (t : Rat) / ((t : Rat)-4)

theorem ratio_mul (a b c d : Rat) : a/b * (c/d) = (a*c)/(b*d) := by
  simp only [Rat.div_def, Rat.inv_mul_rev]
  grind only

theorem W_ge_one {t : Nat} (ht : 5 ≤ t) : 1 ≤ W t := by
  have tc : (5 : Rat) ≤ (t : Rat) := Rat.natCast_le_natCast.mpr ht
  have h := cross_le (a := 1) (b := 1) (c := (t : Rat)) (d := (t : Rat)-4)
    (by decide) (by grind) (by grind)
  change 1 ≤ (t : Rat) / ((t : Rat)-4)
  rw [show (1 : Rat) / 1 = 1 by decide +kernel] at h
  exact h

theorem W_antitone {u v : Nat} (hu : 5 ≤ u) (huv : u ≤ v) : W v ≤ W u := by
  have uc : (5 : Rat) ≤ (u : Rat) := Rat.natCast_le_natCast.mpr hu
  have vc : (u : Rat) ≤ (v : Rat) := Rat.natCast_le_natCast.mpr huv
  apply cross_le <;> grind

theorem W_step {q : Nat} (hq : 5 ≤ q+1) : B q * W (2*(q+1)) ≤ W (q+1) := by
  have qc : (4 : Rat) ≤ (q : Rat) := Rat.natCast_le_natCast.mpr (show 4 ≤ q by omega)
  unfold W B
  simp only [Rat.natCast_mul, Rat.natCast_add, Rat.natCast_ofNat]
  rw [ratio_mul]
  apply cross_le
  · apply Rat.mul_pos <;> grind
  · grind
  · grind

theorem mass_perm {xs ys : List Nat} (f : Nat → Rat) (p : xs.Perm ys) :
    mass f xs = mass f ys := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [mass,ih]
  | swap => simp only [mass]; grind only
  | trans _ _ ih jh => exact ih.trans jh

theorem mass_subset (f : Nat → Rat) (xs ys : List Nat)
    (dist : xs.Nodup) (sub : ∀ p ∈ xs, p ∈ ys) (pos : ∀ p ∈ ys, 1 ≤ f p) :
    mass f xs ≤ mass f ys := by
  induction xs generalizing ys with
  | nil => exact mass_ge_one f ys pos
  | cons p ps ih =>
    have hy := sub p (by simp)
    have hp := pos p hy
    obtain ⟨unseen,tail⟩ := List.nodup_cons.mp dist
    have rest := ih (ys.erase p) tail (by
      intro x hx
      have ne : x ≠ p := by grind
      exact (List.mem_erase_of_ne ne).mpr (sub x (by simp [hx])))
      (fun x hx => pos x (List.mem_of_mem_erase hx))
    rw [mass_perm f (List.perm_cons_erase hy)]
    exact Rat.mul_le_mul_of_nonneg_left rest (by grind)

theorem mass_partition (f : Nat → Rat) (pred : Nat → Bool) (xs : List Nat) :
    mass f xs = mass f (xs.filter pred) * mass f (xs.filter (fun x => !(pred x))) := by
  induction xs with
  | nil => simp [mass]
  | cons x xs ih =>
    cases e : pred x <;> simp only [List.filter_cons,e,Bool.not_true,Bool.not_false,
      if_true,Bool.false_eq_true,if_false,mass]
    all_goals rw [ih]; grind only

theorem separated_roots {p q : Nat} (hlt : p < q) (hp : MersennePrime p)
    (hq : MersennePrime q) : 2*(p+1) ≤ q+1 := by
  obtain ⟨_,i,hi⟩ := hp
  obtain ⟨_,j,hj⟩ := hq
  have hpow : 2^i < 2^j := by omega
  have hij := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hpow
  have h := Nat.pow_le_pow_right (by decide : 0 < 2) (show i+1 ≤ j by omega)
  rw [Nat.pow_succ, Nat.mul_comm] at h
  simpa only [hi,hj] using h

theorem tail_roots (xs : List Nat) (t : Nat) (ht : 5 ≤ t)
    (big : ∀ p ∈ xs, t ≤ p+1) (sorted : xs.Pairwise (· < ·))
    (shape : ∀ p ∈ xs, MersennePrime p) : mass B xs ≤ W t := by
  induction xs generalizing t with
  | nil => exact W_ge_one ht
  | cons p ps ih =>
    obtain ⟨order,tail⟩ := List.pairwise_cons.mp sorted
    have bp := big p (by simp)
    have sp := shape p (by simp)
    have rest := ih (2*(p+1)) (by omega) (fun q hq =>
      separated_roots (order q hq) sp (shape q (by simp [hq])))
      tail (fun q hq => shape q (by simp [hq]))
    have pos := one_le_B (p := p) (by omega)
    have m := Rat.mul_le_mul_of_nonneg_left rest (show 0 ≤ B p by grind)
    exact Rat.le_trans m (Rat.le_trans (W_step (by omega)) (W_antitone ht bp))

theorem roots_bound (xs : List Nat) (k : Nat) (hk : 2 ≤ k)
    (lower : ∀ p ∈ xs, k ≤ p) (sorted : xs.Pairwise (· < ·))
    (shape : ∀ p ∈ xs, MersennePrime p) :
    mass B xs ≤ mass B (mersenneBelow61.filter (fun q => k ≤ q)) *
      (((2:Rat)^61-2)/((2:Rat)^61-6)) := by
  let below (p : Nat) := decide (p+1 < 2^61)
  let small := xs.filter below
  let large := xs.filter (fun x => !(below x))
  have tablesmall (q) (h : q ∈ small) : q ∈ mersenneBelow61.filter (fun p => k ≤ p) := by
    obtain ⟨hq,test⟩ := List.mem_filter.mp h
    obtain ⟨prime,j,pow⟩ := shape q hq
    have hh : q+1 < 2^61 := of_decide_eq_true test
    rw [pow] at hh
    have exp := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hh
    exact List.mem_filter.mpr ⟨mersenne_membership (Nat.le_trans hk (lower q hq)) exp prime pow,
      decide_eq_true (lower q hq)⟩
  have tabpos (q) (h : q ∈ mersenneBelow61.filter (fun p => k ≤ p)) : 1 ≤ B q :=
    one_le_B (Nat.le_trans hk (of_decide_eq_true (List.mem_filter.mp h).2))
  have orderSmall : small.Pairwise (· < ·) := sorted.filter below
  have smallBound := mass_subset B small _ (orderSmall.imp (fun h => Nat.ne_of_lt h)) tablesmall tabpos
  have bigBound := tail_roots large (2^61) (by decide) (by
    intro q hq
    have v := (List.mem_filter.mp hq).2
    simp only [below,Bool.not_eq_true',decide_eq_false_iff_not,Nat.not_lt] at v
    exact v) (sorted.filter _) (fun q hq => shape q (List.mem_filter.mp hq).1)
  have w : W (2^61) ≤ (((2:Rat)^61-2)/((2:Rat)^61-6)) := by decide +kernel
  have largepos := mass_ge_one B large (fun q hq =>
    one_le_B (Nat.le_trans hk (lower q (List.mem_filter.mp hq).1)))
  have a := Rat.mul_le_mul_of_nonneg_right smallBound (show 0 ≤ mass B large by grind)
  have b := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans bigBound w)
    (show 0 ≤ mass B (mersenneBelow61.filter (fun p => k ≤ p)) by
      have := mass_ge_one B _ tabpos
      grind)
  rw [mass_partition B below xs]
  exact Rat.le_trans a b

end UnitarySupport

namespace UnitarySupport

def Ratio.val (v : Ratio) : Rat := (v.num : Rat) / (v.den : Rat)

theorem val_times (a b : Ratio) : (a.times b).val = a.val*b.val := by
  simp only [Ratio.val, Ratio.times, Rat.natCast_mul, ratio_mul]

theorem val_one : one.val = 1 := by decide +kernel

theorem val_unit (q : Nat) : (unitRatio q).val = A q := by
  simp only [Ratio.val, unitRatio, A, Rat.natCast_add, Rat.natCast_ofNat]

theorem val_path (q : Nat) (hq : 1 ≤ q) : (pathRatio q).val = B q := by
  cases q with
  | zero => omega
  | succ p =>
    simp only [Ratio.val, pathRatio, B, Nat.add_sub_cancel, Rat.natCast_add, Rat.natCast_ofNat]
    grind only

theorem below_val {v : Ratio} (h : belowTwo v = true) : v.val < 2 := by
  have hn : v.num < 2*v.den := of_decide_eq_true h
  have hd : 0 < (v.den : Rat) := Rat.natCast_pos.mpr (by omega)
  apply (Rat.div_lt_iff hd).mpr
  have hc := Rat.natCast_lt_natCast.mpr hn
  simpa only [Rat.natCast_mul,Rat.natCast_ofNat] using hc

theorem val_below {v : Ratio} (hd : 0 < v.den) (h : v.val < 2) : v.num < 2*v.den := by
  have x := (Rat.div_lt_iff (Rat.natCast_pos.mpr hd)).mp h
  apply Rat.natCast_lt_natCast.mp
  simpa only [Rat.natCast_mul,Rat.natCast_ofNat] using x

theorem val_nonneg (v : Ratio) : 0 ≤ v.val := by
  unfold Ratio.val
  rw [Rat.div_def]
  apply Rat.mul_nonneg Rat.natCast_nonneg
  by_cases e : v.den = 0
  · simp [e,Rat.inv_zero]
  · exact Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr (by omega)))

def allowance : Rat := 40000000001/40000000000
def rootTail : Rat := ((2:Rat)^61-2)/((2:Rat)^61-6)

theorem upper_val (v : Ratio) (free : List Nat) (k : Nat) (hk : 2 ≤ k) :
    (upper v free k).val = v.val * allowance *
      (mass B (mersenneBelow61.filter (fun q => k ≤ q)) * rootTail) * mass (slot k) free := by
  have freeFold (xs : List Nat) (z : Ratio) :
      (xs.foldl (fun a r => a.times (pathRatio (max k (2*r-1)))) z).val =
        z.val * mass (slot k) xs := by
    induction xs generalizing z with
    | nil => simp [mass]
    | cons p ps ih =>
      simp only [List.foldl_cons,ih,val_times,mass]
      rw [val_path _ (Nat.le_trans (by omega : 1 ≤ k) (Nat.le_max_left ..))]
      unfold slot
      grind only
  have rootFold (xs : List Nat) (z : Ratio) :
      (xs.foldl (fun a r => if k ≤ r then a.times (pathRatio r) else a) z).val =
        z.val * mass B (xs.filter (fun r => k ≤ r)) := by
    induction xs generalizing z with
    | nil => simp [mass]
    | cons p ps ih =>
      by_cases h : k ≤ p
      · simp only [List.foldl_cons,h,if_true,ih,val_times,List.filter_cons,decide_true,mass]
        rw [val_path p (by omega)]
        grind only
      · simp [List.foldl_cons,h,ih]
  have tail : (Ratio.mk (2^61-2) (2^61-6)).val = rootTail := by decide +kernel
  have factor : (Ratio.mk 40000000001 40000000000).val = allowance := by decide +kernel
  simp only [upper,val_times,freeFold,rootFold,tail,factor,val_one,Rat.one_mul]
  grind only

theorem SelectProduct.base_dvd {w rs u} (h : SelectProduct w rs u) : w ∣ u := by
  induction h with
  | done => exact Nat.dvd_refl _
  | skip _ ih => exact ih
  | take _ ih => exact Nat.dvd_trans (Nat.dvd_mul_right ..) ih

theorem SelectProduct.selected {w rs u} (h : SelectProduct w rs u) (added : w ≠ u) :
    ∃ r ∈ rs, r ∣ u := by
  induction h with
  | done => exact False.elim (added rfl)
  | skip h ih =>
    obtain ⟨t,ht,d⟩ := ih added
    exact ⟨t,by simp [ht],d⟩
  | @take w r rs u h ih =>
    exact ⟨r,by simp,Nat.dvd_trans (Nat.dvd_mul_left ..) h.base_dvd⟩

-- A step must factor the odd part of its successor using available primes.
inductive Generated : List Nat → List Nat → Prop where
  | nil (free) : Generated free []
  | cons {free p ps i u} (prime : noProperDivisor p) (hu : 1 ≤ u)
      (parts : SelectProduct 1 free u) (shape : p+1 = 2^(i+1)*u)
      (rest : Generated (nextFree free p) ps) : Generated free (p::ps)

theorem Generated.forest {free xs} (gen : Generated free xs) :
    ∃ roots, Forest free xs roots := by
  induction gen with
  | nil => exact ⟨[],.nil _⟩
  | @cons free p ps i u prime hu parts shape rest ih =>
    obtain ⟨roots,hf⟩ := ih
    by_cases h : 1 = u
    · subst u
      exact ⟨p::roots,.root ⟨prime,_,by simpa using shape⟩ hf⟩
    · obtain ⟨r,hr,div⟩ := parts.selected h
      have allDvd : r ∣ p+1 := by
        rw [shape]
        exact Nat.dvd_trans div (Nat.dvd_mul_left ..)
      have rr := Nat.le_of_dvd hu div
      have pp : 2 ≤ 2^(i+1) := Nat.le_trans (by decide : 2 ≤ 2^1) (Nat.pow_le_pow_right (by decide) (by omega))
      have a := Nat.mul_le_mul_left 2 rr
      have b := Nat.mul_le_mul_right u pp
      exact ⟨roots,.edge hr (Nat.mod_eq_zero_of_dvd allDvd) (by omega) hf⟩

theorem ForestWith.roots_sublist {ok f xs rs} (h : ForestWith ok f xs rs) : rs.Sublist xs := by
  induction h with
  | nil => exact .slnil
  | root _ _ ih => exact .cons_cons _ ih
  | edge _ _ _ _ ih => exact .cons _ ih

theorem ForestWith.root_shape {ok f xs rs} (h : ForestWith ok f xs rs) : ∀ q ∈ rs, ok q := by
  induction h with
  | nil => simp
  | root shape _ ih =>
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact shape
    · exact ih q hq
  | edge _ _ _ _ ih => exact ih

theorem generated_upper {free xs} (gen : Generated free xs) (v : Ratio)
    (k : Nat) (hk : 2 ≤ k) (lower : ∀ p ∈ xs, k ≤ p) (order : xs.Pairwise (· < ·)) :
    v.val * mass A xs * allowance ≤ (upper v free k).val := by
  obtain ⟨roots,forest⟩ := gen.forest
  have f := forest_bound forest k hk lower
  have g := roots_bound roots k hk (fun p hp => lower p (forest.mem_of_root p hp))
    (order.sublist forest.roots_sublist) forest.root_shape
  have slots := mass_ge_one (slot k) free (fun r _ => slot_ge_one hk r)
  have m := Rat.mul_le_mul_of_nonneg_left g (show 0 ≤ mass (slot k) free by grind)
  have a := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans f m) (val_nonneg v)
  have res := Rat.mul_le_mul_of_nonneg_right a (show 0 ≤ allowance by decide +kernel)
  rw [upper_val v free k hk]
  apply Rat.le_trans res
  unfold rootTail
  grind only

theorem generated_fits {free xs} (gen : Generated free xs) (v : Ratio) (lo : Nat)
    (hl : 2 ≤ lo) (hd : 0 < v.den) (loFree : ∀ p ∈ free, 1 ≤ p)
    (lower : ∀ p ∈ xs, lo ≤ p) (order : xs.Pairwise (· < ·))
    (small : v.val * mass A xs < 2) (large : 2 ≤ v.val * mass A xs * allowance) :
    Fits lo v free xs := by
  induction gen generalizing v lo with
  | nil free =>
    rw [Fits.eq_def]
    refine ⟨val_below hd (by simpa [mass] using small), ?_, trivial⟩
    intro k hk empty
    have h := generated_upper (Generated.nil free) v k (by omega) empty order
    cases e : belowTwo (upper v free k) with
    | false => rfl
    | true =>
      have a := below_val e
      have b := Rat.le_trans large h
      grind
  | @cons free p ps i u prime hu parts shape rest ih =>
    let gen := Generated.cons prime hu parts shape rest
    have pl := lower p (by simp)
    have po : 2 ≤ p := by omega
    obtain ⟨after,sortTail⟩ := List.pairwise_cons.mp order
    have tailLower : ∀ q ∈ ps, p+1 ≤ q := by
      intro q hq
      exact after q hq
    have allpos := mass_ge_one A (p::ps) (fun r hr => one_le_A (Nat.le_trans hl (lower r hr)))
    have prefixBound := Rat.mul_le_mul_of_nonneg_left allpos (val_nonneg v)
    rw [Fits.eq_def]
    refine ⟨val_below hd (by grind), ?_, pl, after, prime, ?_, ?_⟩
    · intro k hk lowerK
      have h := generated_upper gen v k (by omega) lowerK order
      cases e : belowTwo (upper v free k) with
      | false => rfl
      | true =>
        have a := below_val e
        have b := Rat.le_trans large h
        grind
    · intro hi hhi cap
      exact covers_next pl hhi cap loFree hu parts shape
    · have eq : (v.times (unitRatio p)).val * mass A ps = v.val * mass A (p::ps) := by
        rw [val_times,val_unit,mass,Rat.mul_assoc]
      refine ih _ _ (by omega) (Nat.mul_pos hd (by exact Nat.lt_of_lt_of_le (by decide) po)) ?_ tailLower sortTail ?_ ?_
      · intro r hr
        rcases List.mem_append.mp hr with a | b
        · exact loFree r (List.mem_filter.mp a).1
        · have e : r = p := by simpa using b
          omega
      · simpa only [eq] using small
      · simpa only [eq] using large

theorem pure_support_gap {xs : List Nat} (gen : Generated [] xs)
    (lower : ∀ p ∈ xs, 3 ≤ p) (order : xs.Pairwise (· < ·)) (small : mass A xs < 2) :
    mass A xs * allowance < 2 := by
  apply Classical.byContradiction
  intro neg
  have large : 2 ≤ mass A xs * allowance := by grind
  exact no_fitting_support xs (generated_fits gen one 3 (by decide) (by decide)
    (by simp) lower order (by simpa only [val_one,Rat.one_mul] using small)
    (by simpa only [val_one,Rat.one_mul] using large))

end UnitarySupport

namespace UnitarySupport

theorem perm_nat_prod {xs ys : List Nat} (p : xs.Perm ys) : xs.prod = ys.prod := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp only [List.prod_cons]; ac_rfl
  | trans _ _ ih jh => exact ih.trans jh

theorem subset_select (xs free : List Nat) (distinct : xs.Nodup)
    (subset : ∀ r ∈ xs, r ∈ free) (w : Nat) : SelectProduct w free (w*xs.prod) := by
  induction free generalizing xs w with
  | nil =>
    cases xs with
    | nil => simpa using SelectProduct.done w
    | cons x tail => exact False.elim (by have h := subset x (by simp); simp at h)
  | cons r free ih =>
    by_cases chosen : r ∈ xs
    · have shorter := ih (xs.erase r) (distinct.erase r) (by
        intro y hy
        obtain ⟨ne,mem⟩ := distinct.mem_erase_iff.mp hy
        exact (List.mem_cons.mp (subset y mem)).resolve_left ne) (w*r)
      have eq := perm_nat_prod (List.perm_cons_erase chosen)
      rw [eq,List.prod_cons,← Nat.mul_assoc]
      exact .take shorter
    · apply SelectProduct.skip
      apply ih xs distinct
      intro y hy
      rcases List.mem_cons.mp (subset y hy) with eq | mem
      · subst y
        contradiction
      · exact mem

-- The odd factors in one successor are distinct, available smaller primes.
-- Across two different successors no such factor may be reused.
structure ClosedFactors (xs : List Nat) (children : Nat → List Nat) : Prop where
  primes : ∀ p ∈ xs, noProperDivisor p
  factorization : ∀ p ∈ xs, ∃ i, p+1 = 2^(i+1)*(children p).prod
  squarefree : ∀ p ∈ xs, (children p).Nodup
  closed : ∀ p ∈ xs, ∀ r ∈ children p, r ∈ xs ∧ r < p
  unique : ∀ p ∈ xs, ∀ q ∈ xs, p ≠ q → ∀ r ∈ children q, (p+1)%r ≠ 0

private theorem generate_suffix {vertices : List Nat} {children : Nat → List Nat}
    (data : ClosedFactors vertices children) (allpos : ∀ q ∈ vertices, 3 ≤ q)
    (todo free : List Nat) (within : ∀ p ∈ todo, p ∈ vertices)
    (order : todo.Pairwise (· < ·))
    (ready : ∀ p ∈ todo, ∀ r ∈ children p, r ∈ free ∨ r ∈ todo) :
    Generated free todo := by
  induction todo generalizing free with
  | nil => exact .nil _
  | cons p ps ih =>
    have hp := within p (by simp)
    obtain ⟨after,ordered⟩ := List.pairwise_cons.mp order
    obtain ⟨i,eq⟩ := data.factorization p hp
    have available : ∀ r ∈ children p, r ∈ free := by
      intro r hr
      rcases ready p (by simp) r hr with mem | inside
      · exact mem
      · have smaller := (data.closed p hp r hr).2
        rcases List.mem_cons.mp inside with eqr | later
        · omega
        · have later' := after r later
          omega
    have nonzero : 1 ≤ (children p).prod := by
      apply Nat.pos_of_ne_zero
      intro e
      obtain ⟨y,hy,zero⟩ := List.prod_eq_zero_iff_exists_zero_nat.mp e
      have h := allpos y (data.closed p hp y hy).1
      omega
    refine .cons (data.primes p hp) nonzero
      (by simpa using subset_select (children p) free (data.squarefree p hp) available 1) eq ?_
    apply ih (nextFree free p) (fun q h => within q (by simp [h])) ordered
    intro q hq r hr
    have hqu := within q (by simp [hq])
    have left : p ≠ q := Nat.ne_of_lt (after q hq)
    have safe := data.unique p hp q hqu left r hr
    rcases ready q (by simp [hq]) r hr with old | remaining
    · left
      exact List.mem_append_left _ (List.mem_filter.mpr ⟨old,by simpa using safe⟩)
    · rcases List.mem_cons.mp remaining with h | h
      · subst r
        exact Or.inl (List.mem_append_right _ (by simp))
      · exact Or.inr h

theorem closed_support_gap {xs : List Nat} {children : Nat → List Nat}
    (data : ClosedFactors xs children) (odd : ∀ p ∈ xs, 3 ≤ p)
    (order : xs.Pairwise (· < ·)) (deficient : mass A xs < 2) :
    mass A xs * (40000000001/40000000000 : Rat) < 2 := by
  have gen := generate_suffix data odd xs [] (fun _ h => h) order
    (fun p hp r hr => Or.inr (data.closed p hp r hr).1)
  exact pure_support_gap gen odd order deficient

end UnitarySupport

namespace UnitarySupport

structure SimpleFactors (simple : List Nat) (repeated : Nat → Prop) (children : Nat → List Nat) : Prop where
  primes : ∀ p ∈ simple, noProperDivisor p
  factorization : ∀ p ∈ simple, ∃ i, p+1 = 2^(i+1)*(children p).prod
  factors : ∀ p ∈ simple, ∀ r ∈ children p, 2 ≤ r ∧ r < p ∧ (r ∈ simple ∨ repeated r)
  simple_once : ∀ p ∈ simple, ((children p).filter (fun r => simple.contains r)).Nodup
  unique : ∀ p ∈ simple, ∀ q ∈ simple, p ≠ q → ∀ r ∈ children q, r ∈ simple → (p+1)%r ≠ 0

inductive Pure (simple : List Nat) (children : Nat → List Nat) : Nat → Prop where
  | intro {p} (mem : p ∈ simple) (deps : ∀ r ∈ children p, Pure simple children r) : Pure simple children p

theorem Pure.mem {s c p} (h : Pure s c p) : p ∈ s := by cases h; assumption
theorem Pure.child {s c p} (h : Pure s c p) : ∀ r ∈ c p, Pure s c r := by cases h; assumption

noncomputable def pureFlag (s : List Nat) (c : Nat → List Nat) (p : Nat) : Bool := by
  classical
  exact decide (Pure s c p)

theorem flag_iff {s c p} : pureFlag s c p = true ↔ Pure s c p := by
  classical
  simp [pureFlag]

theorem pure_factors {s rep c} (data : SimpleFactors s rep c) :
    ClosedFactors (s.filter (pureFlag s c)) c := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · exact fun p hp => data.primes p (List.mem_filter.mp hp).1
  · exact fun p hp => data.factorization p (List.mem_filter.mp hp).1
  · intro p hp
    obtain ⟨hs,test⟩ := List.mem_filter.mp hp
    have pure := flag_iff.mp test
    have once := data.simple_once p hs
    have keep : (c p).filter (fun r => s.contains r) = c p := by
      exact List.filter_eq_self.mpr (fun r hr => List.contains_iff_mem.mpr (pure.child r hr).mem)
    rwa [keep] at once
  · intro p hp r hr
    obtain ⟨hs,test⟩ := List.mem_filter.mp hp
    have child := (flag_iff.mp test).child r hr
    exact ⟨List.mem_filter.mpr ⟨child.mem,flag_iff.mpr child⟩,(data.factors p hs r hr).2.1⟩
  · intro p hp q hq ne r hr
    obtain ⟨hs,test⟩ := List.mem_filter.mp hq
    exact data.unique p (List.mem_filter.mp hp).1 q hs ne r hr ((flag_iff.mp test).child r hr).mem

private theorem mem_prod_dvd {r : Nat} (xs : List Nat) (mem : r ∈ xs) : r ∣ xs.prod := by
  rw [perm_nat_prod (List.perm_cons_erase mem),List.prod_cons]
  exact Nat.dvd_mul_right ..

theorem child_edge {s rep c} (data : SimpleFactors s rep c) {p r : Nat}
    (hp : p ∈ s) (hr : r ∈ c p) : (p+1)%r = 0 ∧ 2*r ≤ p+1 := by
  obtain ⟨i,eq⟩ := data.factorization p hp
  have d := mem_prod_dvd _ hr
  have dn : r ∣ p+1 := eq ▸ Nat.dvd_trans d (Nat.dvd_mul_left ..)
  have pos : 0 < (c p).prod := by
    apply Nat.pos_of_ne_zero
    intro e
    obtain ⟨t,ht,zero⟩ := List.prod_eq_zero_iff_exists_zero_nat.mp e
    have h := (data.factors p hp t ht).1
    omega
  have le := Nat.le_of_dvd pos d
  have pp : 2 ≤ 2^(i+1) := Nat.le_trans (by decide : 2 ≤ 2^1)
    (Nat.pow_le_pow_right (by decide) (by omega))
  have small := Nat.mul_le_mul_left 2 le
  have large := Nat.mul_le_mul_right (c p).prod pp
  exact ⟨Nat.mod_eq_zero_of_dvd dn,by omega⟩

def RepeatedRoot (rep : Nat → Prop) (c : Nat → List Nat) (p : Nat) : Prop :=
  ∃ z ∈ c p, rep z

private theorem impure_forest {s rep c} (data : SimpleFactors s rep c)
    (todo free : List Nat) (within : ∀ p ∈ todo, p ∈ s ∧ ¬ Pure s c p)
    (order : todo.Pairwise (· < ·))
    (ready : ∀ p ∈ todo, ∀ r ∈ c p, r ∈ s → ¬ Pure s c r → r ∈ free ∨ r ∈ todo) :
    ∃ roots, ForestWith (RepeatedRoot rep c) free todo roots := by
  classical
  induction todo generalizing free with
  | nil => exact ⟨[],.nil _⟩
  | cons p ps ih =>
    obtain ⟨hp,imp⟩ := within p (by simp)
    obtain ⟨after,ordered⟩ := List.pairwise_cons.mp order
    obtain ⟨roots,rest⟩ := ih (nextFree free p) (fun q h => within q (by simp [h])) ordered (by
      intro q hq r hr hs bad
      have hqs := (within q (by simp [hq])).1
      have safe := data.unique p hp q hqs (Nat.ne_of_lt (after q hq)) r hr hs
      rcases ready q (by simp [hq]) r hr hs bad with old | later
      · exact Or.inl (List.mem_append_left _ (List.mem_filter.mpr ⟨old,by simpa using safe⟩))
      · rcases List.mem_cons.mp later with eq | tail
        · subst r
          exact Or.inl (List.mem_append_right _ (by simp))
        · exact Or.inr tail)
    by_cases edge : ∃ r ∈ c p, r ∈ s ∧ ¬ Pure s c r
    · obtain ⟨r,hr,hs,bad⟩ := edge
      have avail : r ∈ free := by
        rcases ready p (by simp) r hr hs bad with old | later
        · exact old
        · have smaller := (data.factors p hp r hr).2.1
          rcases List.mem_cons.mp later with e | later
          · omega
          · have larger := after r later
            omega
      obtain ⟨d,dist⟩ := child_edge data hp hr
      exact ⟨roots,.edge avail d dist rest⟩
    · have hroot : RepeatedRoot rep c p := by
        apply Classical.byContradiction
        intro absent
        apply imp
        apply Pure.intro hp
        intro r hr
        rcases (data.factors p hp r hr).2.2 with simple | repeated
        · exact Classical.byContradiction (fun h => edge ⟨r,hr,simple,h⟩)
        · exact False.elim (absent ⟨r,hr,repeated⟩)
      exact ⟨p::roots,.root hroot rest⟩

theorem split_support {s rep c} (data : SimpleFactors s rep c)
    (odd : ∀ p ∈ s, 3 ≤ p) (order : s.Pairwise (· < ·)) :
    let pure := s.filter (pureFlag s c)
    let impure := s.filter (fun p => !(pureFlag s c p))
    ∃ roots, roots.Sublist impure ∧ (∀ r ∈ roots, RepeatedRoot rep c r) ∧
      mass A s = mass A pure * mass A impure ∧ mass A impure ≤ mass B roots ∧
      (mass A pure < 2 → mass A pure * allowance < 2) := by
  classical
  let bad (p : Nat) := !(pureFlag s c p)
  let impure := s.filter bad
  have iffBad (p : Nat) : p ∈ impure ↔ p ∈ s ∧ ¬ Pure s c p := by
    simp [impure,bad,List.mem_filter,← flag_iff]
  obtain ⟨roots,hf⟩ := impure_forest data impure [] (fun p hp => (iffBad p).mp hp)
    (order.filter _) (fun _ _ r _ hs h => Or.inr ((iffBad r).mpr ⟨hs,h⟩))
  refine ⟨roots,hf.roots_sublist,hf.root_shape,mass_partition A (pureFlag s c) s,?_,?_⟩
  · have h := forest_bound hf 3 (by decide) (fun p hp => odd p ((iffBad p).mp hp).1)
    simpa only [mass,Rat.one_mul] using h
  · exact closed_support_gap (pure_factors data) (fun p hp => odd p (List.mem_filter.mp hp).1)
      (order.filter _)

end UnitarySupport

namespace UnitarySupport

def recip (x : Nat) : Rat := (x : Rat)⁻¹

def total (f : Nat → Rat) : List Nat → Rat
  | [] => 0
  | x::xs => f x + total f xs

theorem recip_nonneg (x : Nat) : 0 ≤ recip x := by
  cases x with
  | zero => simp [recip,Rat.inv_zero]
  | succ n => exact Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr (by omega)))

theorem recip_mul (x y : Nat) : recip (x*y) = recip x * recip y := by
  simp only [recip,Rat.natCast_mul,Rat.inv_mul_rev,Rat.mul_comm]

theorem total_append (f : Nat → Rat) (xs ys : List Nat) :
    total f (xs++ys) = total f xs + total f ys := by
  induction xs with
  | nil => simp [total,Rat.zero_add]
  | cons x xs ih => simp [total,ih,Rat.add_assoc]

theorem total_nonneg (f : Nat → Rat) (xs : List Nat) (pos : ∀ p ∈ xs, 0 ≤ f p) :
    0 ≤ total f xs := by
  induction xs with
  | nil => simp [total]
  | cons p ps ih =>
    have a := pos p (by simp)
    have b := ih (fun q hq => pos q (by simp [hq]))
    simp only [total]
    grind

theorem total_perm {xs ys : List Nat} (f : Nat → Rat) (p : xs.Perm ys) :
    total f xs = total f ys := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [total,ih]
  | swap => simp only [total]; grind only
  | trans _ _ ih jh => exact ih.trans jh

theorem total_subset (f : Nat → Rat) (xs ys : List Nat) (dist : xs.Nodup)
    (sub : ∀ p ∈ xs, p ∈ ys) (pos : ∀ p, 0 ≤ f p) :
    total f xs ≤ total f ys := by
  induction xs generalizing ys with
  | nil => exact total_nonneg f ys (fun p _ => pos p)
  | cons p ps ih =>
    have iy := sub p (by simp)
    obtain ⟨notin,dist⟩ := List.nodup_cons.mp dist
    have b := ih (ys.erase p) dist (fun q hq =>
      (List.mem_erase_of_ne (show q ≠ p by grind)).mpr (sub q (by simp [hq])))
    rw [total_perm f (List.perm_cons_erase iy)]
    simp only [total]
    grind

theorem total_map_scale (xs : List Nat) (r : Nat) :
    total recip (xs.map (r*·)) = recip r * total recip xs := by
  induction xs with
  | nil => simp [total]
  | cons p ps ih => simp only [List.map_cons,total,recip_mul,ih]; grind only

def products (xs ys : List Nat) : List Nat := xs.flatMap (fun r => ys.map (r*·))

theorem mem_products {a b : Nat} {xs ys : List Nat} (ha : a ∈ xs) (hb : b ∈ ys) :
    a*b ∈ products xs ys :=
  List.mem_flatMap.mpr ⟨a,ha,List.mem_map.mpr ⟨b,hb,rfl⟩⟩

theorem total_products (xs ys : List Nat) :
    total recip (products xs ys) = total recip xs * total recip ys := by
  induction xs with
  | nil => simp [products,total]
  | cons p ps ih =>
    simp only [products,List.flatMap_cons,total_append,total_map_scale] at ih ⊢
    simp only [total,ih]
    grind only

def subsetProducts : List Nat → List Nat
  | [] => [1]
  | x::xs => subsetProducts xs ++ (subsetProducts xs).map (x*·)

theorem subsetProduct_mem {w xs u} (sel : SelectProduct w xs u) :
    ∃ a ∈ subsetProducts xs, u = w*a := by
  induction sel with
  | done w => exact ⟨1,by simp [subsetProducts],by simp⟩
  | @skip w r rs u _ ih =>
    obtain ⟨a,ha,h⟩ := ih
    exact ⟨a,List.mem_append_left _ ha,h⟩
  | @take w r rs u _ ih =>
    obtain ⟨a,ha,h⟩ := ih
    exact ⟨r*a,List.mem_append_right _ (List.mem_map.mpr ⟨a,ha,rfl⟩),by simpa [Nat.mul_assoc] using h⟩

theorem total_subsets (xs : List Nat) (positive : ∀ p ∈ xs, 0 < p) :
    total recip (subsetProducts xs) = mass A xs := by
  induction xs with
  | nil => change recip 1 + 0 = 1; decide +kernel
  | cons p ps ih =>
    have pn : (p : Rat) ≠ 0 := by simpa using (Nat.ne_of_gt (positive p (by simp)))
    have e : A p = 1 + recip p := by unfold A recip; grind
    simp only [subsetProducts,total_append,total_map_scale,ih (fun q hq => positive q (by simp [hq])),mass,e]
    grind only

def words (s : List Nat) : Nat → List Nat
  | 0 => []
  | k+1 => products s (1 :: words s k)

theorem word_mem {s : List Nat} (as : List Nat) (nonempty : as ≠ [])
    (chars : ∀ p ∈ as, p ∈ s) (b : Nat) (len : as.length ≤ b) : as.prod ∈ words s b := by
  induction b generalizing as with
  | zero => cases as <;> simp_all
  | succ k ih =>
    cases as with
    | nil => contradiction
    | cons r rs =>
      apply mem_products (chars r (by simp))
      cases rs with
      | nil => simp
      | cons q qs =>
        apply List.mem_cons_of_mem
        exact ih _ (by simp) (fun t ht => chars t (by simp [ht])) (by simpa using len)

theorem words_bound (s : List Nat) (k : Nat) (small : total recip s ≤ 1/2) :
    total recip (words s k) ≤ 2 * total recip s := by
  have h := total_nonneg recip s (fun p _ => recip_nonneg p)
  induction k with
  | zero => simp only [words,total]; grind
  | succ k ih =>
    simp only [words,total_products,total]
    have eq : recip 1 = 1 := by decide +kernel
    rw [eq]
    have half : (1/2 : Rat) + 1/2 = 1 := by decide +kernel
    have le : 1 + total recip (words s k) ≤ 2 := by grind
    have m := Rat.mul_le_mul_of_nonneg_left le h
    grind only

def binary : Nat → List Nat
  | 0 => []
  | k+1 => 2 :: (binary k).map (2*·)

theorem binary_mem {e k : Nat} (pos : 1 ≤ e) (cap : e ≤ k) : 2^e ∈ binary k := by
  induction k generalizing e with
  | zero => omega
  | succ k ih =>
    cases e with
    | zero => omega
    | succ e =>
      cases e with
      | zero => simp [binary]
      | succ e =>
        apply List.mem_cons_of_mem
        exact List.mem_map.mpr ⟨2^(e+1),ih (by omega) (by omega),by rw [Nat.pow_succ 2 (e+1),Nat.mul_comm]⟩

theorem binary_bound (k : Nat) : total recip (binary k) ≤ 1 := by
  induction k with
  | zero => change (0 : Rat) ≤ 1; decide
  | succ k ih =>
    simp only [binary,total,total_map_scale]
    have half : recip 2 + recip 2 = 1 := by decide +kernel
    have m := Rat.mul_le_mul_of_nonneg_left ih (recip_nonneg 2)
    grind only

end UnitarySupport

namespace UnitarySupport

theorem partition_prod (as : List Nat) (keep : Nat → Bool) :
    as.prod = (as.filter keep).prod*(as.filter (fun z => !(keep z))).prod := by
  induction as with
  | nil => simp
  | cons x xs ih =>
    cases k : keep x <;> simp only [List.filter_cons,k,Bool.not_true,Bool.not_false,
      if_true,Bool.false_eq_true,if_false,List.prod_cons]
    all_goals rw [ih]; ac_rfl

def shiftedCandidates (s z : List Nat) (b : Nat) :=
  products (binary b) (products (subsetProducts s) (words z b))

theorem shape_covered {s z : List Nat} {c : Nat → List Nat}
    (data : SimpleFactors s (· ∈ z) c) (separate : ∀ r ∈ z, r ∉ s)
    {p : Nat} (hp : p ∈ s) (root : RepeatedRoot (· ∈ z) c p) :
    ∃ b, ∀ t, b ≤ t → p+1 ∈ shiftedCandidates s z t := by
  obtain ⟨i,e⟩ := data.factorization p hp
  let simples := (c p).filter (fun r => s.contains r)
  let repeated := (c p).filter (fun r => !(s.contains r))
  have divprod := partition_prod (c p) (fun r => s.contains r)
  have ss := subset_select simples s (data.simple_once p hp)
    (fun r hr => List.contains_iff_mem.mp (List.mem_filter.mp hr).2) 1
  obtain ⟨u,uis,ue⟩ := subsetProduct_mem ss
  have ue' : simples.prod = u := by simpa using ue
  have ne : repeated ≠ [] := by
    obtain ⟨r,hr,hz⟩ := root
    have absent := separate r hz
    have inside : r ∈ repeated := List.mem_filter.mpr ⟨hr,by simpa using absent⟩
    intro empty
    simp [empty] at inside
  have chars (r) (hr : r ∈ repeated) : r ∈ z := by
    obtain ⟨mem,h⟩ := List.mem_filter.mp hr
    rcases (data.factors p hp r mem).2.2 with hs | hz
    · have absent : r ∉ s := by simpa using h
      exact False.elim (absent hs)
    · exact hz
  refine ⟨max (i+1) repeated.length, fun t ht => ?_⟩
  have cap1 := Nat.le_trans (Nat.le_max_left (i+1) repeated.length) ht
  have cap2 := Nat.le_trans (Nat.le_max_right (i+1) repeated.length) ht
  have full := mem_products (binary_mem (by omega : 1 ≤ i+1) cap1)
    (mem_products uis (word_mem repeated ne chars t cap2))
  change p+1 ∈ products (binary t) (products (subsetProducts s) (words z t))
  rw [e,divprod,show ((c p).filter (fun r => s.contains r)).prod = u from ue']
  exact full

theorem uniform_threshold {good : Nat → Nat → Prop} (xs : List Nat)
    (individual : ∀ x ∈ xs, ∃ b, ∀ t, b ≤ t → good x t) :
    ∃ b, ∀ t, b ≤ t → ∀ x ∈ xs, good x t := by
  induction xs with
  | nil => exact ⟨0,by simp⟩
  | cons x xs ih =>
    obtain ⟨f,hf⟩ := individual x (by simp)
    obtain ⟨g,hg⟩ := ih (fun q hq => individual q (by simp [hq]))
    refine ⟨max f g, fun t ht q hq => ?_⟩
    rcases List.mem_cons.mp hq with rfl | tail
    · exact hf t (Nat.le_trans (Nat.le_max_left ..) ht)
    · exact hg t (Nat.le_trans (Nat.le_max_right ..) ht) q tail

theorem root_recip_sum {s z roots : List Nat} {c : Nat → List Nat}
    (data : SimpleFactors s (· ∈ z) c) (sep : ∀ r ∈ z, r ∉ s)
    (mem : ∀ p ∈ roots, p ∈ s) (shape : ∀ p ∈ roots, RepeatedRoot (· ∈ z) c p)
    (order : roots.Pairwise (· < ·)) (pos : ∀ p ∈ s, 0 < p) (small : mass A s ≤ 2)
    (hz : total recip z ≤ 1/2) :
    total recip (roots.map (·+1)) ≤ 4 * total recip z := by
  obtain ⟨k,hk⟩ := uniform_threshold (good := fun p t => p+1 ∈ shiftedCandidates s z t)
    roots (fun p hp => shape_covered data sep (mem p hp) (shape p hp))
  have nd : (roots.map (·+1)).Nodup :=
    (order.map (·+1) (fun _ _ h => Nat.succ_lt_succ h)).imp (fun h => Nat.ne_of_lt h)
  have ub := total_subset recip (roots.map (·+1)) (shiftedCandidates s z k) nd (by
    intro w hw
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hw
    exact hk k (Nat.le_refl _) p hp) recip_nonneg
  simp only [shiftedCandidates,total_products,total_subsets _ pos] at ub
  have bin := binary_bound k
  have wr := words_bound z k hz
  have wordpos := total_nonneg recip (words z k) (fun p _ => recip_nonneg p)
  have sPos := mass_ge_one A s (fun p hp => by
    have pn : (p : Rat) ≠ 0 := by simpa using Nat.ne_of_gt (pos p hp)
    have e : A p = 1+recip p := by unfold A recip; grind
    have nn := recip_nonneg p
    grind)
  have a := Rat.mul_le_mul_of_nonneg_right bin (Rat.mul_nonneg (show 0 ≤ mass A s by grind) wordpos)
  have b := Rat.mul_le_mul_of_nonneg_right small wordpos
  have d := Rat.mul_le_mul_of_nonneg_left wr (by decide : (0:Rat) ≤ 2)
  grind only

def excess (q : Nat) : Rat := B q-1

theorem excess_bound {q : Nat} (hq : 3 ≤ q) : excess q ≤ 4*recip (q+1) := by
  have qc : (3:Rat) ≤ (q:Rat) := Rat.natCast_le_natCast.mpr hq
  have E : excess q = 2/((q:Rat)-1) := by unfold excess B; grind
  have h := cross_le (a:=2) (b:=(q:Rat)-1) (c:=4) (d:=(q:Rat)+1) (by grind) (by grind) (by grind)
  rw [E]
  simpa only [recip,Rat.natCast_add,Rat.natCast_ofNat,Rat.div_def] using h

theorem sum_root_excess (roots : List Nat) (odd : ∀ p ∈ roots, 3 ≤ p) :
    total excess roots ≤ 4*total recip (roots.map (·+1)) := by
  induction roots with
  | nil => simp [total]
  | cons p ps ih =>
    have a := excess_bound (odd p (by simp))
    have b := ih (fun q hq => odd q (by simp [hq]))
    simp only [total,List.map_cons]
    grind only

theorem product_control (f : Nat → Rat) (xs : List Nat) (pos : ∀ p ∈ xs, 0 ≤ f p) :
    (1-total f xs)*mass (fun q => 1+f q) xs ≤ 1 := by
  induction xs with
  | nil => change ((1-0)*1 : Rat) ≤ 1; decide +kernel
  | cons p ps ih =>
    have hp := pos p (by simp)
    have tail := ih (fun q hq => pos q (by simp [hq]))
    have hsum := total_nonneg f ps (fun q hq => pos q (by simp [hq]))
    have hmass := mass_ge_one (fun q => 1+f q) ps
      (fun q hq => by have := pos q (by simp [hq]); grind)
    have sq := Rat.mul_nonneg hp hp
    have cross := Rat.mul_nonneg hsum hp
    have le : (1-(f p+total f ps))*(1+f p) ≤ 1-total f ps := by grind only
    have cmp := Rat.mul_le_mul_of_nonneg_right le (show 0 ≤ mass (fun q => 1+f q) ps by grind)
    simp only [total,mass]
    grind only

theorem linear_product_bound (f : Nat → Rat) (xs : List Nat) (pos : ∀ p ∈ xs, 0 ≤ f p)
    (h : total f xs ≤ 1/2) : mass (fun q => 1+f q) xs ≤ 1+2*total f xs := by
  have c := product_control f xs pos
  have nn := total_nonneg f xs pos
  have eq : (1/2:Rat)+(1/2)=1 := by decide +kernel
  have le : 0 ≤ 1-2*total f xs := by grind
  have cross := Rat.mul_nonneg nn le
  apply Rat.le_of_mul_le_mul_left (c := 1-total f xs) _ (by grind)
  grind only

end UnitarySupport

namespace UnitarySupport

def budget : Rat := 1/4000000000000
def binaryCap : Rat := 1+1/2^48

theorem mass_congr {f g : Nat → Rat} (xs : List Nat) (h : ∀ p ∈ xs, f p = g p) :
    mass f xs = mass g xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [mass,h x (by simp),ih (fun p hp => h p (by simp [hp]))]

theorem mass_le {f g : Nat → Rat} (xs : List Nat) (pos : ∀ p ∈ xs, 1 ≤ f p)
    (dom : ∀ p ∈ xs, f p ≤ g p) : mass f xs ≤ mass g xs := by
  induction xs with
  | nil => exact Rat.le_refl
  | cons x xs ih =>
    have lo := pos x (by simp)
    have le := dom x (by simp)
    have tailPos := mass_ge_one f xs (fun t ht => pos t (by simp [ht]))
    have rem := ih (fun t ht => pos t (by simp [ht])) (fun t ht => dom t (by simp [ht]))
    have a := Rat.mul_le_mul_of_nonneg_right le (show 0 ≤ mass f xs by grind)
    have b := Rat.mul_le_mul_of_nonneg_left rem (show 0 ≤ g x by grind)
    exact Rat.le_trans a b

theorem A_eq_add_recip {q : Nat} (hq : 0 < q) : A q = 1+recip q := by
  have hn := (Rat.natCast_pos.mpr hq)
  unfold A recip
  grind

theorem root_product_bound {s z roots : List Nat} {c : Nat → List Nat}
    (data : SimpleFactors s (· ∈ z) c) (sep : ∀ r ∈ z, r ∉ s)
    (members : ∀ p ∈ roots, p ∈ s) (shape : ∀ p ∈ roots, RepeatedRoot (· ∈ z) c p)
    (order : roots.Pairwise (· < ·)) (odd : ∀ p ∈ s, 3 ≤ p) (small : mass A s ≤ 2)
    (hz : total recip z ≤ budget) :
    mass B roots ≤ 1+32*budget := by
  have low := (show budget ≤ (1/2 : Rat) by decide +kernel)
  have pos : ∀ p ∈ s, 0 < p := fun p hp => Nat.lt_of_lt_of_le (by decide) (odd p hp)
  have r := root_recip_sum data sep members shape order pos small (Rat.le_trans hz low)
  have pad := sum_root_excess roots (fun p hp => odd p (members p hp))
  have le : total excess roots ≤ 16*budget := by grind only
  have fixed : 16*budget ≤ 1/2 := by decide +kernel
  have b := linear_product_bound excess roots (fun p hp => by
    have o := one_le_B (p:=p) (by have := odd p (members p hp); omega)
    unfold excess
    grind) (Rat.le_trans le fixed)
  have eq := mass_congr (f:=B) (g:=fun p => 1+excess p) roots (fun p _ => by unfold excess; grind only)
  rw [eq]
  grind only

theorem excluded_balance {s z : List Nat} {c : Nat → List Nat}
    (data : SimpleFactors s (· ∈ z) c) (sep : ∀ r ∈ z, r ∉ s)
    (odd : ∀ p ∈ s, 3 ≤ p) (order : s.Pairwise (· < ·)) (small : mass A s < 2)
    (zpos : ∀ p ∈ z, 0 < p) (hz : total recip z ≤ budget)
    {binaryFactor repeatedFactor : Rat} (bc : binaryFactor ≤ binaryCap)
    (rp : 0 ≤ repeatedFactor) (rc : repeatedFactor ≤ mass A z)
    (balance : binaryFactor*repeatedFactor*mass A s = 2) : False := by
  let pure := s.filter (pureFlag s c)
  let impure := s.filter (fun p => !(pureFlag s c p))
  obtain ⟨roots,sub,shape,split,impureBound,gap⟩ := split_support data odd order
  have roots_to_s (p) (hp : p ∈ roots) : p ∈ s := (List.mem_filter.mp (sub.subset hp)).1
  have rootSort := (order.filter (fun p => !(pureFlag s c p))).sublist sub
  have impB := Rat.le_trans impureBound
    (root_product_bound data sep roots_to_s shape rootSort odd (Rat.le_of_lt small) hz)
  have zsum := linear_product_bound recip z (fun p _ => recip_nonneg p)
    (Rat.le_trans hz (by decide +kernel : budget ≤ 1/2))
  have eq := mass_congr z (fun p hp => A_eq_add_recip (zpos p hp))
  rw [← eq] at zsum
  have repB : repeatedFactor ≤ 1+2*budget := by grind only
  have posA (p) (hp : p ∈ s) : 1 ≤ A p := one_le_A (by have := odd p hp; omega)
  have impPos := mass_ge_one A impure (fun p hp => posA p (List.mem_filter.mp hp).1)
  have purePos := mass_ge_one A pure (fun p hp => posA p (List.mem_filter.mp hp).1)
  have pureSmall : mass A pure < 2 := by
    have b := Rat.mul_le_mul_of_nonneg_left impPos (show 0 ≤ mass A pure by grind)
    change mass A s = mass A pure * mass A impure at split
    grind only
  have g := gap pureSmall
  have pa := Rat.mul_le_mul_of_nonneg_right bc rp
  have pb := Rat.mul_le_mul_of_nonneg_left repB (by decide +kernel : 0 ≤ binaryCap)
  have ab := Rat.le_trans pa pb
  have cc : 0 ≤ binaryCap*(1+2*budget) := by decide +kernel
  have st := Rat.mul_le_mul_of_nonneg_right ab (show 0 ≤ mass A impure by grind)
  have en := Rat.mul_le_mul_of_nonneg_left impB cc
  have exactNum : binaryCap*(1+2*budget)*(1+32*budget) ≤ allowance := by decide +kernel
  have all := Rat.le_trans st (Rat.le_trans en exactNum)
  have final := Rat.mul_le_mul_of_nonneg_left all (show 0 ≤ mass A pure by grind)
  change mass A s = mass A pure * mass A impure at split
  change mass A pure * allowance < 2 at g
  rw [split] at balance
  grind only

def admFactor (count z : Nat) : Rat := ((z : Rat)+1)/((z : Rat)-2-(count : Rat))

theorem product_dom_sum (f : Nat → Rat) (xs : List Nat) (c : Rat) (hc : 0 ≤ c)
    (dom : ∀ z ∈ xs, 1+c*recip z ≤ f z) :
    1+c*total recip xs ≤ mass f xs := by
  induction xs with
  | nil => simp [total,mass,Rat.add_zero]
  | cons r rs ih =>
    have h := dom r (by simp)
    have posR := recip_nonneg r
    have hTail := total_nonneg recip rs (fun p _ => recip_nonneg p)
    have hI := ih (fun q hq => dom q (by simp [hq]))
    have cx := Rat.mul_nonneg hc posR
    have cy := Rat.mul_nonneg hc hTail
    have cxy := Rat.mul_nonneg cx cy
    have a := Rat.mul_le_mul_of_nonneg_right h (show 0 ≤ 1+c*total recip rs by grind)
    have b := Rat.mul_le_mul_of_nonneg_left hI (show 0 ≤ f r by grind)
    simp only [total,mass]
    grind only

theorem admissible_budget (z : List Nat) (rank : 10000000000 ≤ z.length)
    (large : ∀ r ∈ z, z.length+3 ≤ r) (adm : mass (admFactor z.length) z ≤ 2101/2097) :
    total recip z ≤ budget := by
  have len : (10000000000:Rat) ≤ (z.length:Rat) := Rat.natCast_le_natCast.mpr rank
  have dom (r) (hr : r ∈ z) : 1+10000000000*recip r ≤ admFactor z.length r := by
    have le := Rat.natCast_le_natCast.mpr (large r hr)
    simp only [Rat.natCast_add,Rat.natCast_ofNat] at le
    have rp : 0 < (r:Rat) := by grind
    have de : 0 < (r:Rat)-2-(z.length:Rat) := by grind
    have inv := Rat.inv_pos.mpr rp
    have cx := Rat.mul_nonneg (Rat.le_of_lt inv) (show 0 ≤ 2+(z.length:Rat) by grind)
    have cancel := Rat.inv_mul_cancel (r:Rat) (show (r:Rat) ≠ 0 by grind)
    apply Rat.le_of_mul_le_mul_right (c:=(r:Rat)-2-(z.length:Rat)) _ de
    simp only [admFactor,Rat.div_mul_cancel (Rat.ne_of_gt de),recip]
    grind only
  have pos : (0:Rat) ≤ 10000000000 := by decide
  have lower := product_dom_sum _ z _ pos dom
  have bound := Rat.le_trans lower adm
  have eq : (2101/2097:Rat) < 1+10000000000*budget := by decide +kernel
  grind only

end UnitarySupport

namespace UnitarySupport

def oddChildren (p : Nat) := (p+1).primeFactorsList.filter (· != 2)

theorem powers_two_prod (xs : List Nat) :
    xs.prod = 2^(xs.count 2)*(xs.filter (· != 2)).prod := by
  induction xs with
  | nil => simp
  | cons r rs ih =>
    by_cases h : r = 2
    · subst r
      simp only [List.prod_cons,List.count_cons_self,List.filter_cons]
      rw [ih,Nat.pow_succ]
      ac_rfl
    · have e : (r == 2) = false := by simpa using h
      have f : (2 == r) = false := by simpa using Ne.symm h
      simp [h,ih,Nat.mul_left_comm]

theorem next_decomposition {p : Nat} (prime : p.Prime) (odd : p ≠ 2) :
    ∃ i, p+1 = 2^(i+1)*(oddChildren p).prod := by
  have hp : 2 ∣ p+1 := by
    obtain ⟨k,hk⟩ := prime.odd_of_ne_two odd
    exact ⟨k+1,by omega⟩
  have mem := (Nat.mem_primeFactorsList_iff_dvd (Nat.succ_ne_zero p) Nat.prime_two).mpr hp
  have nz : 0 < (p+1).primeFactorsList.count 2 := List.count_pos_iff.mpr mem
  refine ⟨(p+1).primeFactorsList.count 2 - 1,?_⟩
  have e : (p+1).primeFactorsList.count 2 - 1 + 1 = (p+1).primeFactorsList.count 2 := by omega
  unfold oddChildren
  rw [e, ← powers_two_prod, Nat.prod_primeFactorsList (Nat.succ_ne_zero p)]

theorem odd_child_facts {p r : Nat} (hp : p.Prime) (h2 : p ≠ 2) (mem : r ∈ oddChildren p) :
    r.Prime ∧ r ≠ 2 ∧ r ∣ p+1 ∧ r < p := by
  obtain ⟨hr,neq⟩ := List.mem_filter.mp mem
  have prime := Nat.prime_of_mem_primeFactorsList hr
  have d := Nat.dvd_of_mem_primeFactorsList hr
  have ne : r ≠ 2 := by simpa using neq
  have rd := List.dvd_prod mem
  obtain ⟨i,eq⟩ := next_decomposition hp h2
  have pos : 0 < (oddChildren p).prod := by
    by_contra! h
    simp [Nat.eq_zero_of_le_zero h] at eq
  have le := Nat.le_of_dvd pos rd
  have two : 2 ≤ 2^(i+1) := Nat.le_trans (by decide : 2 ≤ 2^1)
    (Nat.pow_le_pow_right (by decide) (by omega))
  have a := Nat.mul_le_mul_left 2 le
  have b := Nat.mul_le_mul_right (oddChildren p).prod two
  have rr := prime.two_le
  exact ⟨prime,ne,d,by omega⟩

theorem nodup_filter_no_square (s xs : List Nat) (sq : ∀ r ∈ s, ¬ r*r ∣ xs.prod) :
    (xs.filter (fun r => s.contains r)).Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have tail := ih (fun r hr d => sq r hr (Nat.dvd_trans d (Nat.dvd_mul_left ..)))
    by_cases h : x ∈ s
    · have test := List.contains_iff_mem.mpr h
      simp only [List.filter_cons,test,if_true,List.nodup_cons]
      refine ⟨?_,tail⟩
      intro twice
      have d := List.dvd_prod (List.mem_filter.mp twice).1
      exact sq x h (Nat.mul_dvd_mul_left x d)
    · have test : s.contains x = false := by simpa using h
      simp only [List.filter_cons,test,Bool.false_eq_true,if_false]
      exact tail

theorem simple_of_divisor_facts {s : List Nat} {rep : Nat → Prop}
    (primes : ∀ p ∈ s, p.Prime ∧ p ≠ 2)
    (closed : ∀ p ∈ s, ∀ r, r.Prime → r ≠ 2 → r ∣ p+1 → r ∈ s ∨ rep r)
    (once : ∀ p ∈ s, ∀ r ∈ s, ¬ r*r ∣ p+1)
    (unique : ∀ p ∈ s, ∀ q ∈ s, ∀ r ∈ s, r ∣ p+1 → r ∣ q+1 → p = q) :
    SimpleFactors s rep oddChildren := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro p hp d one lt zero
    have dv := Nat.dvd_of_mod_eq_zero zero
    have e := ((Nat.dvd_prime (primes p hp).1).mp dv)
    omega
  · exact fun p hp => next_decomposition (primes p hp).1 (primes p hp).2
  · intro p hp r hr
    obtain ⟨rp,ne,d,lt⟩ := odd_child_facts (primes p hp).1 (primes p hp).2 hr
    exact ⟨rp.two_le,lt,closed p hp r rp ne d⟩
  · intro p hp
    apply nodup_filter_no_square
    intro r hr dr
    obtain ⟨i,eq⟩ := next_decomposition (primes p hp).1 (primes p hp).2
    apply once p hp r hr
    rw [eq]
    exact Nat.dvd_trans dr (Nat.dvd_mul_left ..)
  · intro p hp q hq ne r hr hs zero
    have d := (odd_child_facts (primes q hq).1 (primes q hq).2 hr).2.2.1
    exact ne (unique p hp q hq r hs (Nat.dvd_of_mod_eq_zero zero) d)

end UnitarySupport

namespace UnitarySupport

theorem mass_eq_list (xs : List Nat) (f : Nat → Rat) : mass f xs = (xs.map f).prod := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [mass,List.map_cons,List.prod_cons,ih]

theorem sorted_mass (s : Finset Nat) (f : Nat → Rat) :
    mass f (s.sort (· ≤ ·)) = ∏ p ∈ s, f p := by
  rw [mass_eq_list,((s.sort_perm_toList (· ≤ ·)).map f).prod_eq,Finset.prod_map_toList]

theorem binary_le_cap {a : Nat} (ha : 48 ≤ a) : A (2^a) ≤ binaryCap := by
  have pos : (0:Rat) < (↑(2^a : Nat):Rat) := Rat.natCast_pos.mpr (Nat.two_pow_pos _)
  have h : 2^48 ≤ (2^a:Nat) := Nat.pow_le_pow_right (by decide) ha
  have hc := Rat.natCast_le_natCast.mpr h
  have capEq : binaryCap = ((↑(2^48:Nat):Rat)+1)/(↑(2^48:Nat):Rat) := by decide +kernel
  rw [capEq]
  apply cross_le pos (by decide +kernel)
  grind only

theorem finset_budget_excluded {P S : Finset Nat} {a : Nat} {R : Rat}
    (primes : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (disjoint : ∀ p ∈ P, p ∉ S)
    (coverage : ∀ p ∈ P, ∀ r, r.Prime → r ≠ 2 → r ∣ p+1 → r ∈ P ∨ r ∈ S)
    (once : ∀ p ∈ P, ∀ r ∈ P, ¬r*r ∣ p+1)
    (unique : ∀ p ∈ P, ∀ q ∈ P, ∀ r ∈ P, r ∣ p+1 → r ∣ q+1 → p=q)
    (zpos : ∀ z ∈ S, 0 < z) (hz : total recip (S.sort (· ≤ ·)) ≤ budget)
    (ha : 48 ≤ a) (rp : 0 ≤ R) (rc : R ≤ ∏ z ∈ S, A z)
    (deficient : ∏ p ∈ P, A p < 2)
    (balance : A (2^a)*R*(∏ p ∈ P, A p) = 2) :
    False := by
  let ps := P.sort (· ≤ ·)
  let zs := S.sort (· ≤ ·)
  have pMem {p} : p ∈ ps ↔ p ∈ P := Finset.mem_sort _
  have zMem {z} : z ∈ zs ↔ z ∈ S := Finset.mem_sort _
  have data : SimpleFactors ps (· ∈ zs) oddChildren := simple_of_divisor_facts
    (fun p hp => primes p (pMem.mp hp)) (by
      intro p hp r hr hn hd
      rcases coverage p (pMem.mp hp) r hr hn hd with v|v
      · exact Or.inl (pMem.mpr v)
      · exact Or.inr (zMem.mpr v))
    (fun p hp r hr => once p (pMem.mp hp) r (pMem.mp hr))
    (fun p hp q hq r hr => unique p (pMem.mp hp) q (pMem.mp hq) r (pMem.mp hr))
  have so : ps.Pairwise (· < ·) := P.sortedLT_sort.pairwise
  exact excluded_balance data (fun r hr hp => disjoint r (pMem.mp hp) (zMem.mp hr))
    (fun p hp => by obtain ⟨pr,ne⟩ := primes p (pMem.mp hp); have := pr.two_le; omega)
    so (by rwa [sorted_mass]) (fun r hr => zpos r (zMem.mp hr))
    hz (binary_le_cap ha) rp (by rwa [sorted_mass]) (by rwa [sorted_mass])

end UnitarySupport

namespace UnitarySupport

theorem A_antitone {p q : Nat} (hp : 0 < p) (pq : p ≤ q) : A q ≤ A p := by
  have cp := Rat.natCast_pos.mpr hp
  have cq := Rat.natCast_le_natCast.mpr pq
  apply cross_le <;> grind

theorem unitary_rank_and_mass {n : Nat} (hn : n ≠ 0)
    (up : ∏ p ∈ n.primeFactors, (1+p^n.factorization p) = 2*n)
    (self : ∏ p ∈ n.primeFactors, p^n.factorization p = n)
    (S : Finset Nat) (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (large : ∀ z ∈ S, 128 ≤ z ∧ S.card+3 ≤ z)
    (adm : ∏ z ∈ S, (((z:Rat)+1)/((z:Rat)-2-(S.card:Rat))) ≤ 2101/2097) :
    S.card ≤ 10000000000 ∧ (48 ≤ n.factorization 2 → budget < total recip (S.sort (· ≤ ·))) := by
  classical
  have inN (p) (hp : p ∈ S) : p ∈ n.primeFactors := by
    obtain ⟨pr,_,d⟩ := (hS p).mp hp
    exact Nat.mem_primeFactors.mpr ⟨pr,(dvd_pow_self p (by decide : 2 ≠ 0)).trans d,hn⟩
  by_cases ha : 48 ≤ n.factorization 2
  · let T := n.primeFactors.erase 2
    let P := T.filter (fun p => p ∉ S)
    have inP {p} (hp : p ∈ P) : p ∈ n.primeFactors ∧ p ≠ 2 ∧ p ∉ S := by
      obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hp
      exact ⟨Finset.mem_of_mem_erase h1,Finset.ne_of_mem_erase h1,h2⟩
    have ps (p) (hp : p ∈ P) : p.Prime ∧ p ≠ 2 :=
      ⟨Nat.prime_of_mem_primeFactors (inP hp).1,(inP hp).2.1⟩
    have simple (p) (hp : p ∈ P) : n.factorization p = 1 := by
      have pr := (ps p hp).1
      have po := pr.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors (inP hp).1)
      have lo : ¬ 2 ≤ n.factorization p := fun le =>
        (inP hp).2.2 ((hS p).mpr ⟨pr,(ps p hp).2,(pr.pow_dvd_iff_le_factorization hn).mpr le⟩)
      omega
    have block (p) (hp : p ∈ P) : 1+p^n.factorization p = p+1 := by rw [simple p hp,pow_one,Nat.add_comm]
    have source (p) (hp : p ∈ P) : p+1 ∣ 2*n := by
      rw [← up,← block p hp]
      exact Finset.dvd_prod_of_mem _ (inP hp).1
    have sq (r) (hr : r ∈ P) : ¬r*r ∣ 2*n := by
      have pr := (ps r hr).1
      have d : ¬ r ∣ 2 := fun h => (ps r hr).2 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp h)
      have val : (2*n).factorization r = 1 := by
        rw [Nat.factorization_mul (by decide) hn,Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd d,simple r hr,zero_add]
      intro h
      have h' := (pr.pow_dvd_iff_le_factorization (Nat.mul_ne_zero (by decide) hn)).mp
        (show r^2 ∣ 2*n by simpa [pow_two] using h)
      omega
    have cover (p) (hp : p ∈ P) (r) (hr : r.Prime) (nr : r ≠ 2) (d : r ∣ p+1) : r ∈ P ∨ r ∈ S := by
      by_cases hz : r ∈ S
      · exact Or.inr hz
      · have dn : r ∣ n := ((Nat.Prime.dvd_mul hr).mp (d.trans (source p hp))).resolve_left
          (fun h => nr ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h))
        exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨nr,Nat.mem_primeFactors.mpr ⟨hr,dn,hn⟩⟩,hz⟩)
    have uniq (p) (hp : p ∈ P) (q) (hq : q ∈ P) (r) (hr : r ∈ P)
        (dp : r ∣ p+1) (dq : r ∣ q+1) : p=q := by
      by_contra diff
      have sub : ({p,q} : Finset Nat) ⊆ n.primeFactors := by
        intro x hx
        rcases Finset.mem_insert.mp hx with e | e
        · exact e ▸ (inP hp).1
        · exact (Finset.mem_singleton.mp e) ▸ (inP hq).1
      have db := Finset.prod_dvd_prod_of_subset _ _ (fun x => 1+x^n.factorization x) sub
      rw [Finset.prod_pair diff,block p hp,block q hq,up] at db
      exact sq r hr ((Nat.mul_dvd_mul dp dq).trans db)
    have two : 2 ∈ n.primeFactors := by
      rw [← Nat.support_factorization,Finsupp.mem_support_iff]
      omega
    have sEq : T.filter (fun p => p ∈ S) = S := by
      ext p
      constructor
      · exact fun h => (Finset.mem_filter.mp h).2
      · exact fun h => Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨((hS p).mp h).2.1,inN p h⟩,h⟩
    have massTotal : ∏ p ∈ n.primeFactors, A (p^n.factorization p) = 2 := by
      have num : (∏ p ∈ n.primeFactors, ((↑(p^n.factorization p):Rat)+1)) = (2:Rat)*n := by
        exact_mod_cast (show ∏ p ∈ n.primeFactors, (p^n.factorization p+1) = 2*n by simpa [Nat.add_comm] using up)
      have den : (∏ p ∈ n.primeFactors, (↑(p^n.factorization p):Rat)) = (n:Rat) := by exact_mod_cast self
      unfold A
      rw [Finset.prod_div_distrib,num,den,Rat.mul_div_cancel (by exact_mod_cast hn)]
    let R := ∏ z ∈ S, A (z^n.factorization z)
    have b : A (2^n.factorization 2)*R*(∏ p ∈ P, A p) = 2 := by
      rw [← Finset.mul_prod_erase _ _ two] at massTotal
      rw [← Finset.prod_filter_mul_prod_filter_not T (fun p => p ∈ S),sEq] at massTotal
      have rp : (∏ p ∈ P, A (p^n.factorization p)) = ∏ p ∈ P, A p :=
        Finset.prod_congr rfl (fun p hp => by rw [simple p hp,pow_one])
      rw [← rp]
      simpa only [R,P,mul_assoc] using massTotal
    have zval (z) (hz : z ∈ S) : 1 ≤ n.factorization z := by
      have := ((hS z).mp hz).1.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors (inN z hz))
      omega
    have ze (z) (hz : z ∈ S) : z ≤ z^n.factorization z := by
      simpa using Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors (inN z hz)).pos (zval z hz)
    have zpos (z) (hz : z ∈ S) : 1 ≤ A (z^n.factorization z) :=
      one_le_A (Nat.le_trans (Nat.prime_of_mem_primeFactors (inN z hz)).two_le (ze z hz))
    have r1 : 1 ≤ R := by
      unfold R
      rw [← sorted_mass]
      exact mass_ge_one _ _ (fun z hz => zpos z ((Finset.mem_sort _).mp hz))
    have rc : R ≤ ∏ z ∈ S, A z := by
      unfold R
      rw [← sorted_mass,← sorted_mass]
      exact mass_le _ (fun z hz => zpos z ((Finset.mem_sort _).mp hz)) (fun z hz => by
        have mem := (Finset.mem_sort _).mp hz
        exact A_antitone ((hS z).mp mem).1.pos (ze z mem))
    have b1 : 1 < A (2^n.factorization 2) := by
      have hp := Nat.two_pow_pos (n.factorization 2)
      rw [A_eq_add_recip hp]
      have hh := Rat.inv_pos.mpr (Rat.natCast_pos.mpr hp)
      unfold recip
      linarith
    have ps1 : 1 ≤ ∏ p ∈ P, A p := by
      rw [← sorted_mass]
      exact mass_ge_one _ _ (fun p hp => one_le_A (ps p ((Finset.mem_sort _).mp hp)).1.two_le)
    have defic : ∏ p ∈ P, A p < 2 := by
      have scale := Rat.mul_le_mul_of_nonneg_left r1 (le_trans (by decide) (le_of_lt b1))
      have big : 1 < A (2^n.factorization 2)*R := by linarith
      have gt := mul_lt_mul_of_pos_right big (by linarith only [ps1] : 0 < ∏ p ∈ P, A p)
      linarith
    have rich : budget < total recip (S.sort (· ≤ ·)) := by
      by_contra! hz
      exact finset_budget_excluded ps (fun _ hp => (inP hp).2.2) cover
        (fun p hp r hr d => sq r hr (d.trans (source p hp))) uniq
        (fun z hz => ((hS z).mp hz).1.pos) hz ha (by linarith) rc defic b
    refine ⟨?_,fun _ => rich⟩
    by_contra! rank
    have l : (S.sort (· ≤ ·)).length = S.card := Finset.length_sort ..
    have bound := admissible_budget (S.sort (· ≤ ·)) (by omega)
      (fun r hr => l ▸ (large r ((Finset.mem_sort _).mp hr)).2) (by
        rw [l,sorted_mass]
        exact adm)
    exact (not_lt_of_ge bound) rich
  · have evenFactor (p) (hp : p ∈ S) : 2 ∣ 1+p^n.factorization p := by
      have odd := ((hS p).mp hp).1.odd_of_ne_two ((hS p).mp hp).2.1
      rw [Nat.add_comm,← even_iff_two_dvd]
      exact odd.pow.add_one
    have d : 2^S.card ∣ 2*n := by
      rw [← up,← Finset.prod_const]
      exact (Finset.prod_dvd_prod_of_dvd _ _ evenFactor).trans
        (Finset.prod_dvd_prod_of_subset _ _ _ inN)
    have h := (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.mul_ne_zero (by decide) hn)).mp d
    rw [Nat.factorization_mul (by decide) hn,Finsupp.add_apply,Nat.prime_two.factorization_self] at h
    exact ⟨by omega,fun h => False.elim (ha h)⟩

end UnitarySupport

namespace UnitarySupport

theorem total_recip_floor (xs : List Nat) (z : Nat) (hz : 0 < z) (low : ∀ p ∈ xs, z ≤ p) :
    total recip xs ≤ (xs.length:Rat)*recip z := by
  induction xs with
  | nil => simp [total]
  | cons p ps ih =>
    have hp := low p (by simp)
    have tail := ih (fun q hq => low q (by simp [hq]))
    have cp := Rat.natCast_pos.mpr hz
    have cq := Rat.natCast_le_natCast.mpr hp
    have lt : (0:Rat) < (p:Rat) := lt_of_lt_of_le cp cq
    have d := cross_le (a:=1) (b:=(p:Rat)) (c:=1) (d:=(z:Rat)) lt cp (by linarith)
    have h : recip p ≤ recip z := by simpa [recip,div_eq_mul_inv] using d
    simp only [total,List.length_cons,Nat.cast_add,Nat.cast_one]
    linarith

theorem unitary_small_repeat {n : Nat} (hn : n ≠ 0)
    (up : ∏ p ∈ n.primeFactors, (1+p^n.factorization p) = 2*n)
    (self : ∏ p ∈ n.primeFactors, p^n.factorization p = n)
    (S : Finset Nat) (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (large : ∀ z ∈ S, 128 ≤ z ∧ S.card+3 ≤ z)
    (adm : ∏ z ∈ S, (((z:Rat)+1)/((z:Rat)-2-(S.card:Rat))) ≤ 2101/2097)
    (ha : 48 ≤ n.factorization 2) : ∃ p ∈ S, p < 2^76 := by
  obtain ⟨rank,rich⟩ := unitary_rank_and_mass hn up self S hS large adm
  by_contra! allBig
  have bound := total_recip_floor (S.sort (· ≤ ·)) (2^76) (by decide)
    (fun p hp => allBig p ((Finset.mem_sort _).mp hp))
  rw [Finset.length_sort] at bound
  have r : (S.card:Rat) ≤ 10000000000 := Rat.natCast_le_natCast.mpr rank
  have c := Rat.mul_le_mul_of_nonneg_right r (recip_nonneg (2^76))
  have e : (10000000000:Rat)*recip (2^76) ≤ budget := by decide +kernel
  exact (not_lt_of_ge (bound.trans (c.trans e))) (rich ha)

end UnitarySupport

theorem ancestor_solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H2_R2_H3_R1.H1 := by
  refine ⟨10000000000,?_⟩
  intro n hn _ S spec large adm _ _ _ _ _ _ _ _ _
  have up := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.prod_eq_two_mul hn
  have self := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.prod_primeFactors_pow_self hn.2.ne'
  exact (UnitarySupport.unitary_rank_and_mass hn.2.ne' up self S spec large adm).1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R3_H2_R2_H3_R1_H1_R41.H4 := by
  obtain ⟨A, hA⟩ := ancestor_solution
  exact ⟨A, fun n hu _ _ => hA n hu⟩
