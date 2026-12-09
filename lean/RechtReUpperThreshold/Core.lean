/-!
# Core Definitions for `RechtReUpperThreshold` (Init-only, ZERO Mathlib)
-/

namespace RechtReUpperThreshold

structure GInt where
  re : Int
  im : Int
deriving DecidableEq, Repr

namespace GInt

def zero : GInt := ⟨0, 0⟩
def one : GInt := ⟨1, 0⟩
def iUnit : GInt := ⟨0, 1⟩

def add (a b : GInt) : GInt := ⟨a.re + b.re, a.im + b.im⟩
def sub (a b : GInt) : GInt := ⟨a.re - b.re, a.im - b.im⟩
def neg (a : GInt) : GInt := ⟨-a.re, -a.im⟩
def conj (a : GInt) : GInt := ⟨a.re, -a.im⟩
def mul (a b : GInt) : GInt := ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩
def smul (c : Int) (a : GInt) : GInt := ⟨c * a.re, c * a.im⟩
def normSq (a : GInt) : Int := a.re * a.re + a.im * a.im

instance : Add GInt := ⟨add⟩
instance : Sub GInt := ⟨sub⟩
instance : Neg GInt := ⟨neg⟩
instance : Mul GInt := ⟨mul⟩

end GInt

structure Mat3G where
  a00 : GInt
  a01 : GInt
  a02 : GInt
  a10 : GInt
  a11 : GInt
  a12 : GInt
  a20 : GInt
  a21 : GInt
  a22 : GInt
deriving DecidableEq, Repr

structure Vec3G where
  v0 : GInt
  v1 : GInt
  v2 : GInt
deriving DecidableEq, Repr

namespace Mat3G

def zero : Mat3G :=
  ⟨GInt.zero, GInt.zero, GInt.zero,
   GInt.zero, GInt.zero, GInt.zero,
   GInt.zero, GInt.zero, GInt.zero⟩

def scaleId (c : Int) : Mat3G :=
  ⟨⟨c, 0⟩, GInt.zero, GInt.zero,
   GInt.zero, ⟨c, 0⟩, GInt.zero,
   GInt.zero, GInt.zero, ⟨c, 0⟩⟩

def one : Mat3G := scaleId 1

def add (A B : Mat3G) : Mat3G :=
  ⟨A.a00 + B.a00, A.a01 + B.a01, A.a02 + B.a02,
   A.a10 + B.a10, A.a11 + B.a11, A.a12 + B.a12,
   A.a20 + B.a20, A.a21 + B.a21, A.a22 + B.a22⟩

def mul (A B : Mat3G) : Mat3G :=
  ⟨A.a00 * B.a00 + A.a01 * B.a10 + A.a02 * B.a20,
   A.a00 * B.a01 + A.a01 * B.a11 + A.a02 * B.a21,
   A.a00 * B.a02 + A.a01 * B.a12 + A.a02 * B.a22,
   A.a10 * B.a00 + A.a11 * B.a10 + A.a12 * B.a20,
   A.a10 * B.a01 + A.a11 * B.a11 + A.a12 * B.a21,
   A.a10 * B.a02 + A.a11 * B.a12 + A.a12 * B.a22,
   A.a20 * B.a00 + A.a21 * B.a10 + A.a22 * B.a20,
   A.a20 * B.a01 + A.a21 * B.a11 + A.a22 * B.a21,
   A.a20 * B.a02 + A.a21 * B.a12 + A.a22 * B.a22⟩

def adjoint (A : Mat3G) : Mat3G :=
  ⟨A.a00.conj, A.a10.conj, A.a20.conj,
   A.a01.conj, A.a11.conj, A.a21.conj,
   A.a02.conj, A.a12.conj, A.a22.conj⟩

def scaledOuter (c : Int) (v : Vec3G) : Mat3G :=
  ⟨GInt.smul c (v.v0 * v.v0.conj), GInt.smul c (v.v0 * v.v1.conj), GInt.smul c (v.v0 * v.v2.conj),
   GInt.smul c (v.v1 * v.v0.conj), GInt.smul c (v.v1 * v.v1.conj), GInt.smul c (v.v1 * v.v2.conj),
   GInt.smul c (v.v2 * v.v0.conj), GInt.smul c (v.v2 * v.v1.conj), GInt.smul c (v.v2 * v.v2.conj)⟩

def innerG (v x : Vec3G) : GInt :=
  v.v0.conj * x.v0 + v.v1.conj * x.v1 + v.v2.conj * x.v2

def quadG (A : Mat3G) (x : Vec3G) : GInt :=
  let y0 := A.a00 * x.v0 + A.a01 * x.v1 + A.a02 * x.v2
  let y1 := A.a10 * x.v0 + A.a11 * x.v1 + A.a12 * x.v2
  let y2 := A.a20 * x.v0 + A.a21 * x.v1 + A.a22 * x.v2
  x.v0.conj * y0 + x.v1.conj * y1 + x.v2.conj * y2

def entry (A : Mat3G) (r c : Fin 3) : GInt :=
  match r.val, c.val with
  | 0, 0 => A.a00 | 0, 1 => A.a01 | 0, 2 => A.a02
  | 1, 0 => A.a10 | 1, 1 => A.a11 | 1, 2 => A.a12
  | _, 0 => A.a20 | _, 1 => A.a21 | _, _ => A.a22

end Mat3G

inductive BinTree (α : Type) where
  | empty : BinTree α
  | leaf (v : α) : BinTree α
  | node (l r : BinTree α) : BinTree α
deriving DecidableEq, Repr

def BinTree.mkNode {α : Type} : BinTree α → BinTree α → BinTree α
  | .empty, .empty => .empty
  | l, r => .node l r

def BinTree.singleton0 {α : Type} (one : α) : Nat → BinTree α
  | 0 => .leaf one
  | d + 1 => .node (BinTree.singleton0 one d) .empty

def BinTree.zipAdd {α : Type} (add : α → α → α) : BinTree α → BinTree α → BinTree α
  | .empty, t => t
  | t, .empty => t
  | .leaf a, .leaf b => .leaf (add a b)
  | .node l1 r1, .node l2 r2 => BinTree.mkNode (BinTree.zipAdd add l1 l2) (BinTree.zipAdd add r1 r2)
  | t, _ => t

def BinTree.map {α β : Type} (f : α → β) : BinTree α → BinTree β
  | .empty => .empty
  | .leaf a => .leaf (f a)
  | .node l r => .node (BinTree.map f l) (BinTree.map f r)

def BinTree.pushBit {α : Type} (add : α → α → α) (f : α → α) :
    Nat → BinTree α → BinTree α → BinTree α
  | _, .empty, dst => dst
  | 0, .node srcL _, .empty => BinTree.mkNode .empty (BinTree.map f srcL)
  | 0, .node srcL _, .node dstL dstR =>
    BinTree.mkNode dstL (BinTree.zipAdd add dstR (BinTree.map f srcL))
  | j + 1, .node srcL srcR, .empty =>
    BinTree.mkNode (BinTree.pushBit add f j srcL .empty) (BinTree.pushBit add f j srcR .empty)
  | j + 1, .node srcL srcR, .node dstL dstR =>
    BinTree.mkNode (BinTree.pushBit add f j srcL dstL) (BinTree.pushBit add f j srcR dstR)
  | _, _, dst => dst

def BinTree.sumAll {α : Type} (z : α) (add : α → α → α) : BinTree α → α
  | .empty => z
  | .leaf v => v
  | .node .empty r => BinTree.sumAll z add r
  | .node l .empty => BinTree.sumAll z add l
  | .node l r => add (BinTree.sumAll z add l) (BinTree.sumAll z add r)

def octVec : Fin 6 → Vec3G
  | ⟨0, _⟩ => ⟨⟨1, 0⟩, ⟨1, 0⟩, ⟨1, 1⟩⟩
  | ⟨1, _⟩ => ⟨⟨1, 0⟩, ⟨-1, 0⟩, ⟨-1, 1⟩⟩
  | ⟨2, _⟩ => ⟨⟨1, 0⟩, ⟨1, 0⟩, ⟨-1, -1⟩⟩
  | ⟨3, _⟩ => ⟨⟨1, 0⟩, ⟨-1, 0⟩, ⟨1, -1⟩⟩
  | ⟨4, _⟩ => ⟨⟨2, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩
  | ⟨5, _⟩ => ⟨⟨0, 0⟩, ⟨2, 0⟩, ⟨0, 0⟩⟩

def octMat (j : Fin 6) : Mat3G := Mat3G.scaledOuter 3 (octVec j)

def octDpStep (src : BinTree Mat3G) : BinTree Mat3G :=
  let t := BinTree.empty
  let t := BinTree.pushBit Mat3G.add (Mat3G.mul (octMat 0)) 0 src t
  let t := BinTree.pushBit Mat3G.add (Mat3G.mul (octMat 1)) 1 src t
  let t := BinTree.pushBit Mat3G.add (Mat3G.mul (octMat 2)) 2 src t
  let t := BinTree.pushBit Mat3G.add (Mat3G.mul (octMat 3)) 3 src t
  let t := BinTree.pushBit Mat3G.add (Mat3G.mul (octMat 4)) 4 src t
  BinTree.pushBit Mat3G.add (Mat3G.mul (octMat 5)) 5 src t

def octDpLevel : Nat → BinTree Mat3G
  | 0 => BinTree.singleton0 Mat3G.one 6
  | k + 1 => octDpStep (octDpLevel k)

def octSumLevel (k : Nat) : Mat3G :=
  BinTree.sumAll Mat3G.zero Mat3G.add (octDpLevel k)

/-- Literal matrix product `M_{i_1} * ... * M_{i_k}` of a tuple of indices in `Fin 6`. -/
def prodOct : List (Fin 6) → Mat3G
  | [] => Mat3G.one
  | i :: rest => Mat3G.mul (octMat i) (prodOct rest)

/-- Sum of `prodOct t` over an explicit list of tuples. -/
def sumListOct : List (List (Fin 6)) → Mat3G
  | [] => Mat3G.zero
  | t :: ts => Mat3G.add (prodOct t) (sumListOct ts)

/-- Mirror `BinTree` accumulating the literal repetition-free tuples of `Fin 6`
    (depth `6`, same structural transitions as `octDpStep`, zero matrix arithmetic). -/
def octTuplesStep (src : BinTree (List (List (Fin 6)))) : BinTree (List (List (Fin 6))) :=
  let t := BinTree.empty
  let t := BinTree.pushBit List.append (List.map (fun xs => (0 : Fin 6) :: xs)) 0 src t
  let t := BinTree.pushBit List.append (List.map (fun xs => (1 : Fin 6) :: xs)) 1 src t
  let t := BinTree.pushBit List.append (List.map (fun xs => (2 : Fin 6) :: xs)) 2 src t
  let t := BinTree.pushBit List.append (List.map (fun xs => (3 : Fin 6) :: xs)) 3 src t
  let t := BinTree.pushBit List.append (List.map (fun xs => (4 : Fin 6) :: xs)) 4 src t
  BinTree.pushBit List.append (List.map (fun xs => (5 : Fin 6) :: xs)) 5 src t

def octTuplesLevel : Nat → BinTree (List (List (Fin 6)))
  | 0 => BinTree.singleton0 [[]] 6
  | k + 1 => octTuplesStep (octTuplesLevel k)

def octTupleList (k : Nat) : List (List (Fin 6)) :=
  BinTree.sumAll [] List.append (octTuplesLevel k)

structure Cyc7 where
  c0 : Int
  c1 : Int
  c2 : Int
  c3 : Int
  c4 : Int
  c5 : Int
  c6 : Int
deriving DecidableEq, Repr

namespace Cyc7
def zero : Cyc7 := ⟨0, 0, 0, 0, 0, 0, 0⟩
def one : Cyc7 := ⟨1, 0, 0, 0, 0, 0, 0⟩
def add (a b : Cyc7) : Cyc7 :=
  ⟨a.c0 + b.c0, a.c1 + b.c1, a.c2 + b.c2, a.c3 + b.c3, a.c4 + b.c4, a.c5 + b.c5, a.c6 + b.c6⟩

def shift (k : Nat) (a : Cyc7) : Cyc7 :=
  match k % 7 with
  | 0 => a
  | 1 => ⟨a.c6, a.c0, a.c1, a.c2, a.c3, a.c4, a.c5⟩
  | 2 => ⟨a.c5, a.c6, a.c0, a.c1, a.c2, a.c3, a.c4⟩
  | 3 => ⟨a.c4, a.c5, a.c6, a.c0, a.c1, a.c2, a.c3⟩
  | 4 => ⟨a.c3, a.c4, a.c5, a.c6, a.c0, a.c1, a.c2⟩
  | 5 => ⟨a.c2, a.c3, a.c4, a.c5, a.c6, a.c0, a.c1⟩
  | _ => ⟨a.c1, a.c2, a.c3, a.c4, a.c5, a.c6, a.c0⟩

def modPhi7 (a : Cyc7) : Cyc7 :=
  ⟨a.c0 - a.c6, a.c1 - a.c6, a.c2 - a.c6, a.c3 - a.c6, a.c4 - a.c6, a.c5 - a.c6, 0⟩
end Cyc7

structure Vec3C7 where
  x0 : Cyc7
  x1 : Cyc7
  x2 : Cyc7
deriving DecidableEq, Repr

def Vec3C7.zero : Vec3C7 := ⟨Cyc7.zero, Cyc7.zero, Cyc7.zero⟩
def Vec3C7.add (u v : Vec3C7) : Vec3C7 := ⟨Cyc7.add u.x0 v.x0, Cyc7.add u.x1 v.x1, Cyc7.add u.x2 v.x2⟩

def qr7Apply (j : Nat) (u : Vec3C7) : Vec3C7 :=
  let p0 := Cyc7.shift (7 - (1 * j) % 7) u.x0
  let p1 := Cyc7.shift (7 - (2 * j) % 7) u.x1
  let p2 := Cyc7.shift (7 - (4 * j) % 7) u.x2
  let proj := Cyc7.add p0 (Cyc7.add p1 p2)
  ⟨Cyc7.shift (1 * j) proj, Cyc7.shift (2 * j) proj, Cyc7.shift (4 * j) proj⟩

def qr7FixedStep (src : BinTree Vec3C7) : BinTree Vec3C7 :=
  let t := BinTree.empty
  let t := BinTree.pushBit Vec3C7.add (qr7Apply 1) 0 src t
  let t := BinTree.pushBit Vec3C7.add (qr7Apply 2) 1 src t
  let t := BinTree.pushBit Vec3C7.add (qr7Apply 3) 2 src t
  let t := BinTree.pushBit Vec3C7.add (qr7Apply 4) 3 src t
  let t := BinTree.pushBit Vec3C7.add (qr7Apply 5) 4 src t
  BinTree.pushBit Vec3C7.add (qr7Apply 6) 5 src t

def qr7FixedLevel : Nat → BinTree Vec3C7
  | 0 => BinTree.singleton0 (qr7Apply 0 ⟨Cyc7.one, Cyc7.zero, Cyc7.zero⟩) 6
  | k + 1 => qr7FixedStep (qr7FixedLevel k)

structure Cyc8 where
  c0 : Int
  c1 : Int
  c2 : Int
  c3 : Int
deriving DecidableEq, Repr

namespace Cyc8
def zero : Cyc8 := ⟨0, 0, 0, 0⟩
def one : Cyc8 := ⟨1, 0, 0, 0⟩
def add (a b : Cyc8) : Cyc8 := ⟨a.c0 + b.c0, a.c1 + b.c1, a.c2 + b.c2, a.c3 + b.c3⟩

def shift (k : Nat) (a : Cyc8) : Cyc8 :=
  match k % 8 with
  | 0 => a
  | 1 => ⟨-a.c3, a.c0, a.c1, a.c2⟩
  | 2 => ⟨-a.c2, -a.c3, a.c0, a.c1⟩
  | 3 => ⟨-a.c1, -a.c2, -a.c3, a.c0⟩
  | 4 => ⟨-a.c0, -a.c1, -a.c2, -a.c3⟩
  | 5 => ⟨a.c3, -a.c0, -a.c1, -a.c2⟩
  | 6 => ⟨a.c2, a.c3, -a.c0, -a.c1⟩
  | _ => ⟨a.c1, a.c2, a.c3, -a.c0⟩
end Cyc8

structure Vec3C8 where
  x0 : Cyc8
  x1 : Cyc8
  x2 : Cyc8
deriving DecidableEq, Repr

def Vec3C8.zero : Vec3C8 := ⟨Cyc8.zero, Cyc8.zero, Cyc8.zero⟩
def Vec3C8.add (u v : Vec3C8) : Vec3C8 := ⟨Cyc8.add u.x0 v.x0, Cyc8.add u.x1 v.x1, Cyc8.add u.x2 v.x2⟩

def z8Apply (j : Nat) (u : Vec3C8) : Vec3C8 :=
  let p0 := u.x0
  let p1 := Cyc8.shift (8 - (1 * j) % 8) u.x1
  let p2 := Cyc8.shift (8 - (3 * j) % 8) u.x2
  let proj := Cyc8.add p0 (Cyc8.add p1 p2)
  ⟨proj, Cyc8.shift (1 * j) proj, Cyc8.shift (3 * j) proj⟩

def z8FixedStep (src : BinTree Vec3C8) : BinTree Vec3C8 :=
  let t := BinTree.empty
  let t := BinTree.pushBit Vec3C8.add (z8Apply 1) 0 src t
  let t := BinTree.pushBit Vec3C8.add (z8Apply 2) 1 src t
  let t := BinTree.pushBit Vec3C8.add (z8Apply 3) 2 src t
  let t := BinTree.pushBit Vec3C8.add (z8Apply 4) 3 src t
  let t := BinTree.pushBit Vec3C8.add (z8Apply 5) 4 src t
  let t := BinTree.pushBit Vec3C8.add (z8Apply 6) 5 src t
  BinTree.pushBit Vec3C8.add (z8Apply 7) 6 src t

def z8FixedLevel : Nat → BinTree Vec3C8
  | 0 => BinTree.singleton0 ⟨Cyc8.one, Cyc8.one, Cyc8.one⟩ 7
  | k + 1 => z8FixedStep (z8FixedLevel k)

end RechtReUpperThreshold
