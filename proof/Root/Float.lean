/- SPDX-License-Identifier: MIT
   Copyright (c) 2026 dIHlHIb
   Developed with AI assistance. -/
import Root.Spec

/-! # Binary64 arithmetic on normal numbers and zero, in the four rounding modes -/

namespace Root

/-- The number `m · 2^e`. -/
structure Dbl where
  m : Int
  e : Int
  deriving Repr, Inhabited

/-- Whether the magnitude is increased when `rem` of `2^k` is cut off below `q`. -/
def roundUp (md : Mode) (neg : Bool) (q rem k : Nat) : Bool :=
  match md.dir neg with
  | .near => 2 ^ k < 2 * rem || (2 ^ k == 2 * rem && q % 2 == 1)
  | .up => rem != 0
  | .down => false

/-- Round `m · 2^e` to 53 bits. -/
def rnd (md : Mode) (m e : Int) : Dbl :=
  let a := m.natAbs
  let k : Nat := a.log2 + 1 - 53
  if k = 0 then ⟨m, e⟩ else
  let q : Nat := a / 2 ^ k + if roundUp md (decide (m < 0)) (a / 2 ^ k) (a % 2 ^ k) k then 1 else 0
  ⟨if m < 0 then -(q : Int) else (q : Int), e + (k : Int)⟩

def mul (md : Mode) (a b : Dbl) : Dbl := rnd md (a.m * b.m) (a.e + b.e)

/-- `a + b` before rounding. -/
def addExact (a b : Dbl) : Dbl :=
  let e := min a.e b.e
  ⟨a.m * 2 ^ (a.e - e).toNat + b.m * 2 ^ (b.e - e).toNat, e⟩

def fma (md : Mode) (a b c : Dbl) : Dbl :=
  let s := addExact ⟨a.m * b.m, a.e + b.e⟩ c
  rnd md s.m s.e

def add (md : Mode) (a b : Dbl) : Dbl := fma md a ⟨1, 0⟩ b

/-- `1/n` for `0 < |n| < 2^32`: 88 quotient bits or more, then a sticky bit. -/
def recip (md : Mode) (n : Int) : Dbl :=
  let q := 2 ^ 120 / n.natAbs
  let a : Nat := 2 * q + if 2 ^ 120 % n.natAbs = 0 then 0 else 1
  rnd md (if n < 0 then -(a : Int) else a) (-121)

/-- Nearest integer to `m · 2^e`, ties to even, in every rounding mode. -/
def roundEven (x : Dbl) : Int :=
  if 0 ≤ x.e then x.m * 2 ^ x.e.toNat else
  let d : Int := 2 ^ (-x.e).toNat
  let q := x.m / d
  let r := x.m % d
  if d < 2 * r ∨ (d = 2 * r ∧ q % 2 = 1) then q + 1 else q

/-- The binary64 word of a positive normal number that needs at most 53 bits. -/
def toBits (x : Dbl) : Nat :=
  let a := x.m.natAbs
  let l := a.log2
  ((x.e + l + 1023).toNat) * 2 ^ 52 + (a * 2 ^ 52 / 2 ^ l - 2 ^ 52)

/-- Value of a positive normal binary64 word, in units of `2^-1074`. -/
def dval (w : Nat) : Nat := (2 ^ 52 + w % 2 ^ 52) * 2 ^ (w / 2 ^ 52 - 1)

/-- Conversion of a positive binary64 word to binary32; the result must be normal. -/
def toFloat (d : Dir) (w : Nat) : Nat :=
  let q := w / 2 ^ 29
  let r := w % 2 ^ 29
  let inc := match d with
    | .near => 2 ^ 28 < r || (r == 2 ^ 28 && q % 2 == 1)
    | .up => r != 0
    | .down => false
  q - 896 * 2 ^ 23 + if inc then 1 else 0

end Root
