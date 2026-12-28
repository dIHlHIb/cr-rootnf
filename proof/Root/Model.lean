/- SPDX-License-Identifier: MIT
   Copyright (c) 2026 dIHlHIb
   Developed with AI assistance. -/
import Root.Tables

/-! # The function `cr_rootnf`, statement by statement -/

namespace Root

/-! ## Exact roots -/

def findKey (key : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, i =>
    let k := rootKeys.getD i 0
    if k = key then rootOdds.getD i 0 else if k = 0 then 0 else findKey key fuel ((i + 1) % 512)

/-- Trailing zero bits of a positive number below `2^24`. -/
def ctz : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, a => if a % 2 = 0 then ctz fuel (a / 2) + 1 else 0

/-- The odd part of the root of an odd number, or `0`. -/
def oddRoot (odd : Nat) (n : Int) : Nat :=
  if odd = 1 then 1
  else if n < 3 ∨ 15 < n then 0
  else
    let key := n.toNat * 2 ^ 24 + odd
    findKey key 512 (key * 2654435761 % 2 ^ 32 / 2 ^ 23)

/-- `exact_word`; `0` when no exact root is found. -/
def exactWord (mant : Nat) (e n : Int) : Nat :=
  let sig := 2 ^ 23 + mant
  let zeros := ctz 24 sig
  let odd := sig / 2 ^ zeros
  let xe : Int := e - 23 + zeros
  let r := oddRoot odd n
  if r = 0 then 0
  else if xe ≠ 0 ∧ (149 < n.natAbs ∨ xe % n ≠ 0) then 0
  else
    let exp := if xe = 0 then 0 else xe / n
    let lead := r.log2
    (exp + lead + 127).toNat * 2 ^ 23 + r * 2 ^ (23 - lead) % 2 ^ 23

/-! ## Comparison with a rounding boundary -/

/-- The number `sig · 2^(exp-p+1)` with `2^(p-1) ≤ sig < 2^p`. -/
structure Endpoint where
  sig : Nat
  exp : Int

def ofBits (p w : Nat) : Endpoint :=
  ⟨(2 ^ 52 + w % 2 ^ 52) * 2 ^ (p - 53), (w / 2 ^ 52 : Nat) - 1023⟩

def Endpoint.lt (a b : Endpoint) : Bool := a.exp < b.exp || (a.exp == b.exp && a.sig < b.sig)

/-- `root_multiply` on significands of `p` bits. -/
def times (p : Nat) (upward : Bool) (a b : Endpoint) : Endpoint :=
  let t := a.sig * b.sig
  let shift := if 2 ^ (2 * p - 1) ≤ t then 1 else 0
  let cut := p - 1 + shift
  let q := t / 2 ^ cut
  let q := if upward && t % 2 ^ cut != 0 then q + 1 else q
  if q = 2 ^ p then ⟨2 ^ (p - 1), a.exp + b.exp + shift + 1⟩
  else ⟨q, a.exp + b.exp + shift⟩

/-- The square-and-multiply loop of `root_at_precision`. -/
def powLoop (p : Nat) : Nat → Nat → Endpoint × Endpoint → Endpoint × Endpoint →
    Endpoint × Endpoint
  | 0, _, acc, _ => acc
  | fuel + 1, k, acc, base =>
    if k = 0 then acc else
    let acc := if k % 2 = 1 then (times p false acc.1 base.1, times p true acc.2 base.2) else acc
    powLoop p fuel (k / 2) acc (times p false base.1 base.1, times p true base.2 base.2)

def oneBits : Nat := 0x3ff0000000000000

/-- `root_at_precision` for `p` bits: `x` and `grid` are binary64 words. -/
def sideAt (p x : Nat) (n : Int) (grid : Nat) : Option Int :=
  let start := ofBits p (if n < 0 then x else oneBits)
  let ref := ofBits p (if n < 0 then oneBits else x)
  let g := ofBits p grid
  let r := powLoop p 33 n.natAbs (start, start) (g, g)
  if r.2.lt ref then some 1
  else if ref.lt r.1 then some (-1)
  else if !ref.lt r.2 && !r.1.lt ref then some 0
  else none

/-- `root_grid_side`: first 128 bits, then doubled precision. `none` stands for a
failed allocation, or more than `fuel` attempts. -/
def side (x : Nat) (n : Int) (grid : Nat) : Nat → Nat → Option Int
  | 0, _ => none
  | fuel + 1, p => match sideAt p x n grid with
    | some s => some s
    | none => side x n grid fuel (2 * p)

/-! ## The fast approximation -/

/-- Exponent and mantissa field after normalization. -/
def split (u : Nat) : Int × Nat :=
  if u / 2 ^ 23 = 0 then
    let shift := 23 - u.log2
    (-126 - shift, u * 2 ^ shift % 2 ^ 23)
  else ((u / 2 ^ 23 : Nat) - 127, u % 2 ^ 23)

/-- The scaled logarithm `t`. -/
def approxLog (md : Mode) (mant : Nat) (e n : Int) : Dbl :=
  let m : Dbl := ⟨2 ^ 23 + mant, -23⟩
  let i := mant / 2 ^ 16
  let r := fma md m (logInv.getD i default) ⟨-1, 0⟩
  let r2 := mul md r r
  let p := fma md (mul md r2 r2) (fma md r (logP.getD 5 default) (logP.getD 4 default))
    (fma md r2 (fma md r (logP.getD 3 default) (logP.getD 2 default))
      (fma md r (logP.getD 1 default) (logP.getD 0 default)))
  mul md (add md ⟨e, 0⟩ (fma md r p (logT.getD i default))) (recip md n)

/-- The binary64 word `uy`. -/
def approxExp (md : Mode) (t : Dbl) : Nat :=
  let k := roundEven ⟨t.m, t.e + 6⟩
  let f := fma md ⟨k, 0⟩ ⟨-1, -6⟩ t
  let f2 := mul md f f
  let q := fma md (mul md f2 f2) (fma md f (expQ.getD 4 default) (expQ.getD 3 default))
    (fma md f2 (fma md f (expQ.getD 2 default) (expQ.getD 1 default))
      (mul md f (expQ.getD 0 default)))
  let tab := expT.getD (k % 64).toNat default
  ((toBits (fma md tab q tab) : Int) + k / 64 * 2 ^ 52).toNat

def approx (md : Mode) (u : Nat) (n : Int) : Nat :=
  approxExp md (approxLog md (split u).2 (split u).1 n)

/-! ## The function -/

/-- `near_one`, as a magnitude. -/
def nearOne (d : Dir) (u : Nat) (n : Int) : Nat :=
  toFloat d (if (0x3f800000 < u) = (0 < n) then 0x3ff0000001000000 else 0x3feffffffe000000)

/-- Binary64 word of a positive binary32 number, `double_bits((double) x)`. -/
def widen (u : Nat) : Nat := ((split u).1 + 1023).toNat * 2 ^ 52 + (split u).2 * 2 ^ 29

/-- The general path for a positive magnitude; `none` if the comparison fails. -/
def general (md : Mode) (d : Dir) (fuel u : Nat) (n : Int) : Option Nat :=
  let w := approx md u n
  let low := w % 2 ^ 28
  if low ≤ 8192 ∨ 2 ^ 28 - 8192 ≤ low then
    -- `fabs(y - 1.0) < 0x1p-27`
    if 0x3feffffffc000000 < w ∧ w < 0x3ff0000002000000 then some (nearOne d u n)
    else
      let grid := (w + 2 ^ 27) / 2 ^ 28 * 2 ^ 28
      match side (widen u) n grid fuel 128 with
      | some s => some (toFloat d ((grid : Int) + s).toNat)
      | none => none
  else some (toFloat d w)

/-- Operations left to the platform: `sqrtf(x)` and `1.0f / x` on positive words. -/
structure Platform where
  sqrt : Dir → Nat → Nat
  inv : Dir → Nat → Nat

def nan : Nat := 0x7fc00000

/-- `cr_rootnf` on 32-bit words. `fuel` bounds the attempts of the comparison. -/
def crRootnf (P : Platform) (fuel : Nat) (md : Mode) (x : Nat) (n : Int) : Nat :=
  let sign := x / 2 ^ 31 * 2 ^ 31
  let u := x % 2 ^ 31
  let d := md.dir (x / 2 ^ 31 == 1)
  if n = 0 ∨ (sign ≠ 0 ∧ u ≠ 0 ∧ u ≤ inf ∧ n % 2 = 0) then nan
  else if inf < u then x ||| 0x400000
  else if u = inf then if 0 < n then x else sign
  else if u = 0 then
    let s := if n % 2 = 1 then sign else 0
    if 0 < n then s else s + inf
  else if n = 1 ∨ u = 0x3f800000 then x
  else if n = -1 then sign + P.inv d u
  else if n = 2 then P.sqrt d u
  else if 0x100000000 ≤ n ∨ n ≤ -0x100000000 then sign + nearOne d u n
  else
    let e := split u
    let exact := if e.2 = 0 ∨ (3 ≤ n ∧ n ≤ 15) then exactWord e.2 e.1 n else 0
    if exact ≠ 0 then sign + exact
    else match general md d fuel u n with
      | some r => sign + r
      | none => nan

end Root
