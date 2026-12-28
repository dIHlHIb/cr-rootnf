/- SPDX-License-Identifier: MIT
   Copyright (c) 2026 dIHlHIb
   Developed with AI assistance. -/

/-!
# What a correctly rounded binary32 root is

Everything is stated with natural numbers. `val u` is the value of the positive
binary32 word `u` in units of `2^-149`. The positive root `X^(1/n)` is described by
its position relative to fractions `p/q`, which needs integer powers only.
-/

namespace Root

inductive Mode where
  | near | up | down | zero
  deriving DecidableEq, Repr

def inf : Nat := 0x7f800000

/-- Value of a positive binary32 word, in units of `2^-149`. -/
def val (u : Nat) : Nat :=
  if u < 2 ^ 23 then u else (2 ^ 23 + u % 2 ^ 23) * 2 ^ (u / 2 ^ 23 - 1)

/-- The midpoint of the words `u` and `u+1`, in units of `2^-150`. -/
def mid (u : Nat) : Nat := val u + val (u + 1)

/-- `(val u · 2^-149)^(1/n) < p/q`, for `q > 0`. -/
def Below (u : Nat) (n : Int) (p q : Nat) : Prop :=
  if 0 < n then val u * q ^ n.natAbs < p ^ n.natAbs * 2 ^ 149
  else 2 ^ 149 * q ^ n.natAbs < val u * p ^ n.natAbs

/-- `(val u · 2^-149)^(1/n) > p/q`, for `q > 0`. -/
def Above (u : Nat) (n : Int) (p q : Nat) : Prop :=
  if 0 < n then p ^ n.natAbs * 2 ^ 149 < val u * q ^ n.natAbs
  else val u * p ^ n.natAbs < 2 ^ 149 * q ^ n.natAbs

/-- Rounding direction for a magnitude. -/
inductive Dir where
  | near | up | down
  deriving DecidableEq, Repr

def Mode.dir : Mode → (negative : Bool) → Dir
  | .near, _ => .near
  | .zero, _ => .down
  | .up, neg => if neg then .down else .up
  | .down, neg => if neg then .up else .down

/-- `r` is the binary32 word (possibly infinity) nearest to the root of `u` in the
given direction. Ties go to the even word. -/
def Rounded (d : Dir) (u : Nat) (n : Int) (r : Nat) : Prop :=
  match d with
  | .down => r < inf ∧ ¬ Below u n (val r) (2 ^ 149) ∧
      (r + 1 = inf ∨ Below u n (val (r + 1)) (2 ^ 149))
  | .up => 0 < r ∧ r ≤ inf ∧ Above u n (val (r - 1)) (2 ^ 149) ∧
      (r = inf ∨ ¬ Above u n (val r) (2 ^ 149))
  | .near => r ≤ inf ∧
      (r = 0 ∨ Above u n (mid (r - 1)) (2 ^ 150) ∨
        (r % 2 = 0 ∧ ¬ Below u n (mid (r - 1)) (2 ^ 150))) ∧
      (r = inf ∨ Below u n (mid r) (2 ^ 150) ∨
        (r % 2 = 0 ∧ ¬ Above u n (mid r) (2 ^ 150)))

/-- The value `rootn(x, n)` must return, for 32-bit words `x` and `r`. -/
def Correct (md : Mode) (x : Nat) (n : Int) (r : Nat) : Prop :=
  let s := x / 2 ^ 31
  let u := x % 2 ^ 31
  if u > inf then r % 2 ^ 31 > inf
  else if n = 0 ∨ (s = 1 ∧ u ≠ 0 ∧ n % 2 = 0) then r % 2 ^ 31 > inf
  else if u = inf then r = if 0 < n then x else s * 2 ^ 31
  else if u = 0 then
    r = (if n % 2 = 0 then 0 else s * 2 ^ 31) + (if 0 < n then 0 else inf)
  else r / 2 ^ 31 = s ∧ Rounded (md.dir (s == 1)) u n (r % 2 ^ 31)

end Root
