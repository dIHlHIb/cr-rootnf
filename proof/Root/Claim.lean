/- SPDX-License-Identifier: MIT
   Copyright (c) 2026 dIHlHIb
   Developed with AI assistance. -/
import Root.Decide

/-! # Correct rounding of `cr_rootnf` -/

namespace Root

set_option exponentiation.threshold 2000

/-! ## The two numerical hypotheses -/

/-- The word `w` approximates the root with relative error below `2^-42`. -/
def Close (u : Nat) (n : Int) (w : Nat) : Prop :=
  Above u n (dval w * (2 ^ 42 - 1)) (2 ^ 1074 * 2 ^ 42) ∧
  Below u n (dval w * (2 ^ 42 + 1)) (2 ^ 1074 * 2 ^ 42)

/-- **Hypothesis 1, not proved in Lean.** The error bound of the binary64 approximation
derived in `proof/fast-path.md`. `approx` is a concrete function, so this is a closed
mathematical statement. -/
def FastPathBound : Prop := ∀ md u (n : Int), 0 < u → u < inf → u ≠ 0x3f800000 →
  2 ≤ n.natAbs → n.natAbs < 2 ^ 32 → Close u n (approx md u n)

/-- **Hypothesis 2, not proved in Lean.** The outcome of the search described in
`worstcases/SCAN.md`: `|log2 x - n log2 g| > 2^-65` unless it is zero, for every normal
float and every midpoint `g`. -/
def ScanGap : Prop := ∀ u (n : Int) v, 0 < u → u < inf → 2 ≤ n.natAbs → n.natAbs < 2 ^ 32 →
  2 ^ 23 ≤ v → v < inf → Gap u n (val v) (2 ^ 149) ∧ Gap u n (mid v) (2 ^ 150)

/-- Outside assumptions on correctly rounded hardware operations. -/
structure PlatformOK (P : Platform) : Prop where
  inv : ∀ d u, 0 < u → u < inf → Rounded d u (-1) (P.inv d u)
  sqrt : ∀ d u, 0 < u → u < inf → Rounded d u 2 (P.sqrt d u)

/-- Inputs of the last comparison, allowing even a skipped exact-root lookup. -/
def FirstAttempt : Prop := ∀ md u (n : Int), 0 < u → u < inf → u ≠ 0x3f800000 →
  2 ≤ n.natAbs → n.natAbs < 2 ^ 32 →
  let w := approx md u n
  (w % 2 ^ 28 ≤ 8192 ∨ 2 ^ 28 - 8192 ≤ w % 2 ^ 28) →
  ¬ (0x3feffffffc000000 < w ∧ w < 0x3ff0000002000000) →
  ∃ s, sideAt 128 (widen u) n ((w + 2 ^ 27) / 2 ^ 28 * 2 ^ 28) = some s

/-- Main value and comparison claim. One attempt is allowed. The specification in
`Spec.lean` includes invalid inputs, signed zeros, infinities and NaNs. -/
def RootClaim (P : Platform) : Prop :=
  (∀ md x (n : Int), x < 2 ^ 32 → -(2 ^ 63) ≤ n → n < 2 ^ 63 →
    let r := crRootnf P 1 md x n
    r < 2 ^ 32 ∧ Correct md x n r) ∧ FirstAttempt

end Root
