/- SPDX-License-Identifier: MIT
   Copyright (c) 2026 dIHlHIb
   Developed with AI assistance. -/
import Root.Claim

/-! # Correct rounding of `cr_rootnf` -/

namespace Root

set_option exponentiation.threshold 2000

/-! ## Bounds on values -/

theorem val_lt_succ (u : Nat) : val u < val (u + 1) := by
  by_cases h : 2 ^ 23 ≤ u
  · have := word_step 23 u h
    unfold val; rw [if_neg (by omega), if_neg (by omega)]; exact this
  · by_cases h2 : u + 1 < 2 ^ 23
    · unfold val; rw [if_pos (by omega), if_pos h2]; omega
    · have : u = 2 ^ 23 - 1 := by omega
      subst this; decide

theorem val_lt {v w : Nat} (h : v < w) : val v < val w := by
  induction w with
  | zero => omega
  | succ w ih =>
    by_cases e : v = w
    · subst e; exact val_lt_succ _
    · exact Nat.lt_trans (ih (by omega)) (val_lt_succ _)

theorem val_pos {u : Nat} (h : 0 < u) : 0 < val u :=
  Nat.lt_of_le_of_lt (Nat.zero_le _) (val_lt h)

theorem val_inf {u : Nat} (h : u < inf) : val u < 2 ^ 277 := by
  have := val_lt h
  rwa [show val inf = 2 ^ 277 by decide] at this

variable {u w r : Nat} {n : Int}

/-- An exactly representable root is its own rounding. -/
theorem rounded_exact (d : Dir) (hu : 0 < u) (hn : n ≠ 0) (h0 : 0 < r) (hr : r < inf)
    (hb : ¬ Below u n (val r) (2 ^ 149)) (ha : ¬ Above u n (val r) (2 ^ 149)) : Rounded d u n r := by
  have hv := val_pos hu
  have l1 := val_lt (show r - 1 < r by omega)
  have l2 := val_lt_succ r
  have e : mid (r - 1) = val (r - 1) + val r := by unfold mid; rw [Nat.sub_add_cancel h0]
  cases d with
  | down => exact ⟨hr, hb, .inr (below_of_lt ha hv hn (Nat.mul_lt_mul_of_pos_right l2 pos149))⟩
  | up => exact ⟨h0, by omega, above_of_lt hb hv hn (Nat.mul_lt_mul_of_pos_right l1 pos149), .inr ha⟩
  | near =>
    refine ⟨by omega, .inr (.inl (above_of_lt hb hv hn ?_)), .inr (.inl (below_of_lt ha hv hn ?_))⟩
    · rw [e, show 2 ^ 150 = 2 * 2 ^ 149 by decide, ← Nat.mul_assoc]
      exact Nat.mul_lt_mul_of_pos_right (by omega) pos149
    · unfold mid
      rw [show 2 ^ 150 = 2 * 2 ^ 149 by decide, ← Nat.mul_assoc]
      exact Nat.mul_lt_mul_of_pos_right (by omega) pos149

/-- For `|n| ≥ 2` the root lies between `2^-76` and `2^76`. -/
theorem root_range (hu : 0 < u) (hf : u < inf) (hn : 2 ≤ n.natAbs) :
    Above u n 1 (2 ^ 76) ∧ Below u n (2 ^ 76) 1 := by
  have h1 := val_pos hu
  have h2 := val_inf hf
  have hp : 2 ^ 152 ≤ (2 ^ 76) ^ n.natAbs := by
    rw [← Nat.pow_mul]; exact Nat.pow_le_pow_right (by decide) (by omega)
  rw [above_iff, below_iff, Nat.one_pow, Nat.one_mul, Nat.mul_one]
  have a1 : rhs u n < lhs u n * 2 ^ 152 := by unfold lhs rhs; split <;> omega
  have a2 : lhs u n < 2 ^ 152 * rhs u n := by unfold lhs rhs; split <;> omega
  exact ⟨Nat.lt_of_lt_of_le a1 (Nat.mul_le_mul_left _ hp),
    Nat.lt_of_lt_of_le a2 (Nat.mul_le_mul_right _ hp)⟩

/-- A close word stays far from the ends of the binary32 range. -/
theorem close_range (hu : 0 < u) (hf : u < inf) (hn : 2 ≤ n.natAbs) (hc : Close u n w) :
    945 * 2 ^ 52 ≤ w ∧ w < 1101 * 2 ^ 52 := by
  obtain ⟨r1, r2⟩ := root_range hu hf hn
  constructor
  · apply Classical.byContradiction; intro h
    have hd : dval w ≤ 2 ^ 996 := by
      rw [show (2 : Nat) ^ 996 = dval (945 * 2 ^ 52) by decide +kernel]
      by_cases h2 : 2 ^ 52 ≤ w
      · exact dval_le h2 (by omega)
      · have e : dval w = 2 ^ 52 + w := by
          unfold dval; rw [Nat.mod_eq_of_lt (by omega), Nat.div_eq_of_lt (by omega)]; simp
        rw [e]
        exact Nat.le_trans (show 2 ^ 52 + w ≤ 2 ^ 53 by omega) (by decide +kernel)
    have := hc.2.mono (p' := 1) (q' := 2 ^ 76) (by decide) (by
      calc dval w * (2 ^ 42 + 1) * 2 ^ 76 ≤ 2 ^ 996 * (2 ^ 42 + 1) * 2 ^ 76 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hd)
        _ ≤ 1 * (2 ^ 1074 * 2 ^ 42) := by decide +kernel)
    exact this.not_above r1
  · apply Classical.byContradiction; intro h
    have hd : 2 ^ 1152 ≤ dval w := by
      rw [show (2 : Nat) ^ 1152 = dval (1101 * 2 ^ 52) by decide +kernel]
      exact dval_le (by decide) (by omega)
    have := hc.1.mono (p' := 2 ^ 76) (q' := 1) (by decide) (by
      calc 2 ^ 76 * (2 ^ 1074 * 2 ^ 42) ≤ 2 ^ 1152 * (2 ^ 42 - 1) * 1 := by decide +kernel
        _ ≤ dval w * (2 ^ 42 - 1) * 1 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hd))
    exact this.not_below r2

/-! ## Moving along a binade -/

/-- A word and its value, relative to the start of its block of `2^28` words. -/
theorem dval_block {g c : Nat} (hg : g % 2 ^ 28 = 0) (hc : c < 2 ^ 28) :
    dval (g + c) = (2 ^ 52 + g % 2 ^ 52 + c) * 2 ^ (g / 2 ^ 52 - 1) := by
  unfold dval
  rw [show (g + c) % 2 ^ 52 = g % 2 ^ 52 + c by omega, show (g + c) / 2 ^ 52 = g / 2 ^ 52 by omega,
    Nat.add_assoc]

/-- Below the next boundary, with a relative margin of `2^-42`. -/
theorem margin_up {g c c' : Nat} (hg : g % 2 ^ 28 = 0) (h : 2 ^ 52 ≤ g) (hc : c + 8192 ≤ c')
    (hc' : c' < 2 ^ 28) : dval (g + c) * (2 ^ 42 + 1) ≤ dval (g + c') * 2 ^ 42 := by
  rw [dval_block hg (by omega), dval_block hg hc', Nat.mul_right_comm, Nat.mul_right_comm _ _ (2 ^ 42)]
  exact Nat.mul_le_mul_right _ (by omega)

theorem margin_down {g c c' : Nat} (hg : g % 2 ^ 28 = 0) (h : 2 ^ 52 ≤ g) (hc : c' + 8192 ≤ c)
    (hc' : c < 2 ^ 28) : dval (g + c') * 2 ^ 42 ≤ dval (g + c) * (2 ^ 42 - 1) := by
  rw [dval_block hg (by omega), dval_block hg hc', Nat.mul_right_comm, Nat.mul_right_comm _ _ (2 ^ 42 - 1)]
  exact Nat.mul_le_mul_right _ (by omega)

theorem below_of_margin {v w : Nat} (hc : Below u n (dval w * (2 ^ 42 + 1)) (2 ^ 1074 * 2 ^ 42))
    (h : dval w * (2 ^ 42 + 1) ≤ dval v * 2 ^ 42) : Below u n (dval v) (2 ^ 1074) :=
  hc.mono pos1074 (by
    rw [Nat.mul_comm (2 ^ 1074), ← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ h)

theorem above_of_margin {v w : Nat} (hc : Above u n (dval w * (2 ^ 42 - 1)) (2 ^ 1074 * 2 ^ 42))
    (h : dval v * 2 ^ 42 ≤ dval w * (2 ^ 42 - 1)) : Above u n (dval v) (2 ^ 1074) :=
  hc.mono pos1074 (by
    rw [Nat.mul_comm (2 ^ 1074), ← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ h)

theorem Below.up {v w : Nat} (h : Below u n (dval v) (2 ^ 1074)) (hv : 2 ^ 52 ≤ v) (hw : v ≤ w) :
    Below u n (dval w) (2 ^ 1074) := h.mono pos1074 (Nat.mul_le_mul_right _ (dval_le hv hw))
theorem Above.down {v w : Nat} (h : Above u n (dval w) (2 ^ 1074)) (hv : 2 ^ 52 ≤ v) (hw : v ≤ w) :
    Above u n (dval v) (2 ^ 1074) := h.mono pos1074 (Nat.mul_le_mul_right _ (dval_le hv hw))

/-! ## The accepted fast result -/

theorem sameCell_fast (hc : Close u n w) (h1 : 945 * 2 ^ 52 ≤ w) (l1 : 8192 < w % 2 ^ 28)
    (l2 : w % 2 ^ 28 < 2 ^ 28 - 8192) : SameCell u n w := by
  intro k hk
  obtain ⟨g, c, hw, hg, hcl⟩ : ∃ g c, w = g + c ∧ g % 2 ^ 28 = 0 ∧ c = w % 2 ^ 28 :=
    ⟨w - w % 2 ^ 28, w % 2 ^ 28, by omega, by omega, rfl⟩
  refine ⟨fun h => ?_, fun h => ?_, fun h => by omega⟩
  · have m := margin_up (c := c) (c' := c + 8192) hg (by omega) (Nat.le_refl _) (by omega)
    rw [← hw] at m
    exact (below_of_margin hc.2 m).up (by omega) (by omega)
  · have m := margin_down (c := c) (c' := c - 8192) hg (by omega) (by omega) (by omega)
    rw [← hw] at m
    exact (above_of_margin hc.1 m).down hk (by omega)

end Root
