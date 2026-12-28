/- SPDX-License-Identifier: MIT
   Copyright (c) 2026 dIHlHIb
   Developed with AI assistance. -/
import Root.Float

/-! # Order facts about roots, words and boundaries -/

namespace Root

/-! ## Positions relative to fractions

For both signs of `n` a comparison has the form `lhs · q^|n|` against `p^|n| · rhs`. -/

def lhs (u : Nat) (n : Int) : Nat := if 0 < n then val u else 2 ^ 149
def rhs (u : Nat) (n : Int) : Nat := if 0 < n then 2 ^ 149 else val u

variable {u : Nat} {n : Int} {p q p' q' : Nat}

theorem below_iff : Below u n p q ↔ lhs u n * q ^ n.natAbs < p ^ n.natAbs * rhs u n := by
  unfold Below lhs rhs; split
  · exact Iff.rfl
  · rw [Nat.mul_comm (val u)]

theorem above_iff : Above u n p q ↔ p ^ n.natAbs * rhs u n < lhs u n * q ^ n.natAbs := by
  unfold Above lhs rhs; split
  · exact Iff.rfl
  · rw [Nat.mul_comm (val u)]

theorem cross {a b c d : Nat} (h : a * d ≤ c * b) (N : Nat) : a ^ N * d ^ N ≤ c ^ N * b ^ N := by
  rw [← Nat.mul_pow, ← Nat.mul_pow]; exact Nat.pow_le_pow_left h N

theorem cross_lt {a b c d N : Nat} (hN : N ≠ 0) (h : a * d < c * b) :
    a ^ N * d ^ N < c ^ N * b ^ N := by
  rw [← Nat.mul_pow, ← Nat.mul_pow]; exact Nat.pow_lt_pow_left h hN

theorem Below.mono (h : Below u n p q) (hq' : 0 < q') (hle : p * q' ≤ p' * q) :
    Below u n p' q' := by
  rw [below_iff] at h ⊢
  have hp := cross hle n.natAbs
  have hQ := Nat.pow_pos (n := n.natAbs) hq'
  apply Nat.lt_of_mul_lt_mul_right (a := q ^ n.natAbs)
  calc _ = lhs u n * q ^ n.natAbs * q' ^ n.natAbs := by ac_rfl
    _ < p ^ n.natAbs * rhs u n * q' ^ n.natAbs := Nat.mul_lt_mul_of_pos_right h hQ
    _ = p ^ n.natAbs * q' ^ n.natAbs * rhs u n := by ac_rfl
    _ ≤ p' ^ n.natAbs * q ^ n.natAbs * rhs u n := Nat.mul_le_mul_right _ hp
    _ = _ := by ac_rfl

theorem Above.mono (h : Above u n p q) (hq' : 0 < q') (hle : p' * q ≤ p * q') :
    Above u n p' q' := by
  rw [above_iff] at h ⊢
  have hp := cross hle n.natAbs
  have hQ := Nat.pow_pos (n := n.natAbs) hq'
  apply Nat.lt_of_mul_lt_mul_right (a := q ^ n.natAbs)
  calc _ = p' ^ n.natAbs * q ^ n.natAbs * rhs u n := by ac_rfl
    _ ≤ p ^ n.natAbs * q' ^ n.natAbs * rhs u n := Nat.mul_le_mul_right _ hp
    _ = p ^ n.natAbs * rhs u n * q' ^ n.natAbs := by ac_rfl
    _ < lhs u n * q ^ n.natAbs * q' ^ n.natAbs := Nat.mul_lt_mul_of_pos_right h hQ
    _ = _ := by ac_rfl

theorem Below.not_above (h : Below u n p q) : ¬ Above u n p q := by
  rw [below_iff] at h; rw [above_iff]; omega

theorem Above.not_below (h : Above u n p q) : ¬ Below u n p q := by
  rw [above_iff] at h; rw [below_iff]; omega

theorem rhs_pos (hu : 0 < val u) : 0 < rhs u n := by
  unfold rhs; split
  · exact Nat.pow_pos (by decide)
  · exact hu

theorem above_of_lt (h : ¬ Below u n p q) (hu : 0 < val u) (hn : n ≠ 0)
    (hlt : p' * q < p * q') : Above u n p' q' := by
  rw [below_iff, Nat.not_lt] at h; rw [above_iff]
  have hp := cross_lt (N := n.natAbs) (by omega) hlt
  apply Nat.lt_of_mul_lt_mul_right (a := q ^ n.natAbs)
  calc _ = p' ^ n.natAbs * q ^ n.natAbs * rhs u n := by ac_rfl
    _ < p ^ n.natAbs * q' ^ n.natAbs * rhs u n := Nat.mul_lt_mul_of_pos_right hp (rhs_pos hu)
    _ = p ^ n.natAbs * rhs u n * q' ^ n.natAbs := by ac_rfl
    _ ≤ lhs u n * q ^ n.natAbs * q' ^ n.natAbs := Nat.mul_le_mul_right _ h
    _ = _ := by ac_rfl

theorem below_of_lt (h : ¬ Above u n p q) (hu : 0 < val u) (hn : n ≠ 0)
    (hlt : p * q' < p' * q) : Below u n p' q' := by
  rw [above_iff, Nat.not_lt] at h; rw [below_iff]
  have hp := cross_lt (N := n.natAbs) (by omega) hlt
  apply Nat.lt_of_mul_lt_mul_right (a := q ^ n.natAbs)
  calc _ = lhs u n * q ^ n.natAbs * q' ^ n.natAbs := by ac_rfl
    _ ≤ p ^ n.natAbs * rhs u n * q' ^ n.natAbs := Nat.mul_le_mul_right _ h
    _ = p ^ n.natAbs * q' ^ n.natAbs * rhs u n := by ac_rfl
    _ < p' ^ n.natAbs * q ^ n.natAbs * rhs u n := Nat.mul_lt_mul_of_pos_right hp (rhs_pos hu)
    _ = _ := by ac_rfl

/-! ## Words -/

/-- A word with `f` fraction bits as exponent field and fraction. -/
theorem word_step (f w : Nat) (hw : 2 ^ f ≤ w) :
    (2 ^ f + w % 2 ^ f) * 2 ^ (w / 2 ^ f - 1) <
      (2 ^ f + (w + 1) % 2 ^ f) * 2 ^ ((w + 1) / 2 ^ f - 1) := by
  have hf : 0 < 2 ^ f := Nat.pow_pos (by decide)
  have hd := Nat.div_add_mod w (2 ^ f)
  have hr := Nat.mod_lt w hf
  have hk : 1 ≤ w / 2 ^ f := (Nat.le_div_iff_mul_le hf).2 (by omega)
  by_cases h : w % 2 ^ f + 1 < 2 ^ f
  · have e1 : (w + 1) / 2 ^ f = w / 2 ^ f := by
      rw [show w + 1 = w % 2 ^ f + 1 + 2 ^ f * (w / 2 ^ f) by omega,
        Nat.add_mul_div_left _ _ hf, Nat.div_eq_of_lt h, Nat.zero_add]
    have e2 : (w + 1) % 2 ^ f = w % 2 ^ f + 1 := by
      rw [show w + 1 = w % 2 ^ f + 1 + 2 ^ f * (w / 2 ^ f) by omega,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h]
    rw [e1, e2]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos (by decide))
  · have e0 : w + 1 = 2 ^ f * (w / 2 ^ f + 1) := by rw [Nat.mul_add]; omega
    have e1 : (w + 1) / 2 ^ f = w / 2 ^ f + 1 := by rw [e0, Nat.mul_div_cancel_left _ hf]
    have e2 : (w + 1) % 2 ^ f = 0 := by rw [e0, Nat.mul_mod_right]
    rw [e1, e2, show w / 2 ^ f + 1 - 1 = w / 2 ^ f - 1 + 1 by omega, Nat.pow_succ]
    calc _ < 2 * 2 ^ f * 2 ^ (w / 2 ^ f - 1) :=
          Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos (by decide))
      _ = _ := by rw [Nat.add_zero]; ac_rfl

theorem dval_lt {v w : Nat} (hv : 2 ^ 52 ≤ v) (h : v < w) : dval v < dval w := by
  induction w with
  | zero => omega
  | succ w ih =>
    have hs := word_step 52 w (by omega)
    by_cases e : v = w
    · subst e; exact hs
    · exact Nat.lt_trans (ih (by omega)) hs

theorem dval_le {v w : Nat} (hv : 2 ^ 52 ≤ v) (h : v ≤ w) : dval v ≤ dval w := by
  by_cases e : v = w
  · subst e; exact Nat.le_refl _
  · exact Nat.le_of_lt (dval_lt hv (by omega))

/-- The binary64 word of a normal binary32 word. -/
def lift (u : Nat) : Nat := (u + 896 * 2 ^ 23) * 2 ^ 29

theorem pow_split (a b : Nat) (h : b ≤ a) : 2 ^ a = 2 ^ b * 2 ^ (a - b) := by
  rw [← Nat.pow_add]; congr 1; omega

theorem dval_lift {u : Nat} (h : 2 ^ 23 ≤ u) : dval (lift u) = val u * 2 ^ 925 := by
  have hd := Nat.div_add_mod u (2 ^ 23)
  have hk : 1 ≤ u / 2 ^ 23 := by omega
  have e1 : lift u / 2 ^ 52 = u / 2 ^ 23 + 896 := by unfold lift; omega
  have e2 : lift u % 2 ^ 52 = u % 2 ^ 23 * 2 ^ 29 := by unfold lift; omega
  unfold dval val
  rw [e1, e2, if_neg (by omega), show u / 2 ^ 23 + 896 - 1 = (u / 2 ^ 23 - 1) + 896 by omega,
    Nat.pow_add, show (2 : Nat) ^ 52 + u % 2 ^ 23 * 2 ^ 29 = (2 ^ 23 + u % 2 ^ 23) * 2 ^ 29 by omega,
    show (925 : Nat) = 29 + 896 from rfl, Nat.pow_add 2 29 896]
  exact Nat.mul_mul_mul_comm ..

theorem dval_mid {u : Nat} (h : 2 ^ 23 ≤ u) : dval (lift u + 2 ^ 28) = mid u * 2 ^ 924 := by
  have hd := Nat.div_add_mod u (2 ^ 23)
  have hk : 1 ≤ u / 2 ^ 23 := by omega
  have e1 : (lift u + 2 ^ 28) / 2 ^ 52 = u / 2 ^ 23 + 896 := by unfold lift; omega
  have e2 : (lift u + 2 ^ 28) % 2 ^ 52 = u % 2 ^ 23 * 2 ^ 29 + 2 ^ 28 := by unfold lift; omega
  have ev : val (u + 1) = (2 ^ 23 + u % 2 ^ 23 + 1) * 2 ^ (u / 2 ^ 23 - 1) := by
    unfold val
    rw [if_neg (by omega)]
    by_cases hc : u % 2 ^ 23 + 1 < 2 ^ 23
    · rw [show (u + 1) % 2 ^ 23 = u % 2 ^ 23 + 1 by omega, show (u + 1) / 2 ^ 23 = u / 2 ^ 23 by omega]
      rfl
    · rw [show (u + 1) % 2 ^ 23 = 0 by omega, show (u + 1) / 2 ^ 23 - 1 = u / 2 ^ 23 - 1 + 1 by omega,
        Nat.pow_add 2 (u / 2 ^ 23 - 1) 1, show 2 ^ 23 + u % 2 ^ 23 + 1 = 2 ^ 23 * 2 by omega,
        Nat.add_zero, Nat.mul_assoc, Nat.mul_comm 2, Nat.pow_one]
  have ev0 : val u = (2 ^ 23 + u % 2 ^ 23) * 2 ^ (u / 2 ^ 23 - 1) := by
    unfold val; rw [if_neg (by omega)]
  unfold mid
  rw [ev, ev0, ← Nat.add_mul]
  unfold dval
  rw [e1, e2, show u / 2 ^ 23 + 896 - 1 = (u / 2 ^ 23 - 1) + 896 by omega, Nat.pow_add,
    show (2 : Nat) ^ 52 + (u % 2 ^ 23 * 2 ^ 29 + 2 ^ 28) =
      (2 ^ 23 + u % 2 ^ 23 + (2 ^ 23 + u % 2 ^ 23 + 1)) * 2 ^ 28 by omega,
    show (924 : Nat) = 28 + 896 from rfl, Nat.pow_add 2 28 896]
  exact Nat.mul_mul_mul_comm ..

end Root
