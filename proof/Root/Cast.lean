/- SPDX-License-Identifier: MIT
   Copyright (c) 2026 dIHlHIb
   Developed with AI assistance. -/
import Root.Cuts

/-! # Conversion to binary32 returns the correctly rounded root -/

namespace Root

set_option exponentiation.threshold 2000

/-- The binary64 word `w` lies on the same side as the root of every float and every
midpoint, that is of every word divisible by `2^28`. -/
def SameCell (u : Nat) (n : Int) (w : Nat) : Prop :=
  ∀ k, 2 ^ 52 ≤ k * 2 ^ 28 →
    (w < k * 2 ^ 28 → Below u n (dval (k * 2 ^ 28)) (2 ^ 1074)) ∧
    (k * 2 ^ 28 < w → Above u n (dval (k * 2 ^ 28)) (2 ^ 1074)) ∧
    (w = k * 2 ^ 28 → ¬ Below u n (dval (k * 2 ^ 28)) (2 ^ 1074) ∧
      ¬ Above u n (dval (k * 2 ^ 28)) (2 ^ 1074))

variable {u : Nat} {n : Int} {v w : Nat}

theorem scale_val {v : Nat} (h : 2 ^ 23 ≤ v) : dval (lift v) * 2 ^ 149 = val v * 2 ^ 1074 := by
  rw [dval_lift h, Nat.mul_assoc, ← Nat.pow_add]

theorem scale_mid {v : Nat} (h : 2 ^ 23 ≤ v) :
    dval (lift v + 2 ^ 28) * 2 ^ 150 = mid v * 2 ^ 1074 := by
  rw [dval_mid h, Nat.mul_assoc, ← Nat.pow_add]

theorem pos149 : 0 < 2 ^ 149 := Nat.pow_pos (by decide)
theorem pos150 : 0 < 2 ^ 150 := Nat.pow_pos (by decide)
theorem pos1074 : 0 < 2 ^ 1074 := Nat.pow_pos (by decide)

theorem lift_eq (v : Nat) : lift v = (2 * (v + 896 * 2 ^ 23)) * 2 ^ 28 := by unfold lift; omega
theorem lift_mid_eq (v : Nat) :
    lift v + 2 ^ 28 = (2 * (v + 896 * 2 ^ 23) + 1) * 2 ^ 28 := by unfold lift; omega

theorem SameCell.val (h : SameCell u n w) (hv : 2 ^ 23 ≤ v) :
    (w < lift v → Below u n (val v) (2 ^ 149)) ∧ (lift v < w → Above u n (val v) (2 ^ 149)) ∧
    (w = lift v → ¬ Below u n (val v) (2 ^ 149) ∧ ¬ Above u n (val v) (2 ^ 149)) := by
  have hs := scale_val hv
  have hk := h (2 * (v + 896 * 2 ^ 23)) (by omega)
  rw [← lift_eq] at hk
  exact ⟨fun a => (hk.1 a).mono pos149 (Nat.le_of_eq hs),
    fun a => (hk.2.1 a).mono pos149 (Nat.le_of_eq hs.symm),
    fun a => ⟨fun b => (hk.2.2 a).1 (b.mono pos1074 (Nat.le_of_eq hs.symm)),
      fun b => (hk.2.2 a).2 (b.mono pos1074 (Nat.le_of_eq hs))⟩⟩

theorem SameCell.mid (h : SameCell u n w) (hv : 2 ^ 23 ≤ v) :
    (w < lift v + 2 ^ 28 → Below u n (mid v) (2 ^ 150)) ∧
    (lift v + 2 ^ 28 < w → Above u n (mid v) (2 ^ 150)) ∧
    (w = lift v + 2 ^ 28 → ¬ Below u n (mid v) (2 ^ 150) ∧ ¬ Above u n (mid v) (2 ^ 150)) := by
  have hs := scale_mid hv
  have hk := h (2 * (v + 896 * 2 ^ 23) + 1) (by omega)
  rw [← lift_mid_eq] at hk
  exact ⟨fun a => (hk.1 a).mono pos150 (Nat.le_of_eq hs),
    fun a => (hk.2.1 a).mono pos150 (Nat.le_of_eq hs.symm),
    fun a => ⟨fun b => (hk.2.2 a).1 (b.mono pos1074 (Nat.le_of_eq hs.symm)),
      fun b => (hk.2.2 a).2 (b.mono pos1074 (Nat.le_of_eq hs))⟩⟩

/-- Range of words whose float neighbours are normal and finite. -/
def InRange (w : Nat) : Prop := lift (2 ^ 23 + 1) ≤ w ∧ w < lift (inf - 2)

theorem toFloat_rounded (d : Dir) (hr : InRange w) (h : SameCell u n w) :
    Rounded d u n (toFloat d w) ∧ toFloat d w < inf := by
  obtain ⟨h1, h2⟩ := hr
  unfold lift at h1 h2
  unfold inf at h2
  obtain ⟨v, r, hw, hrl⟩ : ∃ v r, w = lift v + r ∧ r < 2 ^ 29 :=
    ⟨w / 2 ^ 29 - 896 * 2 ^ 23, w % 2 ^ 29, by unfold lift; omega, by omega⟩
  have hv : 2 ^ 23 + 1 ≤ v := by unfold lift at hw; omega
  have hv2 : v < inf - 2 := by unfold lift at hw; unfold inf; omega
  have eq1 : w / 2 ^ 29 = v + 896 * 2 ^ 23 := by unfold lift at hw; omega
  have eq2 : w % 2 ^ 29 = r := by unfold lift at hw; omega
  have hinf : inf = 0x7f800000 := rfl
  have l0 : lift (v - 1) + 2 ^ 29 = lift v := by unfold lift; omega
  have l1 : lift (v + 1) = lift v + 2 ^ 29 := by unfold lift; omega
  cases d with
  | down =>
    have e : toFloat .down w = v := by simp only [toFloat, eq1]; simp
    rw [e]
    refine ⟨⟨by omega, fun hb => ?_, .inr ((h.val (by omega)).1 (by omega))⟩, by omega⟩
    by_cases h0 : r = 0
    · exact ((h.val (v := v) (by omega)).2.2 (by omega)).1 hb
    · exact ((h.val (v := v) (by omega)).2.1 (by omega)).not_below hb
  | up =>
    by_cases h0 : r = 0
    · have e : toFloat .up w = v := by simp [toFloat, eq1, eq2, h0]
      rw [e]
      exact ⟨⟨by omega, by omega, (h.val (by omega)).2.1 (by omega),
        .inr ((h.val (by omega)).2.2 (by omega)).2⟩, by omega⟩
    · have e : toFloat .up w = v + 1 := by simp [toFloat, eq1, eq2, h0]
      rw [e]
      refine ⟨⟨by omega, by omega, ?_, .inr ?_⟩, by omega⟩
      · rw [Nat.add_sub_cancel]; exact (h.val (by omega)).2.1 (by omega)
      · exact ((h.val (v := v + 1) (by omega)).1 (by omega)).not_above
  | near =>
    have e : toFloat .near w = v + if (2 ^ 28 < r ∨ (r = 2 ^ 28 ∧ v % 2 = 1)) then 1 else 0 := by
      have hp : (v + 896 * 2 ^ 23) % 2 = v % 2 := by omega
      simp only [toFloat, eq1, eq2, hp, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
        beq_iff_eq]
      omega
    by_cases hc : 2 ^ 28 < r ∨ (r = 2 ^ 28 ∧ v % 2 = 1)
    · rw [e, if_pos hc]
      refine ⟨⟨by omega, .inr ?_, .inr (.inl ((h.mid (by omega)).1 (by omega)))⟩, by omega⟩
      rw [Nat.add_sub_cancel]
      rcases hc with hc | ⟨hc, hodd⟩
      · exact .inl ((h.mid (by omega)).2.1 (by omega))
      · exact .inr ⟨by omega, ((h.mid (by omega)).2.2 (by omega)).1⟩
    · rw [e, if_neg hc, Nat.add_zero]
      have a0 := (h.mid (v := v - 1) (by omega)).2.1 (by omega)
      refine ⟨⟨by omega, .inr (.inl a0), .inr ?_⟩, by omega⟩
      by_cases hm : r = 2 ^ 28
      · exact .inr ⟨by omega, ((h.mid (by omega)).2.2 (by omega)).2⟩
      · exact .inl ((h.mid (by omega)).1 (by omega))

end Root
