import Root.Guard
import LargeDegree

/-! # The two shortcuts around one -/

namespace Root
set_option exponentiation.threshold 2000

variable {u w : Nat} {n : Int}

def AroundOne (u : Nat) (n : Int) : Prop :=
  Above u n (2 ^ 25 - 1) (2 ^ 25) ∧ Below u n (2 ^ 25 + 1) (2 ^ 25)

theorem nearGuard (hc : Close u n w)
    (h : 0x3feffffffc000000 < w ∧ w < 0x3ff0000002000000) : AroundOne u n := by
  constructor
  · apply hc.1.mono (two_pos _)
    exact Nat.le_trans (show _ ≤ dval 0x3feffffffc000000 * (2 ^ 42 - 1) * 2 ^ 25 by decide +kernel)
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (dval_le (by decide) (by omega))))
  · apply hc.2.mono (two_pos _)
    exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (dval_le (by omega) (Nat.le_of_lt h.2)))) (by decide +kernel)

theorem amplification {a b k j : Nat} (h : a ≤ b) (hp : 0 < a)
    (h0 : 2 ^ 149 * a ^ k < b ^ k) (hj : k ≤ j) : 2 ^ 149 * a ^ j < b ^ j := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [Nat.pow_add, Nat.pow_add, ← Nat.mul_assoc]
  exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h0 (Nat.pow_pos hp))
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h _))

theorem nearLarge (hu : 0 < u) (hf : u < inf) (hn : 2 ^ 32 ≤ n.natAbs) : AroundOne u n := by
  have h0 := val_pos hu
  have h1 := val_inf hf
  have a : rhs u n ≤ 2 ^ 149 * lhs u n := by unfold lhs rhs; split <;> omega
  have b : lhs u n ≤ 2 ^ 149 * rhs u n := by unfold lhs rhs; split <;> omega
  have hp : 0 < lhs u n := by unfold lhs; split <;> omega
  constructor
  · have h := amplification (k := 2 ^ 32) (a := 2 ^ 25 - 1) (b := 2 ^ 25)
      (by decide) (by decide) RootLargeDegree.below_one hn
    rw [above_iff, Nat.mul_comm _ (rhs u n)]
    calc _ ≤ _ := Nat.mul_le_mul_right _ a
      _ = lhs u n * (2 ^ 149 * (2 ^ 25 - 1) ^ n.natAbs) := by ac_rfl
      _ < _ := Nat.mul_lt_mul_of_pos_left h hp
  · have h := amplification (k := 2 ^ 32) (a := 2 ^ 25) (b := 2 ^ 25 + 1)
      (by decide) (by decide) RootLargeDegree.above_one hn
    rw [below_iff]
    calc _ ≤ _ := Nat.mul_le_mul_right _ b
      _ = 2 ^ 149 * (2 ^ 25) ^ n.natAbs * rhs u n := by ac_rfl
      _ < _ := Nat.mul_lt_mul_of_pos_right h (rhs_pos h0)

theorem nearOne_correct (d : Dir) (hne : u ≠ 0x3f800000) (h : AroundOne u n) :
    Rounded d u n (nearOne d u n) ∧ nearOne d u n < inf := by
  have ha : Above u n (val 0x3f7fffff) (2 ^ 149) := h.1.mono pos149 (by decide +kernel)
  have hb : Below u n (val 0x3f800001) (2 ^ 149) := h.2.mono pos149 (by decide +kernel)
  have ht : Rounded .near u n 0x3f800000 :=
    ⟨by decide, .inr (.inl (h.1.mono pos150 (by decide +kernel))),
      .inr (.inl (h.2.mono pos150 (by decide +kernel)))⟩
  have eq : val 0x3f800000 = 2 ^ 149 := by decide
  unfold nearOne
  split
  · rename_i he
    have ht1 := Iff.of_eq he
    have hs : rhs u n < lhs u n := by
      unfold lhs rhs
      split
      · rename_i p
        rw [← eq]; exact val_lt (he.mpr p)
      · rw [← eq]; exact val_lt (by omega)
    have above : Above u n (val 0x3f800000) (2 ^ 149) := by
      rw [above_iff, eq, Nat.mul_comm]
      exact Nat.mul_lt_mul_of_pos_right hs (Nat.pow_pos pos149)
    cases d with
    | near => exact ⟨ht, by decide⟩
    | up => exact ⟨⟨by decide, by decide, above, .inr hb.not_above⟩, by decide⟩
    | down => exact ⟨⟨by decide, above.not_below, .inr hb⟩, by decide⟩
  · rename_i he
    have ht2 : ¬ (0x3f800000 < u ↔ 0 < n) := fun h => he (propext h)
    have hs : lhs u n < rhs u n := by
      unfold lhs rhs
      split
      · rw [← eq]; exact val_lt (by omega)
      · rw [← eq]; exact val_lt (by omega)
    have below : Below u n (val 0x3f800000) (2 ^ 149) := by
      rw [below_iff, eq, Nat.mul_comm _ (rhs u n)]
      exact Nat.mul_lt_mul_of_pos_right hs (Nat.pow_pos pos149)
    cases d with
    | near => exact ⟨ht, by decide⟩
    | up => exact ⟨⟨by decide, by decide, ha, .inr below.not_above⟩, by decide⟩
    | down => exact ⟨⟨by decide, ha.not_below, .inr below⟩, by decide⟩

end Root
