import Root.Reduction

/-! # Exact reduction to the small exponential argument -/

namespace Root

def Exact53 (z e : Int) (x : Dbl) : Prop :=
  ∃ k : Nat, x.e = e + k ∧ x.m * ((2^k : Nat) : Int) = z

theorem exact53 (md : Mode) {z : Int} (e : Int) (h : z.natAbs ≤ 2^53) :
    Exact53 z e (rnd md z e) := by
  by_cases he : z.natAbs = 2^53
  · have hk : z.natAbs.log2 + 1 - 53 = 1 := by rw [he, Nat.log2_two_pow]
    unfold rnd
    dsimp only
    rw [hk, he]
    have up : ∀ b, roundUp md b (2^53 / 2^1) (2^53 % 2^1) 1 = false := by
      intro b; cases md <;> cases b <;> decide
    simp only [show ¬(1:Nat) = 0 by decide, if_neg, up, Bool.false_eq_true, Nat.add_zero]
    refine ⟨1, rfl, ?_⟩
    change (if z < 0 then (-4503599627370496 : Int) else 4503599627370496) * 2 = z
    split <;> omega
  · rw [rnd_small md (by omega)]
    exact ⟨0,by simp,by simp⟩

def nearest (z d : Int) : Int :=
  let q := z/d
  let r := z%d
  if d < 2*r ∨ (d = 2*r ∧ q%2 = 1) then q+1 else q

theorem nearest_error (z d : Int) (hd : 0 < d) :
    let r := z - nearest z d*d
    2*r.natAbs ≤ d.natAbs ∧ r.natAbs ≤ z.natAbs := by
  intro r
  have h0 := Int.emod_nonneg z (by omega : d ≠ 0)
  have h1 := Int.emod_lt_of_pos z hd
  have h2 := Int.ediv_add_emod z d
  have hr : 2*r.natAbs ≤ d.natAbs := by
    unfold r nearest
    dsimp only
    split
    · rw [Int.add_mul, Int.one_mul, Int.mul_comm (z/d)]
      omega
    · rw [Int.mul_comm (z/d)]
      omega
  refine ⟨hr, ?_⟩
  by_cases e : nearest z d = 0
  · simp [r,e]
  have h3 : d.natAbs ≤ (nearest z d*d).natAbs := by
    rw [Int.natAbs_mul]
    exact Nat.le_mul_of_pos_left _ (by omega)
  have h4 := Int.natAbs_sub_le z r
  rw [show z-r = nearest z d*d by unfold r; omega] at h4
  omega

def reducedArg (t : Dbl) : Dbl :=
  let k := roundEven ⟨t.m, t.e + 6⟩
  addExact ⟨k * (-1), 0 + (-6)⟩ t

def ExpReduction (md : Mode) (t : Dbl) : Prop :=
  let k := roundEven ⟨t.m, t.e + 6⟩
  let a := reducedArg t
  Exact53 a.m a.e (fma md ⟨k, 0⟩ ⟨-1, -6⟩ t) ∧
    a.e ≤ -6 ∧ 128*a.m.natAbs ≤ 2^(-a.e).toNat

theorem exp_reduction (md : Mode) (t : Dbl) (ht : t.m.natAbs ≤ 2^53) : ExpReduction md t := by
  have h : (reducedArg t).m.natAbs ≤ 2^53 ∧ (reducedArg t).e ≤ -6 ∧
      128*(reducedArg t).m.natAbs ≤ 2^(-(reducedArg t).e).toNat := by
    by_cases he : 0 ≤ t.e+6
    · simp only [reducedArg, roundEven, if_pos he, addExact, Int.zero_add,
        Int.min_eq_left (show -6 ≤ t.e by omega), show (-6:Int)-(-6) = 0 by decide,
        show t.e - (-6) = t.e+6 by omega, Int.toNat_zero, Int.pow_zero, Int.mul_one,
        Int.mul_neg]
      simp; omega
    · let d := (2:Int)^(-(t.e+6)).toNat
      let r := t.m - nearest t.m d*d
      have hr := nearest_error t.m d (Int.pow_pos (by decide))
      change 2*r.natAbs ≤ d.natAbs ∧ r.natAbs ≤ t.m.natAbs at hr
      have e : reducedArg t = ⟨r,t.e⟩ := by
        simp only [reducedArg, roundEven, if_neg he, addExact, Int.zero_add,
          Int.min_eq_right (show t.e ≤ -6 by omega), show t.e - t.e = 0 by omega,
          show (-6:Int) - t.e = -(t.e+6) by omega, Int.toNat_zero, Int.pow_zero, Int.mul_one,
          Int.mul_neg, Int.neg_mul, Int.add_comm _ t.m]
        rfl
      rw [e]
      have dp : d.natAbs = 2^(-(t.e+6)).toNat := by
        have aux : d = ((2^(-(t.e+6)).toNat : Nat) : Int) := (Int.natCast_pow 2 _).symm
        rw [aux]; rfl
      have q : (-t.e).toNat = (-(t.e+6)).toNat+6 := by omega
      simp only
      rw [q, Nat.pow_add]
      omega
  exact ⟨exact53 md _ h.1, h.2⟩

theorem actual_exp_reduction (md : Mode) (m : Nat) (e n : Int) :
    ExpReduction md (approxLog md m e n) := by
  apply exp_reduction
  unfold approxLog mul
  exact (round_bound md _ _).1

#print axioms actual_exp_reduction
end Root
