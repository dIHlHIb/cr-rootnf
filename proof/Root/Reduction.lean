import Root.ExactWord

/-! # Error per operation and range reduction in the binary64 model -/

namespace Root

/-- A rounding to 53 significant bits. Error is measured in units of the
input exponent, so this is a relative bound also when the exponent changes. -/
def Rounded53 (z e : Int) (x : Dbl) : Prop :=
  x.m.natAbs ≤ 2^53 ∧ ∃ k : Nat, x.e = e + k ∧
    (x.m * ((2^k : Nat) : Int) - z).natAbs * 2^52 ≤ z.natAbs

theorem round_bound (md : Mode) (z e : Int) : Rounded53 z e (rnd md z e) := by
  let k := z.natAbs.log2 + 1 - 53
  have hhi := Nat.lt_log2_self (n := z.natAbs)
  by_cases hk : k = 0
  · have h : z.natAbs < 2^53 :=
      Nat.lt_of_lt_of_le hhi (Nat.pow_le_pow_right (by decide) (by unfold k at hk; omega))
    unfold rnd
    rw [if_pos hk]
    exact ⟨Nat.le_of_lt h,0,by simp,by simp⟩
  have hn : z.natAbs ≠ 0 := by intro h; simp [k,h] at hk
  have hlow := Nat.log2_self_le hn
  have ek : z.natAbs.log2 = k+52 := by unfold k at *; omega
  have ek' : z.natAbs.log2+1 = 53+k := by omega
  rw [ek, Nat.pow_add] at hlow
  rw [ek', Nat.pow_add] at hhi
  let d := 2^k
  have hd : 0 < d := Nat.pow_pos (by decide)
  have ql : z.natAbs / d < 2^53 := (Nat.div_lt_iff_lt_mul hd).mpr hhi
  let bump := if roundUp md (decide (z < 0)) (z.natAbs / d) (z.natAbs % d) k then 1 else 0
  let q := z.natAbs / d + bump
  have b : bump = 0 ∨ bump = 1 := by unfold bump; split <;> simp
  have qb : q ≤ 2^53 := by unfold q; omega
  have eq : q*d = d*(z.natAbs/d) + bump*d := by unfold q; rw [Nat.add_mul, Nat.mul_comm _ d]
  have qd : q*d ≤ z.natAbs+d ∧ z.natAbs ≤ q*d+d := by
    have := Nat.mod_add_div z.natAbs d
    have := Nat.mod_lt z.natAbs hd
    rcases b with b|b <;> rw [b] at eq <;> simp only [Nat.zero_mul,Nat.one_mul] at eq <;> omega
  unfold rnd
  rw [if_neg hk]
  change Rounded53 z e ⟨if z < 0 then -(q : Int) else q, e+k⟩
  refine ⟨?_, k, rfl, Nat.le_trans (Nat.mul_le_mul_right _ ?_) hlow⟩
  · simp only; split <;> simp [qb]
  · change ((if z < 0 then -(q : Int) else q) * (d : Int) - z).natAbs ≤ d
    split
    · rw [Int.neg_mul, ← Int.natCast_mul]; omega
    · rw [← Int.natCast_mul]; omega

theorem rnd_small (md : Mode) {z e : Int} (h : z.natAbs < 2^53) :
    rnd md z e = ⟨z,e⟩ := by
  have hl : z.natAbs.log2 < 53 := by
    by_cases h0 : z.natAbs = 0
    · simp [h0]
    · exact (Nat.log2_lt h0).mpr h
  unfold rnd
  rw [if_pos (by omega)]

/-- The residual in each cell has a single denominator that is a power of two. -/
def logDen (b : Dbl) : Int := 2^(23-b.e).toNat
def logNum (b : Dbl) (m : Nat) := ((2^23 + m : Nat) : Int)*b.m - logDen b

def logCell (i : Nat) : Bool :=
  let b := logInv.getD i default
  decide (-20 ≤ b.e ∧ b.e ≤ 0 ∧ 0 < b.m ∧ logDen b ≤ 2^43 ∧
    -3892*logDen b ≤ 1000000 * logNum b (i*2^16) ∧
    1000000 * logNum b (i*2^16 + 65535) ≤ 3892*logDen b)

theorem cells_checked : (List.range 128).all logCell = true := by decide +kernel

theorem log_reduction (md : Mode) {m : Nat} (hm : m < 2^23) :
    let b := logInv.getD (m / 2^16) default
    let r := fma md ⟨((2^23 + m : Nat) : Int), -23⟩ b ⟨-1,0⟩
    r = ⟨logNum b m, -23+b.e⟩ ∧
    -3892*logDen b ≤ 1000000*r.m ∧ 1000000*r.m ≤ 3892*logDen b := by
  intro b r
  let i := m / 2^16
  have h := List.all_eq_true.mp cells_checked i (List.mem_range.mpr (by unfold i; omega))
  simp only [logCell, decide_eq_true_eq] at h
  obtain ⟨el,eh,bp,hd,lo,hi⟩ := h
  change -20 ≤ b.e at el
  change b.e ≤ 0 at eh
  change 0 < b.m at bp
  change logDen b ≤ 2^43 at hd
  change -3892*logDen b ≤ 1000000 * logNum b (i*2^16) at lo
  change 1000000 * logNum b (i*2^16+65535) ≤ 3892*logDen b at hi
  have mono : ∀ {a c}, a ≤ c → logNum b a ≤ logNum b c := by
    intro a c h
    unfold logNum
    have := Int.mul_le_mul_of_nonneg_right
      (show ((2^23 + a : Nat) : Int) ≤ ((2^23 + c : Nat) : Int) by omega) (Int.le_of_lt bp)
    omega
  have l := mono (show i*2^16 ≤ m by unfold i; omega)
  have u := mono (show m ≤ i*2^16+65535 by unfold i; omega)
  have small : (logNum b m).natAbs < 2^53 := by omega
  have e : r = ⟨logNum b m, -23+b.e⟩ := by
    have ee : min (-23+b.e) 0 = -23+b.e := Int.min_eq_left (by omega)
    have em : -23+b.e - (-23+b.e) = 0 := by omega
    unfold r fma
    simp only [addExact, ee, em, show 0 - (-23+b.e) = 23-b.e by omega, Int.toNat_zero,
      Int.pow_zero, Int.mul_one, Int.neg_mul, Int.one_mul]
    exact rnd_small md small
  rw [e]
  exact ⟨rfl,by simp only; omega,by simp only; omega⟩

#print axioms round_bound
#print axioms log_reduction
end Root
