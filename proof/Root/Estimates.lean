import Root.Residual
import Root.Coverage

/-! # Composition of the remaining polynomial estimates

The intermediate reference A(t) may be taken to be 2^t on a very fine grid
with unit 2^-1074. No global transcendental function is required for the
composition. Each hypothesis is about just one half of the approximation. -/

namespace Root
set_option exponentiation.threshold 2000

def SmallT (t : Dbl) : Prop :=
  t.m.natAbs ≤ 2^53 ∧ t.m.natAbs * 2^t.e.toNat < 75 * 2^(-t.e).toNat

/-- Remaining log estimate after the exact table reduction. The reference
is within a factor 1 ± 2^-43 of the root, with error relative to A(t). -/
def LogEstimate (A : Dbl → Nat) : Prop :=
  ∀ md u (n : Int), 0 < u → u < inf → u ≠ 0x3f800000 →
  2 ≤ n.natAbs → n.natAbs < 2^32 →
  let e := (split u).1
  let m := (split u).2
  let b := logInv.getD (m / 2^16) default
  let r := fma md ⟨((2^23 + m : Nat) : Int), -23⟩ b ⟨-1,0⟩
  let t := approxLog md m e n
  (-149 ≤ e) → e ≤ 127 → m < 2^23 →
  r = ⟨logNum b m, -23+b.e⟩ →
  -3892*logDen b ≤ 1000000*r.m → 1000000*r.m ≤ 3892*logDen b →
  t.m.natAbs * 2^t.e.toNat < 75 * 2^(-t.e).toNat ∧
  Above u n (A t * (2^43-1)) (2^1074 * 2^43) ∧
  Below u n (A t * (2^43+1)) (2^1074 * 2^43)

/-- Remaining exponential estimate on the small argument after exact reduction.
The relative error here uses the computed magnitude as denominator. -/
def ExpEstimate (A : Dbl → Nat) : Prop :=
  ∀ md t, SmallT t → ExpReduction md t →
  let y := dval (approxExp md t)
  A t * 2^44 ≤ y * (2^44+1) ∧ y * (2^44-1) ≤ A t * 2^44

theorem compose_estimates {A : Dbl → Nat} (log : LogEstimate A) (exp : ExpEstimate A) :
    FastPathBound := by
  intro md u n hu hf hne hn hb
  obtain ⟨_,_,_,_,hm,el,eh⟩ := split_spec hu hf
  obtain ⟨e,l,r⟩ := log_reduction md hm
  obtain ⟨small,ha,hb'⟩ := log md u n hu hf hne hn hb el eh hm e l r
  let t := approxLog md (split u).2 (split u).1 n
  have ht : t.m.natAbs ≤ 2^53 := by
    unfold t approxLog mul
    exact (round_bound md _ _).1
  obtain ⟨x,y⟩ := exp md t ⟨ht,small⟩ (actual_exp_reduction md _ _ _)
  let w := approxExp md t
  change A t * 2^44 ≤ dval w * (2^44+1) at x
  change dval w * (2^44-1) ≤ A t * 2^44 at y
  change Above u n (A t * (2^43-1)) _ at ha
  change Below u n (A t * (2^43+1)) _ at hb'
  change Close u n w
  constructor
  · apply ha.mono (Nat.mul_pos pos1074 (two_pos _))
    rw [show 2^1074 * 2^43 = 2 * (2^1074 * 2^42) by decide +kernel, ← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  · apply hb'.mono (Nat.mul_pos pos1074 (two_pos _))
    rw [show 2^1074 * 2^43 = 2 * (2^1074 * 2^42) by decide +kernel,
      ← Nat.mul_assoc (dval w * (2^42+1))]
    exact Nat.mul_le_mul_right _ (by omega)

/-- The word model, using the two estimates and the coverage assumption. -/
theorem crRootnf_of_estimates {P : Platform} {A : Dbl → Nat}
    (platform : PlatformOK P) (log : LogEstimate A) (exp : ExpEstimate A)
    (cover : ScanCoverage) : RootClaim P :=
  crRootnf_of_coverage platform (compose_estimates log exp) cover

#print axioms crRootnf_of_estimates
end Root
