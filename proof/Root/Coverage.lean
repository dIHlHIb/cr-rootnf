import Root.Candidates
import Root.Main

/-! # Separate scanner completeness from verification of its inexact candidates -/

namespace Root
set_option exponentiation.threshold 2000

def listed (u : Nat) (n : Int) (g : Nat) : Prop :=
  ∃ b ∈ blocks, ∃ x, (u,n,g,x) ∈ b.rows

/-- Exact integer form of the outside coverage requirement. If the two operands
are unequal and their ratio (larger to smaller) is at most 1 + 2^-52, the
triple must be listed. The scan report gives a 2^-51 logarithmic cutoff. -/
def ScanCoverage : Prop :=
  ∀ u (n : Int) g, 0 < u → u < inf → 2 ≤ n.natAbs → n.natAbs < 2 ^ 32 →
    944 * 2 ^ 52 ≤ g → g < 1102 * 2 ^ 52 → g % 2 ^ 28 = 0 →
    let a := lhs u n * (2 ^ 1074) ^ n.natAbs
    let b := dval g ^ n.natAbs * rhs u n
    a ≠ b → max a b * 2 ^ 52 ≤ min a b * (2 ^ 52 + 1) → listed u n g

theorem listed_decided {u : Nat} {n : Int} {g : Nat} (hu : 0 < u) (hf : u < 2 ^ 31)
    (hl : listed u n g) :
    ∃ s, sideAt 128 (widen u) n g = some s := by
  obtain ⟨b, _, x, hm⟩ := hl
  have h := List.all_eq_true.mp b.checked _ hm
  simp only [stepOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨hx, ex⟩, dec⟩ := h
  obtain ⟨ew, hw, _⟩ := widen_spec hu hf
  have e : widen u = x := by
    have lt : ¬ widen u < x := fun l => Nat.ne_of_lt (dval_lt hw l) (ew.trans ex.symm)
    have gt : ¬ x < widen u := fun l => Nat.ne_of_lt (dval_lt hx l) (ex.trans ew.symm)
    omega
  rw [e]
  exact Option.isSome_iff_exists.mp dec

theorem unlistedGap {u : Nat} {n : Int} {g : Nat}
    (cover : ScanCoverage) (hu : 0 < u) (hf : u < inf) (hn : 2 ≤ n.natAbs)
    (hb : n.natAbs < 2 ^ 32) (h1 : 944 * 2 ^ 52 ≤ g) (h2 : g < 1102 * 2 ^ 52)
    (hg : g % 2 ^ 28 = 0) (hl : ¬ listed u n g) : Gap u n (dval g) (2 ^ 1074) := by
  have c := cover u n g hu hf hn hb h1 h2 hg
  simp only [Gap, below_iff, above_iff]
  constructor
  · intro h
    have e := fun h' => hl (c (Nat.ne_of_lt h) h')
    rw [Nat.max_eq_right (Nat.le_of_lt h), Nat.min_eq_left (Nat.le_of_lt h)] at e
    have := Nat.lt_of_not_ge e
    omega
  · intro h
    have e := fun h' => hl (c (Nat.ne_of_gt h) h')
    rw [Nat.max_eq_left (Nat.le_of_lt h), Nat.min_eq_right (Nat.le_of_lt h)] at e
    have := Nat.lt_of_not_ge e
    omega

theorem first_of_coverage (fast : FastPathBound) (cover : ScanCoverage) : FirstAttempt := by
  intro md u n hu hf hne hn hb w _ _
  have r := close_range hu hf hn (fast md u n hu hf hne hn hb)
  change 945 * 2 ^ 52 ≤ w ∧ w < 1101 * 2 ^ 52 at r
  let g := (w + 2 ^ 27) / 2 ^ 28 * 2 ^ 28
  have h1 : 944 * 2 ^ 52 ≤ g := by unfold g; omega
  have h2 : g < 1102 * 2 ^ 52 := by unfold g; omega
  have hg : g % 2 ^ 28 = 0 := by unfold g; omega
  have hf' : u < 2 ^ 31 := by unfold inf at hf; omega
  by_cases listedHere : listed u n g
  · exact listed_decided hu hf' listedHere
  by_cases h : Below u n (dval g) (2 ^ 1074) ∨ Above u n (dval g) (2 ^ 1074)
  · exact sideAt_of_gap (by omega) hu hf' (by omega) (by omega)
      (unlistedGap cover hu hf hn hb h1 h2 hg listedHere) h
  · exact ⟨0, sideAt_exact (by decide) (by omega) hu hf' (by omega) (by omega)
      (fun a => h (.inl a)) (fun a => h (.inr a))⟩

/-- No gap assumption on the listed triples or on exact equalities. -/
theorem crRootnf_of_coverage {P : Platform} (platform : PlatformOK P)
    (fast : FastPathBound) (cover : ScanCoverage) : RootClaim P :=
  let first := first_of_coverage fast cover
  ⟨fun md _ n hx _ _ => root_value platform fast first md hx n, first⟩

#print axioms crRootnf_of_coverage
end Root
