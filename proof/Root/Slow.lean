import Root.Guard
import Root.Exact

/-! # The grid selected by the guard and the return from the comparison -/

namespace Root
set_option exponentiation.threshold 2000

variable {u w g : Nat} {n : Int}

theorem Gap.scale {p q c : Nat} (h : Gap u n p q) (hc : 0 < c) : Gap u n (p * c) (q * c) := by
  have hp := Nat.pow_pos (n := n.natAbs) hc
  simp only [Gap, below_iff, above_iff, Nat.mul_pow,
    ← Nat.mul_assoc (lhs u n), Nat.mul_right_comm _ (c ^ n.natAbs) (rhs u n),
    Nat.mul_right_comm _ (c ^ n.natAbs) (2 ^ 66 + 1),
    Nat.mul_right_comm _ (c ^ n.natAbs) (2 ^ 66), Nat.mul_lt_mul_right hp] at h ⊢
  exact h

/-- The scan need only cover ordinary floats and midpoints. -/
theorem gridGap (scan : ScanGap) (hu : 0 < u) (hf : u < inf) (hn : 2 ≤ n.natAbs)
    (hb : n.natAbs < 2 ^ 32) (h1 : 944 * 2 ^ 52 ≤ g) (h2 : g < 1102 * 2 ^ 52)
    (hg : g % 2 ^ 28 = 0) : Gap u n (dval g) (2 ^ 1074) := by
  let v := g / 2 ^ 29 - 896 * 2 ^ 23
  have hv : 2 ^ 23 ≤ v := by unfold v; omega
  have a := scan u n v hu hf hn hb hv (by unfold v inf; omega)
  have : g = lift v ∨ g = lift v + 2 ^ 28 := by unfold lift v; omega
  rcases this with e | e
  · rw [e, dval_lift hv, show 2 ^ 1074 = 2 ^ 149 * 2 ^ 925 by decide +kernel]
    exact a.1.scale (two_pos _)
  · rw [e, dval_mid hv, show 2 ^ 1074 = 2 ^ 150 * 2 ^ 924 by decide +kernel]
    exact a.2.scale (two_pos _)

theorem firstAttempt (fast : FastPathBound) (scan : ScanGap) : FirstAttempt := by
  intro md u n hu hf hne hn hb w _ _
  have r := close_range hu hf hn (fast md u n hu hf hne hn hb)
  change 945 * 2 ^ 52 ≤ w ∧ w < 1101 * 2 ^ 52 at r
  let g := (w + 2 ^ 27) / 2 ^ 28 * 2 ^ 28
  have h1 : 944 * 2 ^ 52 ≤ g := by unfold g; omega
  have h2 : g < 1102 * 2 ^ 52 := by unfold g; omega
  have hg : g % 2 ^ 28 = 0 := by unfold g; omega
  have hf' : u < 2 ^ 31 := by unfold inf at hf; omega
  by_cases h : Below u n (dval g) (2 ^ 1074) ∨ Above u n (dval g) (2 ^ 1074)
  · exact sideAt_of_gap (by omega) hu hf' (by omega) (by omega)
      (gridGap scan hu hf hn hb h1 h2 hg) h
  · exact ⟨0, sideAt_exact (by decide) (by omega) hu hf' (by omega) (by omega)
      (fun a => h (.inl a)) (fun a => h (.inr a))⟩

/-- The exact root cannot reach either adjacent grid point. Use an interior
point of each adjacent block to avoid a binade change at the selected grid. -/
theorem neighbors (hc : Close u n w) (h1 : 944 * 2 ^ 52 ≤ g) (hg : g % 2 ^ 28 = 0)
    (hl : g ≤ w + 2 ^ 27) (hh : w ≤ g + 2 ^ 27) :
    Above u n (dval (g - 2 ^ 28)) (2 ^ 1074) ∧ Below u n (dval (g + 2 ^ 28)) (2 ^ 1074) := by
  constructor
  · let a := g - 2 ^ 28
    have ha : a % 2 ^ 28 = 0 := by unfold a; omega
    have ha' : 2 ^ 52 ≤ a := by unfold a; omega
    have hm := margin_down (c := 8192) (c' := 0) ha ha' (by decide) (by decide)
    rw [Nat.add_zero] at hm
    change dval (g - 2 ^ 28) * 2 ^ 42 ≤ _ at hm
    apply above_of_margin hc.1
    exact Nat.le_trans hm (Nat.mul_le_mul_right _ (dval_le (by omega) (by unfold a; omega)))
  · have hm := margin_up (c := 2 ^ 27) (c' := 2 ^ 27 + 8192) hg (by omega) (by decide) (by decide)
    apply below_of_margin hc.2
    exact Nat.le_trans (Nat.mul_le_mul_right _ (dval_le (by omega) hh))
      (Nat.le_trans hm (Nat.mul_le_mul_right _ (dval_le (by omega) (by omega))))

theorem slowCast (d : Dir) (hu : 0 < u) (hf : u < inf) (hn : 2 ≤ n.natAbs)
    (hb : n.natAbs < 2 ^ 32) (hc : Close u n w)
    (eg : g = (w + 2 ^ 27) / 2 ^ 28 * 2 ^ 28) {s : Int}
    (hs : sideAt 128 (widen u) n g = some s) :
    Rounded d u n (toFloat d ((g : Int) + s).toNat) ∧ toFloat d ((g : Int) + s).toNat < inf := by
  have r := close_range hu hf hn hc
  have h1 : 944 * 2 ^ 52 ≤ g := by omega
  have h2 : g < 1102 * 2 ^ 52 := by omega
  have hg : g % 2 ^ 28 = 0 := by omega
  obtain ⟨ha, he⟩ := neighbors hc h1 hg (by omega) (by omega)
  have sideOK := sideAt_sound (by decide) (by omega) hu (by unfold inf at hf; omega)
    (by omega) (by omega) hs
  apply toFloat_rounded
  · unfold InRange lift inf
    rcases sideOK with ⟨e,_⟩ | ⟨e,_⟩ | ⟨e,_⟩ <;> constructor <;> omega
  intro k hk
  have hlt : k * 2 ^ 28 < g → Above u n (dval (k * 2 ^ 28)) (2 ^ 1074) :=
    fun _ => ha.down hk (by omega)
  have hgt : g < k * 2 ^ 28 → Below u n (dval (k * 2 ^ 28)) (2 ^ 1074) :=
    fun _ => he.up (by omega) (by omega)
  by_cases e : k * 2 ^ 28 = g
  · rw [e]
    rcases sideOK with ⟨es, h⟩ | ⟨es, h⟩ | ⟨es, h⟩
    · exact ⟨fun _ => by omega, fun _ => h, fun _ => by omega⟩
    · exact ⟨fun _ => h, fun _ => by omega, fun _ => by omega⟩
    · exact ⟨fun _ => by omega, fun _ => by omega, fun _ => h⟩
  · have b : -1 ≤ s ∧ s ≤ 1 := by rcases sideOK with ⟨es,_⟩ | ⟨es,_⟩ | ⟨es,_⟩ <;> omega
    exact ⟨fun _ => hgt (by omega), fun _ => hlt (by omega), fun _ => by omega⟩

end Root
