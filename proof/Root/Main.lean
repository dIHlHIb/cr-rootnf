/- SPDX-License-Identifier: MIT
   Copyright (c) 2026 dIHlHIb
   Developed with AI assistance. -/
import Root.Slow
import Root.ExactWord
import Root.Near

/-! # Correct rounding of `cr_rootnf` -/

namespace Root

set_option exponentiation.threshold 2000

variable {u x r : Nat} {n : Int} {P : Platform} {md : Mode}

theorem general_correct (fast : FastPathBound) (first : FirstAttempt) (md : Mode) (d : Dir)
    (hu : 0 < u) (hf : u < inf) (hne : u ≠ 0x3f800000) (hn : 2 ≤ n.natAbs)
    (hb : n.natAbs < 2 ^ 32) :
    ∃ r, general md d 1 u n = some r ∧ Rounded d u n r ∧ r < inf := by
  have hc := fast md u n hu hf hne hn hb
  have hd := first md u n hu hf hne hn hb
  unfold general
  generalize approx md u n = w at hc hd ⊢
  dsimp only at hd ⊢
  split
  · rename_i guard
    split
    · rename_i near
      exact ⟨_, rfl, nearOne_correct d hne (nearGuard hc near)⟩
    · rename_i far
      obtain ⟨s, hs⟩ := hd guard far
      rw [side, hs]
      exact ⟨_, rfl, slowCast d hu hf hn hb hc rfl hs⟩
  · rename_i outside
    have hr := close_range hu hf hn hc
    have hi : InRange w := by unfold InRange lift inf; omega
    exact ⟨_, rfl, toFloat_rounded d hi (sameCell_fast hc hr.1 (by omega) (by omega))⟩

theorem rounded_bound {d} (h : Rounded d u n r) : r ≤ inf := by
  cases d <;> simp only [Rounded] at h <;> omega

def Value (md : Mode) (x : Nat) (n : Int) (r : Nat) :=
  r < 2 ^ 32 ∧ Correct md x n r

theorem signed (hx : x < 2 ^ 32) (hu : 0 < x % 2 ^ 31) (hf : x % 2 ^ 31 < inf)
    (ok : ¬(n = 0 ∨ (x / 2 ^ 31 = 1 ∧ x % 2 ^ 31 ≠ 0 ∧ n % 2 = 0)))
    (h : Rounded (md.dir (x / 2 ^ 31 == 1)) (x % 2 ^ 31) n r) :
    Value md x n (x / 2 ^ 31 * 2 ^ 31 + r) := by
  have hr := rounded_bound h
  have hs : inf = 0x7f800000 := rfl
  refine ⟨by omega, ?_⟩
  simp only [Correct, if_neg (show ¬ x % 2 ^ 31 > inf by omega), if_neg ok,
    if_neg (show x % 2 ^ 31 ≠ inf by omega), if_neg (show x % 2 ^ 31 ≠ 0 by omega)]
  rw [show (x / 2 ^ 31 * 2 ^ 31 + r) % 2 ^ 31 = r by omega]
  exact ⟨by omega, h⟩

theorem identity_value (d : Dir) (hu : 0 < u) (hf : u < inf) (hn : n ≠ 0)
    (h : n = 1 ∨ u = 0x3f800000) : Rounded d u n u := by
  apply rounded_exact d hu hn hu hf
  all_goals
    rcases h with rfl | rfl
    · simp [Below, Above]
    · simp only [Below, Above, show val 0x3f800000 = 2 ^ 149 by decide]
      split <;> simp [Nat.mul_comm]

theorem exact_value (d : Dir) (hu : 0 < u) (hf : u < inf) (hn : 2 ≤ n.natAbs)
    (h : (if (split u).2 = 0 ∨ (3 ≤ n ∧ n ≤ 15) then exactWord (split u).2 (split u).1 n
           else 0) ≠ 0) :
    Rounded d u n (if (split u).2 = 0 ∨ (3 ≤ n ∧ n ≤ 15) then exactWord (split u).2 (split u).1 n
           else 0) := by
  split at h
  · rename_i hg
    rw [if_pos hg]
    obtain ⟨a,b,c,e⟩ := exactWord_sound hu hf hn h
    exact rounded_exact d hu (by omega) (by omega) (by omega) c e
  · exact absurd rfl h

private theorem branch {c : Prop} [Decidable c] {a b : Nat}
    (hy : c → Value md x n a) (hn : ¬ c → Value md x n b) :
    Value md x n (if c then a else b) := by
  by_cases h : c
  · rw [if_pos h]; exact hy h
  · rw [if_neg h]; exact hn h

theorem root_value (platform : PlatformOK P) (fast : FastPathBound) (first : FirstAttempt)
    (md : Mode) (hx : x < 2 ^ 32) (n : Int) : Value md x n (crRootnf P 1 md x n) := by
  have hi : inf = 0x7f800000 := rfl
  have hnan : nan = 0x7fc00000 := rfl
  unfold crRootnf
  dsimp only
  apply branch <;> intro
  · rename_i invalid
    refine ⟨by omega, ?_⟩
    unfold Correct; dsimp only
    split
    · omega
    · rw [if_pos (by omega)]; omega
  rename_i valid
  apply branch <;> intro
  · rename_i h
    refine ⟨Nat.or_lt_two_pow hx (by decide), ?_⟩
    simp only [Correct, if_pos h, Nat.or_mod_two_pow]
    exact Nat.lt_of_lt_of_le h Nat.left_le_or
  rename_i finite
  have ok : ¬(n = 0 ∨ (x / 2 ^ 31 = 1 ∧ x % 2 ^ 31 ≠ 0 ∧ n % 2 = 0)) := by omega
  apply branch <;> intro
  · rename_i h
    refine ⟨by split <;> omega, ?_⟩
    simp only [Correct, if_neg finite, if_neg ok, if_pos h]
  rename_i ordinary
  apply branch <;> intro
  · rename_i zero
    refine ⟨by (repeat' split) <;> omega, ?_⟩
    simp only [Correct, if_neg finite, if_neg ok, if_neg ordinary, if_pos zero]
    (repeat' split) <;> omega
  rename_i nonzero
  have hu : 0 < x % 2 ^ 31 := by omega
  have hf : x % 2 ^ 31 < inf := by omega
  apply branch <;> intro
  · rename_i trivialCase
    have eq := signed (md := md) hx hu hf ok (identity_value _ hu hf (by omega) trivialCase)
    rwa [show x / 2 ^ 31 * 2 ^ 31 + x % 2 ^ 31 = x by omega] at eq
  rename_i nt
  apply branch <;> intro
  · rename_i reci
    subst n
    exact signed hx hu hf ok (platform.inv _ _ hu hf)
  rename_i noinv
  apply branch <;> intro
  · rename_i sq
    subst n
    have eq := signed (md := md) hx hu hf ok (platform.sqrt _ _ hu hf)
    rwa [show x / 2 ^ 31 * 2 ^ 31 = 0 by omega, Nat.zero_add] at eq
  have hne : x % 2 ^ 31 ≠ 0x3f800000 := by omega
  have hn : 2 ≤ n.natAbs := by omega
  apply branch <;> intro
  · exact signed hx hu hf ok (nearOne_correct _ hne (nearLarge hu hf (by omega))).1
  apply branch <;> intro
  · rename_i found
    exact signed hx hu hf ok (exact_value _ hu hf hn found)
  obtain ⟨r, eq, hr, _⟩ := general_correct fast first md (md.dir (x / 2 ^ 31 == 1))
    hu hf hne hn (by omega)
  rw [eq]
  exact signed hx hu hf ok hr

/-- Every input word and signed 64-bit degree, all four modes. -/
theorem crRootnf_correct (platform : PlatformOK P) (fast : FastPathBound) (scan : ScanGap) :
    RootClaim P :=
  let first := firstAttempt fast scan
  ⟨fun md _ n hx _ _ => root_value platform fast first md hx n, first⟩

#print axioms crRootnf_correct
end Root
