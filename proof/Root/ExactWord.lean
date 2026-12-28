/- SPDX-License-Identifier: MIT
   Copyright (c) 2026 dIHlHIb
   Developed with AI assistance. -/
import Root.Exact

/-! # `exact_word` returns exact roots -/

namespace Root

/-- A key `n · 2^24 + o` belongs to an odd number whose `n`th power is `o`. -/
def goodEntry (x : Nat × Nat) : Bool :=
  x.1 == 0 || (x.2 ^ (x.1 / 2 ^ 24) == x.1 % 2 ^ 24 && decide (x.2 < 256))

theorem table_ok : (rootKeys.toList.zip rootOdds.toList).all goodEntry = true := by decide +kernel

theorem some_of_getD {t : Array Nat} {i k : Nat} (h : t.getD i 0 = k) (h0 : k ≠ 0) :
    t.toList[i]? = some k := by
  rw [Array.getD_eq_getD_getElem?] at h
  rw [Array.getElem?_toList]
  cases e : t[i]? with
  | none => rw [e] at h; exact absurd h.symm h0
  | some x => rw [e] at h; exact congrArg some h

theorem table_entry {i k o : Nat} (hk : rootKeys.getD i 0 = k) (ho : rootOdds.getD i 0 = o)
    (h0 : k ≠ 0) (h1 : o ≠ 0) : o ^ (k / 2 ^ 24) = k % 2 ^ 24 ∧ o < 256 := by
  have hz : (rootKeys.toList.zip rootOdds.toList)[i]? = some (k, o) :=
    List.getElem?_zip_eq_some.2 ⟨some_of_getD hk h0, some_of_getD ho h1⟩
  have := List.all_eq_true.1 table_ok _ (List.mem_of_getElem? hz)
  simp only [goodEntry, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at this
  rcases this with h | h
  · exact absurd h h0
  · exact h

theorem findKey_succ (key fuel i : Nat) : findKey key (fuel + 1) i =
    if rootKeys.getD i 0 = key then rootOdds.getD i 0 else if rootKeys.getD i 0 = 0 then 0
    else findKey key fuel ((i + 1) % 512) := rfl

theorem findKey_sound {key : Nat} (hk : key ≠ 0) (fuel : Nat) : ∀ i, findKey key fuel i ≠ 0 →
    findKey key fuel i ^ (key / 2 ^ 24) = key % 2 ^ 24 ∧ findKey key fuel i < 256 := by
  induction fuel with
  | zero => intro i h; exact absurd rfl h
  | succ fuel ih =>
    intro i h
    rw [findKey_succ] at h ⊢
    by_cases h1 : rootKeys.getD i 0 = key
    · rw [if_pos h1] at h ⊢
      exact table_entry h1 rfl hk h
    · rw [if_neg h1] at h ⊢
      by_cases h2 : rootKeys.getD i 0 = 0
      · rw [if_pos h2] at h; exact absurd rfl h
      · rw [if_neg h2] at h ⊢; exact ih _ h

theorem ctz_spec (fuel : Nat) : ∀ a, 0 < a → a < 2 ^ fuel →
    ∃ o, o % 2 = 1 ∧ a = o * 2 ^ ctz fuel a ∧ a / 2 ^ ctz fuel a = o := by
  induction fuel with
  | zero => intro a h1 h2; simp at h2; omega
  | succ fuel ih =>
    intro a h1 h2
    unfold ctz
    by_cases h : a % 2 = 0
    · rw [if_pos h]
      obtain ⟨o, ho, e, _⟩ := ih (a / 2) (by omega) (by rw [Nat.pow_succ] at h2; omega)
      have e2 : a = o * 2 ^ (ctz fuel (a / 2) + 1) := by
        rw [Nat.pow_succ, ← Nat.mul_assoc, ← e]; omega
      exact ⟨o, ho, e2, by
        rw [Nat.div_eq_of_eq_mul_left (two_pos _) e2]⟩
    · rw [if_neg h]; exact ⟨a, by omega, by simp, by simp⟩

/-- `split` keeps the value: `val u · 2^s = (2^23 + mant) · 2^t` with `t - s = e + 126`. -/
theorem split_spec {u : Nat} (h0 : 0 < u) (h : u < inf) : ∃ s t : Nat,
    (t : Int) - s = (split u).1 + 126 ∧ val u * 2 ^ s = (2 ^ 23 + (split u).2) * 2 ^ t ∧
    (split u).2 < 2 ^ 23 ∧ -149 ≤ (split u).1 ∧ (split u).1 ≤ 127 := by
  have hinf : inf = 0x7f800000 := rfl
  by_cases hn : 2 ^ 23 ≤ u
  · rw [split_normal hn]
    refine ⟨0, u / 2 ^ 23 - 1, by simp only; omega, ?_, by simp only; omega, by simp only; omega,
      by simp only; omega⟩
    unfold val; rw [if_neg (by omega)]; simp
  · obtain ⟨s, h1, h23, hl, hh, e⟩ := split_sub h0 (by omega)
    rw [e]
    refine ⟨s, 0, by simp only; omega, ?_, by simp only; omega, by simp only; omega,
      by simp only; omega⟩
    have hv : val u = u := by unfold val; rw [if_pos (by omega)]
    simp only [hv, Nat.pow_zero, Nat.mul_one]; omega

theorem oddRoot_sound {o : Nat} {n : Int} (ho : o < 2 ^ 24) (h : oddRoot o n ≠ 0) :
    oddRoot o n < 256 ∧ (0 < n → oddRoot o n ^ n.natAbs = o) ∧ (n < 0 → oddRoot o n = 1 ∧ o = 1) := by
  unfold oddRoot at h ⊢
  by_cases o1 : o = 1
  · rw [if_pos o1]
    exact ⟨by decide, fun _ => by rw [Nat.one_pow, o1], fun _ => ⟨rfl, o1⟩⟩
  · rw [if_neg o1] at h ⊢
    by_cases hr : n < 3 ∨ 15 < n
    · rw [if_pos hr] at h; exact absurd rfl h
    · rw [if_neg hr] at h ⊢
      simp only at h ⊢
      generalize (n.toNat * 2 ^ 24 + o) * 2654435761 % 2 ^ 32 / 2 ^ 23 = i at h ⊢
      have e1 : (n.toNat * 2 ^ 24 + o) / 2 ^ 24 = n.natAbs := by omega
      have e2 : (n.toNat * 2 ^ 24 + o) % 2 ^ 24 = o := by omega
      have h0 : n.toNat * 2 ^ 24 + o ≠ 0 := by omega
      generalize n.toNat * 2 ^ 24 + o = key at *
      have := findKey_sound h0 512 i h
      rw [e1, e2] at this
      exact ⟨this.2, fun _ => this.1, fun hneg => by omega⟩

theorem exactWord_sound {u : Nat} {n : Int} (h0 : 0 < u) (h : u < inf) (hn : 2 ≤ n.natAbs)
    (hr : exactWord (split u).2 (split u).1 n ≠ 0) :
    2 ^ 23 + 1 ≤ exactWord (split u).2 (split u).1 n ∧ exactWord (split u).2 (split u).1 n < inf - 2 ∧
    ¬ Below u n (val (exactWord (split u).2 (split u).1 n)) (2 ^ 149) ∧
    ¬ Above u n (val (exactWord (split u).2 (split u).1 n)) (2 ^ 149) := by
  have hinf : inf = 0x7f800000 := rfl
  obtain ⟨s, t, hst, hval, hm, he1, he2⟩ := split_spec h0 h
  generalize (split u).1 = e at *
  generalize (split u).2 = m at *
  obtain ⟨o, ho, eo, ed⟩ := ctz_spec 24 (2 ^ 23 + m) (by omega) (by omega)
  generalize hz : ctz 24 (2 ^ 23 + m) = z at *
  have hval2 : val u * 2 ^ s = o * 2 ^ (t + z) := by
    rw [hval, eo, Nat.pow_add]; ac_rfl
  have hs : s ≤ t + z := by
    apply Classical.byContradiction; intro hc
    have e1 : 2 ^ s = 2 ^ (t + z) * 2 * 2 ^ (s - (t + z) - 1) := by
      rw [← Nat.pow_succ, ← Nat.pow_add]; congr 1; omega
    have e2 : 2 ^ (t + z) * (val u * 2 * 2 ^ (s - (t + z) - 1)) = 2 ^ (t + z) * o := by
      rw [Nat.mul_comm _ o, ← hval2, e1]; ac_rfl
    have e3 := Nat.eq_of_mul_eq_mul_left (two_pos _) e2
    rw [Nat.mul_right_comm] at e3; omega
  have hz23 : z ≤ 23 := by
    apply Classical.byContradiction; intro hc
    have : 2 ^ 24 ≤ 2 ^ z := Nat.pow_le_pow_right (by decide) (by omega)
    have := Nat.le_mul_of_pos_left (2 ^ z) (show 0 < o by omega)
    omega
  unfold exactWord at hr ⊢
  simp only [hz, ed] at hr ⊢
  have ho24 : o < 2 ^ 24 := by
    have := Nat.le_mul_of_pos_right o (two_pos z); omega
  have hro2 := @oddRoot_sound o n ho24
  generalize oddRoot o n = r at *
  by_cases r0 : r = 0
  · rw [if_pos r0] at hr; exact absurd rfl hr
  rw [if_neg r0] at hr ⊢
  by_cases hx : e - 23 + (z : Int) ≠ 0 ∧ (149 < n.natAbs ∨ (e - 23 + (z : Int)) % n ≠ 0)
  · rw [if_pos hx] at hr; exact absurd rfl hr
  rw [if_neg hx]
  have hro2 := hro2 r0
  -- The exponent divides.
  obtain ⟨x, hx1⟩ : ∃ x : Int, (if e - 23 + (z : Int) = 0 then 0 else (e - 23 + (z : Int)) / n) = x :=
    ⟨_, rfl⟩
  rw [hx1]
  have hxn : x * n = e - 23 + z := by
    by_cases h1 : e - 23 + (z : Int) = 0
    · rw [if_pos h1] at hx1; rw [← hx1, h1]; simp
    · rw [if_neg h1] at hx1
      have : (e - 23 + (z : Int)) % n = 0 := by
        apply Classical.byContradiction; intro hc; exact hx ⟨h1, .inr hc⟩
      rw [← hx1]; exact Int.ediv_mul_cancel (Int.dvd_of_emod_eq_zero this)
  have hxb : x.natAbs ≤ 74 := by
    have h1 : x.natAbs * n.natAbs = (e - 23 + (z : Int)).natAbs := by rw [← Int.natAbs_mul, hxn]
    have h2 := Nat.mul_le_mul_left x.natAbs hn
    omega
  have hl8 : r.log2 < 8 := (Nat.log2_lt r0).2 hro2.1
  have hl1 := Nat.log2_self_le r0
  have hl2 := Nat.lt_log2_self (n := r)
  generalize r.log2 = l at *
  have p1 : 2 ^ l * 2 ^ (23 - l) = 2 ^ 23 := by rw [← Nat.pow_add]; congr 1; omega
  have hf1 : 2 ^ 23 ≤ r * 2 ^ (23 - l) := by rw [← p1]; exact Nat.mul_le_mul_right _ hl1
  have hf2 : r * 2 ^ (23 - l) < 2 ^ 24 := by
    have := Nat.mul_lt_mul_of_pos_right hl2 (two_pos (23 - l))
    rw [Nat.pow_succ, Nat.mul_right_comm, p1] at this; exact this
  obtain ⟨F, hF⟩ : ∃ F, (x + l + 127).toNat = F := ⟨_, rfl⟩
  rw [hF]
  have hw1 : (F * 2 ^ 23 + r * 2 ^ (23 - l) % 2 ^ 23) / 2 ^ 23 = F := by omega
  have hw2 : (F * 2 ^ 23 + r * 2 ^ (23 - l) % 2 ^ 23) % 2 ^ 23 = r * 2 ^ (23 - l) - 2 ^ 23 := by omega
  obtain ⟨X, hX⟩ : ∃ X : Nat, (X : Int) = x + 149 := ⟨(x + 149).toNat, by omega⟩
  have hv : val (F * 2 ^ 23 + r * 2 ^ (23 - l) % 2 ^ 23) = r * 2 ^ X := by
    unfold val
    rw [if_neg (by omega), hw1, hw2, show 2 ^ 23 + (r * 2 ^ (23 - l) - 2 ^ 23) = r * 2 ^ (23 - l) by omega,
      Nat.mul_assoc, ← Nat.pow_add]
    congr 2; omega
  have hr1 : 2 ^ 23 + 1 ≤ F * 2 ^ 23 + r * 2 ^ (23 - l) % 2 ^ 23 := by omega
  have hr2 : F * 2 ^ 23 + r * 2 ^ (23 - l) % 2 ^ 23 < inf - 2 := by omega
  refine ⟨hr1, hr2, ?_⟩
  rw [hv, below_iff, above_iff]
  suffices heq : (r * 2 ^ X) ^ n.natAbs * rhs u n = lhs u n * (2 ^ 149) ^ n.natAbs by
    rw [heq]; exact ⟨Nat.lt_irrefl _, Nat.lt_irrefl _⟩
  apply Nat.eq_of_mul_eq_mul_right (two_pos s)
  rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul]
  unfold lhs rhs
  by_cases hpos : 0 < n
  · rw [if_pos hpos, if_pos hpos, (hro2.2.1 hpos)]
    calc o * 2 ^ (X * n.natAbs) * 2 ^ 149 * 2 ^ s = o * 2 ^ (X * n.natAbs + 149 + s) := by
          rw [Nat.pow_add, Nat.pow_add]; ac_rfl
      _ = o * 2 ^ (t + z + 149 * n.natAbs) := by
          congr 2
          have : (n.natAbs : Int) = n := by omega
          have e1 : ((X * n.natAbs : Nat) : Int) = x * n + 149 * n := by
            rw [Int.ofNat_mul, hX, this, Int.add_mul]
          have e2 : ((149 * n.natAbs : Nat) : Int) = 149 * n := by omega
          omega
      _ = o * 2 ^ (t + z) * 2 ^ (149 * n.natAbs) := by rw [Nat.pow_add, Nat.mul_assoc]
      _ = _ := by rw [← hval2]; ac_rfl
  · obtain ⟨r1, o1⟩ := hro2.2.2 (by omega)
    rw [if_neg hpos, if_neg hpos, r1, Nat.one_pow, Nat.one_mul, Nat.mul_assoc, hval2, o1, Nat.one_mul,
      ← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add]
    congr 1
    have : (n.natAbs : Int) = -n := by omega
    have e1 : ((X * n.natAbs : Nat) : Int) = -(x * n) - 149 * n := by
      rw [Int.ofNat_mul, hX, this, Int.mul_neg, Int.add_mul]; omega
    have e2 : ((149 * n.natAbs : Nat) : Int) = -(149 * n) := by omega
    omega

end Root
