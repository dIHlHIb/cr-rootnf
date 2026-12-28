/- SPDX-License-Identifier: MIT
   Copyright (c) 2026 dIHlHIb
   Developed with AI assistance. -/
import Root.Side

/-! # Decisions of the comparison are right, and the first one succeeds -/

namespace Root

set_option exponentiation.threshold 2000

variable {p : Nat} {a b : Endpoint} {P Q R S : Nat}

/-! ## Comparing endpoints -/

theorem lt_iff (hp : 1 ≤ p) (ha : Norm p a) (hb : Norm p b) {A B A' B' : Nat} (ra : Rep p a A B)
    (rb : Rep p b A' B') : a.lt b = true ↔ a.sig * 2 ^ (A + B') < b.sig * 2 ^ (A' + B) := by
  have h2 : 2 ^ p = 2 ^ (p - 1) * 2 := by rw [← Nat.pow_succ]; congr 1; omega
  have key : ∀ {x y : Endpoint} {s t : Nat}, Norm p x → Norm p y → s < t →
      x.sig * 2 ^ s < y.sig * 2 ^ t := by
    intro x y s t hx hy hst
    calc x.sig * 2 ^ s < 2 ^ p * 2 ^ s := Nat.mul_lt_mul_of_pos_right hx.2 (two_pos _)
      _ = 2 ^ (p - 1) * 2 ^ (s + 1) := by rw [h2, Nat.pow_succ]; ac_rfl
      _ ≤ y.sig * 2 ^ t := Nat.mul_le_mul hy.1 (Nat.pow_le_pow_right (by decide) hst)
  unfold Rep at ra rb
  simp only [Endpoint.lt, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  by_cases h : a.exp < b.exp
  · exact ⟨fun _ => key ha hb (by omega), fun _ => .inl h⟩
  · by_cases e : a.exp = b.exp
    · have : A + B' = A' + B := by omega
      rw [this]
      constructor
      · rintro (h' | ⟨_, h'⟩)
        · exact absurd h' h
        · exact Nat.mul_lt_mul_of_pos_right h' (two_pos _)
      · intro h'; exact .inr ⟨e, Nat.lt_of_mul_lt_mul_right h'⟩
    · have := key hb ha (show A' + B < A + B' by omega)
      constructor
      · rintro (h' | ⟨h', _⟩)
        · exact absurd h' h
        · exact absurd h' e
      · intro h'; omega

/-- The endpoint equals `R/S`. -/
def EqV (p : Nat) (E : Endpoint) (R S : Nat) : Prop :=
  ∃ A B, Rep p E A B ∧ E.sig * 2 ^ A * S = R * 2 ^ B

theorem EqV.le (h : EqV p a R S) : LeV p a R S := by
  obtain ⟨A, B, r, h⟩ := h; exact ⟨A, B, r, Nat.le_of_eq h⟩
theorem EqV.ge (h : EqV p a R S) : GeV p a R S := by
  obtain ⟨A, B, r, h⟩ := h; exact ⟨A, B, r, Nat.le_of_eq h.symm⟩

section
variable (hp : 1 ≤ p) (ha : Norm p a) (hb : Norm p b)
include hp ha hb

theorem lt_right (h : GeV p a P Q) (h' : LeV p b R S) (hQS : 0 < Q * S) (hl : a.lt b = true) :
    P * S < R * Q := by
  obtain ⟨A, B, r, h⟩ := h
  obtain ⟨A', B', r', h'⟩ := h'
  have hl := (lt_iff hp ha hb r r').1 hl
  rw [Nat.pow_add, Nat.pow_add] at hl
  apply Nat.lt_of_mul_lt_mul_right (a := 2 ^ B * 2 ^ B')
  calc P * S * (2 ^ B * 2 ^ B') = P * 2 ^ B * (S * 2 ^ B') := by ac_rfl
    _ ≤ a.sig * 2 ^ A * Q * (S * 2 ^ B') := Nat.mul_le_mul_right _ h
    _ = a.sig * (2 ^ A * 2 ^ B') * (Q * S) := by ac_rfl
    _ < b.sig * (2 ^ A' * 2 ^ B) * (Q * S) := Nat.mul_lt_mul_of_pos_right hl hQS
    _ = b.sig * 2 ^ A' * S * (Q * 2 ^ B) := by ac_rfl
    _ ≤ R * 2 ^ B' * (Q * 2 ^ B) := Nat.mul_le_mul_right _ h'
    _ = _ := by ac_rfl

theorem not_lt_right (h : LeV p a P Q) (h' : GeV p b R S) (hl : a.lt b = false) :
    R * Q ≤ P * S := by
  obtain ⟨A, B, r, h⟩ := h
  obtain ⟨A', B', r', h'⟩ := h'
  have hl : ¬ a.lt b = true := by rw [hl]; decide
  rw [lt_iff hp ha hb r r', Nat.not_lt, Nat.pow_add, Nat.pow_add] at hl
  apply Nat.le_of_mul_le_mul_right (c := 2 ^ B * 2 ^ B') _ (Nat.mul_pos (two_pos _) (two_pos _))
  calc R * Q * (2 ^ B * 2 ^ B') = R * 2 ^ B' * (Q * 2 ^ B) := by ac_rfl
    _ ≤ b.sig * 2 ^ A' * S * (Q * 2 ^ B) := Nat.mul_le_mul_right _ h'
    _ = b.sig * (2 ^ A' * 2 ^ B) * (Q * S) := by ac_rfl
    _ ≤ a.sig * (2 ^ A * 2 ^ B') * (Q * S) := Nat.mul_le_mul_right _ hl
    _ = a.sig * 2 ^ A * Q * (S * 2 ^ B') := by ac_rfl
    _ ≤ P * 2 ^ B * (S * 2 ^ B') := Nat.mul_le_mul_right _ h
    _ = _ := by ac_rfl
end

/-! ## Reading the inputs -/

theorem dval_word {k f : Nat} (hf : f < 2 ^ 52) : dval (k * 2 ^ 52 + f) = (2 ^ 52 + f) * 2 ^ (k - 1) := by
  unfold dval
  rw [show (k * 2 ^ 52 + f) % 2 ^ 52 = f by omega, show (k * 2 ^ 52 + f) / 2 ^ 52 = k by omega]

theorem ofBits_spec {w : Nat} (hp : 53 ≤ p) (hw : 2 ^ 52 ≤ w) :
    Norm p (ofBits p w) ∧ EqV p (ofBits p w) (dval w) (2 ^ 1074) := by
  have hr := Nat.mod_lt w (two_pos 52)
  have hk : 1 ≤ w / 2 ^ 52 := by omega
  refine ⟨⟨?_, ?_⟩, w / 2 ^ 52, 1022 + p, ?_, ?_⟩
  · show 2 ^ (p - 1) ≤ (2 ^ 52 + w % 2 ^ 52) * 2 ^ (p - 53)
    rw [show p - 1 = 52 + (p - 53) by omega, Nat.pow_add]
    exact Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
  · show (2 ^ 52 + w % 2 ^ 52) * 2 ^ (p - 53) < 2 ^ p
    rw [show 2 ^ p = 2 ^ 53 * 2 ^ (p - 53) by rw [← Nat.pow_add]; congr 1; omega]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (two_pos _)
  · show ((w / 2 ^ 52 : Nat) : Int) - (1022 + p : Nat) = ((w / 2 ^ 52 : Nat) : Int) - 1023 - p + 1
    omega
  · show (2 ^ 52 + w % 2 ^ 52) * 2 ^ (p - 53) * 2 ^ (w / 2 ^ 52) * 2 ^ 1074 = _
    unfold dval
    rw [Nat.mul_assoc, Nat.mul_assoc, Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add]
    congr 2; omega

theorem split_normal {u : Nat} (h : 2 ^ 23 ≤ u) : split u = (((u / 2 ^ 23 : Nat) : Int) - 127, u % 2 ^ 23) := by
  unfold split; rw [if_neg (by omega)]

theorem split_sub {u : Nat} (h0 : 0 < u) (h : u < 2 ^ 23) : ∃ s : Nat, 1 ≤ s ∧ s ≤ 23 ∧
    2 ^ 23 ≤ u * 2 ^ s ∧ u * 2 ^ s < 2 ^ 24 ∧ split u = (-126 - (s : Int), u * 2 ^ s - 2 ^ 23) := by
  have hl := Nat.log2_self_le (n := u) (by omega)
  have hu := Nat.lt_log2_self (n := u)
  have h23 : u.log2 < 23 := (Nat.log2_lt (by omega)).2 h
  have e1 : 2 ^ u.log2 * 2 ^ (23 - u.log2) = 2 ^ 23 := by rw [← Nat.pow_add]; congr 1; omega
  have h1 : 2 ^ 23 ≤ u * 2 ^ (23 - u.log2) := by rw [← e1]; exact Nat.mul_le_mul_right _ hl
  have h2 : u * 2 ^ (23 - u.log2) < 2 ^ 24 := by
    have := Nat.mul_lt_mul_of_pos_right hu (two_pos (23 - u.log2))
    rw [Nat.pow_succ, Nat.mul_right_comm, e1] at this
    exact this
  refine ⟨23 - u.log2, by omega, by omega, h1, h2, ?_⟩
  have hd : u / 2 ^ 23 = 0 := Nat.div_eq_of_lt h
  have hm : u * 2 ^ (23 - u.log2) % 2 ^ 23 = u * 2 ^ (23 - u.log2) - 2 ^ 23 := by omega
  unfold split
  rw [if_pos hd]
  show ((-126 - ((23 - u.log2 : Nat) : Int), u * 2 ^ (23 - u.log2) % 2 ^ 23) : Int × Nat) = _
  rw [hm]

/-- `widen` keeps the value; its last 29 bits vanish. -/
theorem widen_spec {u : Nat} (h0 : 0 < u) (h : u < 2 ^ 31) :
    dval (widen u) = val u * 2 ^ 925 ∧ 2 ^ 52 ≤ widen u ∧ widen u % 2 ^ 29 = 0 := by
  by_cases hn : 2 ^ 23 ≤ u
  · have e : widen u = lift u := by
      unfold widen lift; rw [split_normal hn]; simp only
      rw [show (((u / 2 ^ 23 : Nat) : Int) - 127 + 1023).toNat = u / 2 ^ 23 + 896 by omega]
      omega
    rw [e]
    exact ⟨dval_lift hn, by unfold lift; omega, by unfold lift; omega⟩
  · obtain ⟨s, h1, h23, hl, hh, e⟩ := split_sub h0 (by omega)
    have ew : widen u = (897 - s) * 2 ^ 52 + (u * 2 ^ s - 2 ^ 23) * 2 ^ 29 := by
      unfold widen; rw [e]; simp only
      rw [show (-126 - (s : Int) + 1023).toNat = 897 - s by omega]
    refine ⟨?_, by rw [ew]; omega, by rw [ew]; omega⟩
    rw [ew, dval_word (by omega)]
    have : 2 ^ 52 + (u * 2 ^ s - 2 ^ 23) * 2 ^ 29 = u * 2 ^ s * 2 ^ 29 := by omega
    have hv : val u = u := by unfold val; rw [if_pos (by omega)]
    have he : (2 : Nat) ^ s * (2 ^ 29 * 2 ^ (897 - s - 1)) = 2 ^ 925 := by
      rw [← Nat.pow_add, ← Nat.pow_add, show s + (29 + (897 - s - 1)) = 925 by omega]
    rw [this, hv, Nat.mul_assoc, Nat.mul_assoc, he]

theorem oneBits_spec : dval oneBits = 2 ^ 149 * 2 ^ 925 ∧ 2 ^ 52 ≤ oneBits ∧ oneBits % 2 ^ 29 = 0 := by
  decide +kernel

/-! ## The loop on the actual inputs -/

/-- The words of the initial product and of the reference. -/
def startWord (x : Nat) (n : Int) : Nat := if n < 0 then x else oneBits
def refWord (x : Nat) (n : Int) : Nat := if n < 0 then oneBits else x

variable {u w : Nat} {n : Int}

theorem startWord_spec (hn : n ≠ 0) (h0 : 0 < u) (h : u < 2 ^ 31) :
    dval (startWord (widen u) n) = rhs u n * 2 ^ 925 ∧ 2 ^ 52 ≤ startWord (widen u) n := by
  unfold startWord rhs
  by_cases hs : n < 0
  · rw [if_pos hs, if_neg (by omega)]; exact ⟨(widen_spec h0 h).1, (widen_spec h0 h).2.1⟩
  · rw [if_neg hs, if_pos (by omega)]; exact ⟨oneBits_spec.1, oneBits_spec.2.1⟩

theorem refWord_spec (hn : n ≠ 0) (h0 : 0 < u) (h : u < 2 ^ 31) :
    dval (refWord (widen u) n) = lhs u n * 2 ^ 925 ∧ 2 ^ 52 ≤ refWord (widen u) n ∧
      refWord (widen u) n % 2 ^ 29 = 0 := by
  unfold refWord lhs
  by_cases hs : n < 0
  · rw [if_pos hs, if_neg (by omega)]; exact oneBits_spec
  · rw [if_neg hs, if_pos (by omega)]; exact widen_spec h0 h

/-- The enclosure computed by `sideAt`. -/
def bounds (p x : Nat) (n : Int) (w : Nat) : Endpoint × Endpoint :=
  powLoop p 33 n.natAbs (ofBits p (startWord x n), ofBits p (startWord x n)) (ofBits p w, ofBits p w)

theorem sideAt_eq (p x : Nat) (n : Int) (w : Nat) : sideAt p x n w =
    if (bounds p x n w).2.lt (ofBits p (refWord x n)) then some 1
    else if (ofBits p (refWord x n)).lt (bounds p x n w).1 then some (-1)
    else if !(ofBits p (refWord x n)).lt (bounds p x n w).2 &&
      !(bounds p x n w).1.lt (ofBits p (refWord x n)) then some 0 else none := rfl

theorem enc_exact {E : Endpoint} (h : Norm p E) (e : EqV p E P Q) : Enc p (E, E) P Q 0 where
  nlo := h
  nhi := h
  lo := e.le
  hi := e.ge
  loErr := by simpa using e.ge
  hiErr := by simpa using e.le

theorem bounds_enc (hp : 53 ≤ p) (hn : n ≠ 0) (h0 : 0 < u) (h : u < 2 ^ 31) (hw : 2 ^ 52 ≤ w)
    (hN : n.natAbs < 2 ^ 33) :
    Enc p (bounds p (widen u) n w) (rhs u n * 2 ^ 925 * dval w ^ n.natAbs)
      (2 ^ 1074 * (2 ^ 1074) ^ n.natAbs) n.natAbs := by
  obtain ⟨hs, hs'⟩ := startWord_spec hn h0 h
  obtain ⟨n1, e1⟩ := ofBits_spec hp hs'
  obtain ⟨n2, e2⟩ := ofBits_spec hp hw
  rw [hs] at e1
  have := powLoop_enc (by omega) 33 n.natAbs hN (enc_exact n1 e1) (enc_exact n2 e2)
  simpa using this

/-- Both cross products share the factor `2^925 · 2^1074`. -/
theorem cross_left (r g : Nat) (T : Nat) :
    r * 2 ^ 925 * g * T = g * r * (2 ^ 925 * T) := by ac_rfl
theorem cross_right (l t : Nat) (T : Nat) :
    l * 2 ^ 925 * (T * t) = l * t * (2 ^ 925 * T) := by ac_rfl

theorem pos_scale : 0 < 2 ^ 925 * 2 ^ 1074 := Nat.mul_pos (two_pos _) (two_pos _)

theorem sideAt_sound (hp : 53 ≤ p) (hn : n ≠ 0) (h0 : 0 < u) (h : u < 2 ^ 31) (hw : 2 ^ 52 ≤ w)
    (hN : n.natAbs < 2 ^ 33) {s : Int} (hs : sideAt p (widen u) n w = some s) :
    (s = 1 ∧ Above u n (dval w) (2 ^ 1074)) ∨ (s = -1 ∧ Below u n (dval w) (2 ^ 1074)) ∨
    (s = 0 ∧ ¬ Below u n (dval w) (2 ^ 1074) ∧ ¬ Above u n (dval w) (2 ^ 1074)) := by
  have en := bounds_enc hp hn h0 h hw hN
  obtain ⟨hr, hr', _⟩ := refWord_spec hn h0 h
  obtain ⟨nr, er⟩ := ofBits_spec hp hr'
  rw [hr] at er
  have hp1 : 1 ≤ p := by omega
  have pq : 0 < 2 ^ 1074 * (2 ^ 1074) ^ n.natAbs := Nat.mul_pos (two_pos _) (Nat.pow_pos (two_pos _))
  rw [sideAt_eq] at hs
  split at hs
  · rename_i hl
    have := lt_right hp1 en.nhi nr en.hi er.le (Nat.mul_pos pq (two_pos _)) hl
    rw [cross_left, cross_right] at this
    exact .inl ⟨by simpa using hs.symm, above_iff.2 (Nat.lt_of_mul_lt_mul_right this)⟩
  · split at hs
    · rename_i hl
      have := lt_right hp1 nr en.nlo er.ge en.lo (Nat.mul_pos (two_pos _) pq) hl
      rw [cross_left, cross_right] at this
      exact .inr (.inl ⟨by simpa using hs.symm, below_iff.2 (Nat.lt_of_mul_lt_mul_right this)⟩)
    · split at hs
      · rename_i hl
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hl
        have i1 := not_lt_right hp1 nr en.nhi er.le en.hi hl.1
        have i2 := not_lt_right hp1 en.nlo nr en.lo er.ge hl.2
        rw [cross_left, cross_right] at i1 i2
        have i1 := Nat.le_of_mul_le_mul_right i1 pos_scale
        have i2 := Nat.le_of_mul_le_mul_right i2 pos_scale
        rw [below_iff, above_iff]
        exact .inr (.inr ⟨by simpa using hs.symm, by omega, by omega⟩)
      · exact absurd hs (by simp)

/-! ## 128 bits suffice away from the boundary -/

/-- The powers on both sides of the comparison differ by a factor above `1 + 2^-66`. This
follows from `|log2 x - n log2 g| > 2^-65`. -/
def Gap (u : Nat) (n : Int) (p q : Nat) : Prop :=
  (Below u n p q → lhs u n * q ^ n.natAbs * (2 ^ 66 + 1) < p ^ n.natAbs * rhs u n * 2 ^ 66) ∧
  (Above u n p q → p ^ n.natAbs * rhs u n * (2 ^ 66 + 1) < lhs u n * q ^ n.natAbs * 2 ^ 66)

theorem bernoulli (E c : Nat) : (E + 1) ^ c * (E + 1 - c) ≤ (E + 1) * E ^ c := by
  induction c with
  | zero => simp
  | succ c ih =>
    by_cases h : E ≤ c
    · rw [show E + 1 - (c + 1) = 0 by omega]; simp
    · obtain ⟨d, rfl⟩ : ∃ d, E = c + 1 + d := ⟨E - c - 1, by omega⟩
      rw [show c + 1 + d + 1 - c = d + 2 by omega] at ih
      rw [show c + 1 + d + 1 - (c + 1) = d + 1 by omega]
      have hle : (c + 1 + d + 1) * (d + 1) ≤ (d + 2) * (c + 1 + d) := by
        simp only [Nat.mul_add, Nat.add_mul]
        have := Nat.mul_comm c d
        omega
      calc (c + 1 + d + 1) ^ (c + 1) * (d + 1)
          = (c + 1 + d + 1) ^ c * ((c + 1 + d + 1) * (d + 1)) := by rw [Nat.pow_succ]; ac_rfl
        _ ≤ (c + 1 + d + 1) ^ c * ((d + 2) * (c + 1 + d)) := Nat.mul_le_mul_left _ hle
        _ = (c + 1 + d + 1) ^ c * (d + 2) * (c + 1 + d) := by ac_rfl
        _ ≤ (c + 1 + d + 1) * (c + 1 + d) ^ c * (c + 1 + d) := Nat.mul_le_mul_right _ ih
        _ = _ := by rw [Nat.pow_succ]; ac_rfl

/-- An error of `c < 2^33` factors at 128 bits cannot bridge the gap. -/
theorem no_bridge {X Y c : Nat} (hc : c < 2 ^ 33) (hgap : X * (2 ^ 66 + 1) < Y * 2 ^ 66)
    (h : Y * (2 ^ 127 - 1) ^ c ≤ X * (2 ^ 127) ^ c) : False := by
  have b := bernoulli (2 ^ 127 - 1) c
  rw [show 2 ^ 127 - 1 + 1 = 2 ^ 127 by decide] at b
  have h1 : Y * (2 ^ 127 - c) ≤ X * 2 ^ 127 := by
    apply Nat.le_of_mul_le_mul_right (c := (2 ^ 127) ^ c) _ (Nat.pow_pos (by decide))
    calc Y * (2 ^ 127 - c) * (2 ^ 127) ^ c = Y * ((2 ^ 127) ^ c * (2 ^ 127 - c)) := by ac_rfl
      _ ≤ Y * (2 ^ 127 * (2 ^ 127 - 1) ^ c) := Nat.mul_le_mul_left _ b
      _ = Y * (2 ^ 127 - 1) ^ c * 2 ^ 127 := by ac_rfl
      _ ≤ X * (2 ^ 127) ^ c * 2 ^ 127 := Nat.mul_le_mul_right _ h
      _ = _ := by ac_rfl
  have h2 := Nat.mul_le_mul_left Y (show 2 ^ 127 - 2 ^ 33 ≤ 2 ^ 127 - c by omega)
  omega

theorem sideAt_of_gap (hn : n ≠ 0) (h0 : 0 < u) (h : u < 2 ^ 31) (hw : 2 ^ 52 ≤ w)
    (hN : n.natAbs < 2 ^ 33) (hg : Gap u n (dval w) (2 ^ 1074))
    (hne : Below u n (dval w) (2 ^ 1074) ∨ Above u n (dval w) (2 ^ 1074)) :
    ∃ s, sideAt 128 (widen u) n w = some s := by
  have en := bounds_enc (p := 128) (by decide) hn h0 h hw hN
  obtain ⟨hr, hr', _⟩ := refWord_spec hn h0 h
  obtain ⟨nr, er⟩ := ofBits_spec (p := 128) (by decide) hr'
  rw [hr] at er
  rw [sideAt_eq]
  split
  · exact ⟨_, rfl⟩
  · rename_i h1
    split
    · exact ⟨_, rfl⟩
    · rename_i h2
      exfalso
      simp only [Bool.not_eq_true] at h1 h2
      rcases hne with hb | ha
      · have g := hg.1 hb
        have i := not_lt_right (by decide) nr en.nlo er.le en.loErr h2
        apply no_bridge hN g
        apply Nat.le_of_mul_le_mul_right (c := 2 ^ 925 * 2 ^ 1074) _ pos_scale
        calc _ = rhs u n * 2 ^ 925 * dval w ^ n.natAbs * (2 ^ (128 - 1) - 1) ^ n.natAbs * 2 ^ 1074 := by
              show _ * (2 ^ 127 - 1) ^ n.natAbs * _ = _ * (2 ^ 127 - 1) ^ n.natAbs * _
              ac_rfl
          _ ≤ _ := i
          _ = _ := by
              show _ * (_ * (2 ^ 127) ^ n.natAbs) = _ * (2 ^ 127) ^ n.natAbs * _
              ac_rfl
      · have g := hg.2 ha
        have i := not_lt_right (by decide) en.nhi nr en.hiErr er.ge h1
        apply no_bridge hN g
        apply Nat.le_of_mul_le_mul_right (c := 2 ^ 925 * 2 ^ 1074) _ pos_scale
        calc _ = lhs u n * 2 ^ 925 * (2 ^ 1074 * (2 ^ 1074) ^ n.natAbs * (2 ^ (128 - 1) - 1) ^ n.natAbs) := by
              show _ * (2 ^ 127 - 1) ^ n.natAbs * _ = _ * (_ * (2 ^ 127 - 1) ^ n.natAbs)
              ac_rfl
          _ ≤ _ := i
          _ = _ := by
              show _ * (2 ^ 127) ^ n.natAbs * _ = _ * (2 ^ 127) ^ n.natAbs * _
              ac_rfl

end Root
