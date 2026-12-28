/- SPDX-License-Identifier: MIT
   Copyright (c) 2026 dIHlHIb
   Developed with AI assistance. -/
import Root.Cast
import Root.Model

/-! # The integer comparison

`powLoop` encloses the power, a strict decision is therefore right, and 128 bits
suffice when the logarithmic gap is not too small or the root is exact. -/

namespace Root

/-- `sig` has exactly `p` bits. -/
def Norm (p : Nat) (E : Endpoint) : Prop := 2 ^ (p - 1) ≤ E.sig ∧ E.sig < 2 ^ p

/-- `A - B` is the exponent of the last bit. -/
def Rep (p : Nat) (E : Endpoint) (A B : Nat) : Prop := (A : Int) - B = E.exp - p + 1

/-- The endpoint is at most `P/Q`. -/
def LeV (p : Nat) (E : Endpoint) (P Q : Nat) : Prop :=
  ∃ A B, Rep p E A B ∧ E.sig * 2 ^ A * Q ≤ P * 2 ^ B

/-- The endpoint is at least `P/Q`. -/
def GeV (p : Nat) (E : Endpoint) (P Q : Nat) : Prop :=
  ∃ A B, Rep p E A B ∧ P * 2 ^ B ≤ E.sig * 2 ^ A * Q

theorem two_pos (k : Nat) : 0 < 2 ^ k := Nat.pow_pos (by decide)

/-! ## One multiplication -/

theorem times_spec {p : Nat} (hp : 1 ≤ p) (up : Bool) {a b : Endpoint} (ha : Norm p a)
    (hb : Norm p b) : ∃ cut q s : Nat,
      cut = p - 1 + (if 2 ^ (2 * p - 1) ≤ a.sig * b.sig then 1 else 0) ∧
      2 ^ (p - 1) * 2 ^ cut ≤ a.sig * b.sig ∧
      q = a.sig * b.sig / 2 ^ cut + (if up && a.sig * b.sig % 2 ^ cut != 0 then 1 else 0) ∧
      a.sig * b.sig / 2 ^ cut < 2 ^ p ∧
      (times p up a b).sig * 2 ^ s = q ∧ (q < 2 ^ p → s = 0) ∧
      (times p up a b).exp = a.exp + b.exp + cut - p + 1 + s ∧ Norm p (times p up a b) := by
  have h2 : 2 ^ p = 2 * 2 ^ (p - 1) := by
    rw [← Nat.pow_succ']; congr 1; omega
  have hlow : 2 ^ (p - 1) * 2 ^ (p - 1) ≤ a.sig * b.sig := Nat.mul_le_mul ha.1 hb.1
  have hhigh : a.sig * b.sig < 2 ^ p * 2 ^ p := Nat.mul_lt_mul_of_lt_of_lt ha.2 hb.2
  have hsq : 2 ^ (2 * p - 1) = 2 ^ (p - 1) * 2 ^ (p - 1 + 1) := by
    rw [← Nat.pow_add]; congr 1; omega
  obtain ⟨sh, hsh, hcl, hch⟩ : ∃ sh : Nat,
      (if 2 ^ (2 * p - 1) ≤ a.sig * b.sig then 1 else 0) = sh ∧
      2 ^ (p - 1) * 2 ^ (p - 1 + sh) ≤ a.sig * b.sig ∧
      a.sig * b.sig < 2 ^ p * 2 ^ (p - 1 + sh) := by
    by_cases h : 2 ^ (2 * p - 1) ≤ a.sig * b.sig
    · refine ⟨1, by simp [h], by rw [← hsq]; exact h, ?_⟩
      rw [show p - 1 + 1 = p by omega]; exact hhigh
    · refine ⟨0, by simp [h], hlow, ?_⟩
      have e : 2 ^ p * 2 ^ (p - 1 + 0) = 2 ^ (2 * p - 1) := by
        rw [← Nat.pow_add]; congr 1; omega
      omega
  have hc := two_pos (p - 1 + sh)
  have q1 : 2 ^ (p - 1) ≤ a.sig * b.sig / 2 ^ (p - 1 + sh) := (Nat.le_div_iff_mul_le hc).2 hcl
  have q2 : a.sig * b.sig / 2 ^ (p - 1 + sh) < 2 ^ p := (Nat.div_lt_iff_lt_mul hc).2 hch
  generalize hq : a.sig * b.sig / 2 ^ (p - 1 + sh) +
    (if up && a.sig * b.sig % 2 ^ (p - 1 + sh) != 0 then 1 else 0) = q
  have hq' : (if (up && a.sig * b.sig % 2 ^ (p - 1 + sh) != 0) = true
      then a.sig * b.sig / 2 ^ (p - 1 + sh) + 1 else a.sig * b.sig / 2 ^ (p - 1 + sh)) = q := by
    rw [← hq]; split <;> rfl
  have ht : times p up a b = if q = 2 ^ p then ⟨2 ^ (p - 1), a.exp + b.exp + sh + 1⟩
      else ⟨q, a.exp + b.exp + sh⟩ := by
    simp only [times, hsh]
    rw [hq']
  have q3 : q ≤ 2 ^ p := by rw [← hq]; split <;> omega
  have q4 : 2 ^ (p - 1) ≤ q := by omega
  by_cases hf : q = 2 ^ p
  · refine ⟨p - 1 + sh, q, 1, by rw [hsh], hcl, hq.symm, q2, ?_, fun h => absurd hf (by omega), ?_, ?_⟩
    · rw [ht, if_pos hf]; simp only [Nat.pow_one]; omega
    · rw [ht, if_pos hf]; simp only; omega
    · rw [ht, if_pos hf]; exact ⟨Nat.le_refl _, by simp only; omega⟩
  · refine ⟨p - 1 + sh, q, 0, by rw [hsh], hcl, hq.symm, q2, ?_, fun _ => rfl, ?_, ?_⟩
    · rw [ht, if_neg hf]; simp
    · rw [ht, if_neg hf]; simp only; omega
    · rw [ht, if_neg hf]; exact ⟨q4, by simp only; omega⟩

theorem mul_le4 {a b c d a' b' c' d' x y : Nat} (h : a * b * c ≤ x * d) (h' : a' * b' * c' ≤ y * d') :
    (a * a') * (b * b') * (c * c') ≤ x * y * (d * d') := by
  calc _ = (a * b * c) * (a' * b' * c') := by ac_rfl
    _ ≤ (x * d) * (y * d') := Nat.mul_le_mul h h'
    _ = _ := by ac_rfl

theorem mul_ge4 {a b c d a' b' c' d' x y : Nat} (h : x * d ≤ a * b * c) (h' : y * d' ≤ a' * b' * c') :
    x * y * (d * d') ≤ (a * a') * (b * b') * (c * c') := by
  calc _ = (x * d) * (y * d') := by ac_rfl
    _ ≤ (a * b * c) * (a' * b' * c') := Nat.mul_le_mul h h'
    _ = _ := by ac_rfl

variable {p : Nat} {a b : Endpoint} {P Q P' Q' : Nat}

/-- The exponents of a product. -/
theorem rep_times {cut s : Nat} {c : Endpoint} {A B A' B' : Nat} (hA : Rep p a A B)
    (hB : Rep p b A' B') (he : c.exp = a.exp + b.exp + cut - p + 1 + s) :
    Rep p c (A + A' + cut + s) (B + B') := by
  unfold Rep at *; omega

theorem sig_times {c : Endpoint} {q s cut A A' : Nat} (h : c.sig * 2 ^ s = q) :
    c.sig * 2 ^ (A + A' + cut + s) = q * 2 ^ cut * (2 ^ A * 2 ^ A') := by
  rw [← h, Nat.pow_add, Nat.pow_add, Nat.pow_add]; ac_rfl

theorem down_le (hp : 1 ≤ p) (ha : Norm p a) (hb : Norm p b) (h : LeV p a P Q) (h' : LeV p b P' Q') :
    LeV p (times p false a b) (P * P') (Q * Q') := by
  obtain ⟨cut, q, s, _, hc, hq, _, hs, _, he, _⟩ := times_spec hp false ha hb
  obtain ⟨A, B, r, h⟩ := h
  obtain ⟨A', B', r', h'⟩ := h'
  refine ⟨_, _, rep_times r r' he, ?_⟩
  rw [sig_times hs, Nat.pow_add 2 B]
  have : q * 2 ^ cut ≤ a.sig * b.sig := by
    rw [hq]; simp only [Bool.false_and, Bool.false_eq_true, if_false, Nat.add_zero]
    exact Nat.div_mul_le_self _ _
  exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ this)) (mul_le4 h h')

theorem up_ge (hp : 1 ≤ p) (ha : Norm p a) (hb : Norm p b) (h : GeV p a P Q) (h' : GeV p b P' Q') :
    GeV p (times p true a b) (P * P') (Q * Q') := by
  obtain ⟨cut, q, s, _, hc, hq, _, hs, _, he, _⟩ := times_spec hp true ha hb
  obtain ⟨A, B, r, h⟩ := h
  obtain ⟨A', B', r', h'⟩ := h'
  refine ⟨_, _, rep_times r r' he, ?_⟩
  rw [sig_times hs, Nat.pow_add 2 B]
  have : a.sig * b.sig ≤ q * 2 ^ cut := by
    have hd := Nat.div_add_mod (a.sig * b.sig) (2 ^ cut)
    have hm := Nat.mod_lt (a.sig * b.sig) (two_pos cut)
    rw [hq, Nat.add_mul, Nat.mul_comm (_ / _)]
    by_cases h0 : a.sig * b.sig % 2 ^ cut = 0
    · simp [h0]; omega
    · simp [h0]; omega
  exact Nat.le_trans (mul_ge4 h h') (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ this))

/-- Relative error of one truncated product: a factor `(D-1)/D` with `D = 2^(p-1)`. -/
theorem down_ge (hp : 1 ≤ p) (ha : Norm p a) (hb : Norm p b) (h : GeV p a P Q) (h' : GeV p b P' Q') :
    GeV p (times p false a b) (P * P' * (2 ^ (p - 1) - 1)) (Q * Q' * 2 ^ (p - 1)) := by
  obtain ⟨cut, q, s, _, hc, hq, _, hs, _, he, _⟩ := times_spec hp false ha hb
  obtain ⟨A, B, r, h⟩ := h
  obtain ⟨A', B', r', h'⟩ := h'
  refine ⟨_, _, rep_times r r' he, ?_⟩
  rw [sig_times hs, Nat.pow_add 2 B]
  have key : a.sig * b.sig * (2 ^ (p - 1) - 1) ≤ q * 2 ^ cut * 2 ^ (p - 1) := by
    have hd := Nat.div_add_mod (a.sig * b.sig) (2 ^ cut)
    have hm := Nat.mod_lt (a.sig * b.sig) (two_pos cut)
    have hq2 : q = a.sig * b.sig / 2 ^ cut := by rw [hq]; simp
    have h1 : a.sig * b.sig ≤ q * 2 ^ cut + 2 ^ cut := by
      rw [hq2, Nat.mul_comm (_ / _)]; omega
    have h2 := Nat.mul_le_mul_right (2 ^ (p - 1)) h1
    rw [Nat.add_mul, Nat.mul_comm (2 ^ cut) (2 ^ (p - 1))] at h2
    rw [Nat.mul_sub, Nat.mul_one]
    omega
  have := Nat.mul_le_mul_right (2 ^ (p - 1) - 1) (mul_ge4 h h')
  calc _ = P * P' * (2 ^ B * 2 ^ B') * (2 ^ (p - 1) - 1) := by ac_rfl
    _ ≤ _ := this
    _ = a.sig * b.sig * (2 ^ (p - 1) - 1) * (2 ^ A * 2 ^ A' * (Q * Q')) := by ac_rfl
    _ ≤ q * 2 ^ cut * 2 ^ (p - 1) * (2 ^ A * 2 ^ A' * (Q * Q')) := Nat.mul_le_mul_right _ key
    _ = _ := by ac_rfl

theorem sub_bound {x y z c : Nat} (h : y ≤ z) (h' : z ≤ x) : x - z + (y - c) ≤ x := by omega

theorem up_le (hp : 1 ≤ p) (ha : Norm p a) (hb : Norm p b) (h : LeV p a P Q) (h' : LeV p b P' Q') :
    LeV p (times p true a b) (P * P' * 2 ^ (p - 1)) (Q * Q' * (2 ^ (p - 1) - 1)) := by
  obtain ⟨cut, q, s, _, hc, hq, _, hs, _, he, _⟩ := times_spec hp true ha hb
  obtain ⟨A, B, r, h⟩ := h
  obtain ⟨A', B', r', h'⟩ := h'
  refine ⟨_, _, rep_times r r' he, ?_⟩
  rw [sig_times hs, Nat.pow_add 2 B]
  have key : q * 2 ^ cut * (2 ^ (p - 1) - 1) ≤ a.sig * b.sig * 2 ^ (p - 1) := by
    have hd := Nat.div_mul_le_self (a.sig * b.sig) (2 ^ cut)
    have h1 : q * 2 ^ cut ≤ a.sig * b.sig + 2 ^ cut := by
      have h0 : q ≤ a.sig * b.sig / 2 ^ cut + 1 := by rw [hq]; split <;> omega
      have := Nat.mul_le_mul_right (2 ^ cut) h0
      rw [Nat.add_mul, Nat.one_mul] at this
      omega
    have h2 := Nat.mul_le_mul_right (2 ^ (p - 1) - 1) h1
    refine Nat.le_trans h2 ?_
    have e1 : a.sig * b.sig * (2 ^ (p - 1) - 1) = a.sig * b.sig * 2 ^ (p - 1) - a.sig * b.sig := by
      rw [Nat.mul_sub, Nat.mul_one]
    have e2 : 2 ^ cut * (2 ^ (p - 1) - 1) = 2 ^ (p - 1) * 2 ^ cut - 2 ^ cut := by
      rw [Nat.mul_sub, Nat.mul_one, Nat.mul_comm]
    rw [Nat.add_mul, e1, e2]
    have h3 := Nat.le_mul_of_pos_right (a.sig * b.sig) (two_pos (p - 1))
    exact sub_bound hc h3
  calc _ = q * 2 ^ cut * (2 ^ (p - 1) - 1) * (2 ^ A * 2 ^ A' * (Q * Q')) := by ac_rfl
    _ ≤ a.sig * b.sig * 2 ^ (p - 1) * (2 ^ A * 2 ^ A' * (Q * Q')) := Nat.mul_le_mul_right _ key
    _ = a.sig * b.sig * (2 ^ A * 2 ^ A') * (Q * Q') * 2 ^ (p - 1) := by ac_rfl
    _ ≤ P * P' * (2 ^ B * 2 ^ B') * 2 ^ (p - 1) := Nat.mul_le_mul_right _ (mul_le4 h h')
    _ = _ := by ac_rfl

/-! ## The loop -/

/-- The pair encloses `P/Q`, each side within `c` error factors. -/
structure Enc (p : Nat) (I : Endpoint × Endpoint) (P Q c : Nat) : Prop where
  nlo : Norm p I.1
  nhi : Norm p I.2
  lo : LeV p I.1 P Q
  hi : GeV p I.2 P Q
  loErr : GeV p I.1 (P * (2 ^ (p - 1) - 1) ^ c) (Q * (2 ^ (p - 1)) ^ c)
  hiErr : LeV p I.2 (P * (2 ^ (p - 1)) ^ c) (Q * (2 ^ (p - 1) - 1) ^ c)

theorem errs (P P' d : Nat) (c c' : Nat) :
    P * d ^ c * (P' * d ^ c') * d = P * P' * d ^ (c + c' + 1) := by
  rw [Nat.pow_add, Nat.pow_add, Nat.pow_one]; ac_rfl

theorem enc_times (hp : 1 ≤ p) {I J : Endpoint × Endpoint} {c c' : Nat} (h : Enc p I P Q c)
    (h' : Enc p J P' Q' c') :
    Enc p (times p false I.1 J.1, times p true I.2 J.2) (P * P') (Q * Q') (c + c' + 1) where
  nlo := by obtain ⟨_, _, _, _, _, _, _, _, _, _, r⟩ := times_spec hp false h.nlo h'.nlo; exact r
  nhi := by obtain ⟨_, _, _, _, _, _, _, _, _, _, r⟩ := times_spec hp true h.nhi h'.nhi; exact r
  lo := down_le hp h.nlo h'.nlo h.lo h'.lo
  hi := up_ge hp h.nhi h'.nhi h.hi h'.hi
  loErr := by have := down_ge hp h.nlo h'.nlo h.loErr h'.loErr; rwa [errs, errs] at this
  hiErr := by have := up_le hp h.nhi h'.nhi h.hiErr h'.hiErr; rwa [errs, errs] at this

theorem pow_half (x k : Nat) : x ^ k = x ^ (k % 2) * (x * x) ^ (k / 2) := by
  rw [← Nat.pow_two, ← Nat.pow_mul, ← Nat.pow_add]; congr 1; omega

theorem powLoop_enc (hp : 1 ≤ p) (fuel : Nat) : ∀ (k : Nat) {I J : Endpoint × Endpoint}
    {P Q G H c d : Nat}, k < 2 ^ fuel → Enc p I P Q c → Enc p J G H d →
    Enc p (powLoop p fuel k I J) (P * G ^ k) (Q * H ^ k) (c + k * (d + 1)) := by
  induction fuel with
  | zero => intro k I J P Q G H c d hk h _; have : k = 0 := by simpa using hk
            subst this; simpa [powLoop] using h
  | succ fuel ih =>
    intro k I J P Q G H c d hk h h'
    unfold powLoop
    split
    · rename_i h0; subst h0; simpa using h
    · have hk' : k / 2 < 2 ^ fuel := by rw [Nat.pow_succ] at hk; omega
      have sq := enc_times hp h' h'
      by_cases hb : k % 2 = 1
      · have r := ih (k / 2) hk' (enc_times hp h h') sq
        rw [if_pos hb, pow_half G k, pow_half H k, hb, Nat.pow_one, Nat.pow_one,
          ← Nat.mul_assoc, ← Nat.mul_assoc]
        have e : c + d + 1 + k / 2 * (d + d + 1 + 1) = c + k * (d + 1) := by
          have : k = 2 * (k / 2) + 1 := by omega
          generalize k / 2 = j at this; subst this
          simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
          rw [Nat.mul_assoc]; omega
        rwa [e] at r
      · have r := ih (k / 2) hk' h sq
        rw [if_neg hb, pow_half G k, pow_half H k, show k % 2 = 0 by omega, Nat.pow_zero,
          Nat.pow_zero, Nat.one_mul, Nat.one_mul]
        have e : c + k / 2 * (d + d + 1 + 1) = c + k * (d + 1) := by
          have : k = 2 * (k / 2) := by omega
          generalize k / 2 = j at this; subst this
          simp only [Nat.mul_add, Nat.mul_one]
          rw [Nat.mul_assoc]; omega
        rwa [e] at r

end Root
