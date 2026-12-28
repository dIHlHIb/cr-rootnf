/- SPDX-License-Identifier: MIT
   Copyright (c) 2026 dIHlHIb
   Developed with AI assistance. -/
import Root.Decide

/-! # Exact roots -/

namespace Root

set_option exponentiation.threshold 2000

theorem odd_part (m : Nat) (h : 0 < m) : ∃ o k, o % 2 = 1 ∧ m = o * 2 ^ k := by
  by_cases h2 : m % 2 = 1
  · exact ⟨m, 0, h2, by simp⟩
  · obtain ⟨o, k, ho, e⟩ := odd_part (m / 2) (by omega)
    refine ⟨o, k + 1, ho, ?_⟩
    rw [Nat.pow_succ, ← Nat.mul_assoc, ← e]; omega
termination_by m

theorem odd_dvd {o : Nat} (h : o % 2 = 1) {m : Nat} : ∀ k, o ∣ m * 2 ^ k → o ∣ m
  | 0, hd => by simpa using hd
  | k + 1, ⟨c, hc⟩ => by
    apply odd_dvd h k
    have h2 : (o * c) % 2 = 0 := by
      rw [← hc, Nat.pow_succ, ← Nat.mul_assoc]; omega
    have hc2 : c % 2 = 0 := by rw [Nat.mul_mod, h, Nat.one_mul, Nat.mod_mod] at h2; exact h2
    refine ⟨c / 2, Nat.eq_of_mul_eq_mul_right (by decide : 0 < 2) ?_⟩
    rw [Nat.mul_assoc, ← Nat.pow_succ, hc, Nat.mul_assoc]
    congr 1; omega

/-! ## Products of few significant bits are exact -/

variable {p : Nat} {a b : Endpoint}

theorem times_exact (hp : 1 ≤ p) (ha : Norm p a) (hb : Norm p b) {oa ob i j : Nat}
    (ea : a.sig = oa * 2 ^ i) (eb : b.sig = ob * 2 ^ j) (ho : oa * ob < 2 ^ (p - 1)) :
    times p true a b = times p false a b ∧ ∃ k, (times p false a b).sig = oa * ob * 2 ^ k := by
  obtain ⟨cut, q, s, hcut, hc, hq, hlt, hs, h0, _, _⟩ := times_spec hp false ha hb
  have et : a.sig * b.sig = oa * ob * 2 ^ (i + j) := by rw [ea, eb, Nat.pow_add]; ac_rfl
  have hle : cut ≤ i + j := by
    apply Classical.byContradiction; intro hn
    have h1 : 2 ^ (i + j) ≤ 2 ^ cut := Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : oa * ob * 2 ^ (i + j) < 2 ^ (p - 1) * 2 ^ cut :=
      Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right ho (two_pos _)) (Nat.mul_le_mul_left _ h1)
    omega
  have e2 : a.sig * b.sig = oa * ob * 2 ^ (i + j - cut) * 2 ^ cut := by
    have e : 2 ^ (i + j) = 2 ^ (i + j - cut) * 2 ^ cut := by
      rw [← Nat.pow_add, Nat.sub_add_cancel hle]
    rw [et, e, Nat.mul_assoc (oa * ob)]
  have hm : a.sig * b.sig % 2 ^ cut = 0 := by rw [e2, Nat.mul_mod_left]
  have hd : a.sig * b.sig / 2 ^ cut = oa * ob * 2 ^ (i + j - cut) := by
    rw [e2, Nat.mul_div_cancel _ (two_pos _)]
  constructor
  · rw [hcut] at hm
    simp only [times, hm]; rfl
  · refine ⟨i + j - cut, ?_⟩
    have hq2 : q = oa * ob * 2 ^ (i + j - cut) := by rw [hq, hd]; simp
    have : s = 0 := h0 (by rw [hq2, ← hd]; exact hlt)
    subst this
    rw [← hq2, ← hs]; simp

theorem powLoop_exact (hp : 1 ≤ p) (fuel : Nat) : ∀ (k : Nat) {a b : Endpoint} {oa ob i j : Nat},
    Norm p a → Norm p b → a.sig = oa * 2 ^ i → b.sig = ob * 2 ^ j → 0 < oa → 0 < ob →
    oa * ob ^ k < 2 ^ (p - 1) →
    (powLoop p fuel k (a, a) (b, b)).1 = (powLoop p fuel k (a, a) (b, b)).2 := by
  induction fuel with
  | zero => intros; rfl
  | succ fuel ih =>
    intro k a b oa ob i j ha hb ea eb pa pb h
    have norm : ∀ {x y : Endpoint}, Norm p x → Norm p y → Norm p (times p false x y) := by
      intro x y hx hy
      obtain ⟨_, _, _, _, _, _, _, _, _, _, r⟩ := times_spec hp false hx hy; exact r
    unfold powLoop
    by_cases h0 : k = 0
    · rw [if_pos h0]
    · rw [if_neg h0]
      have acc : ∃ a' o' i', (if k % 2 = 1 then (times p false a b, times p true a b) else (a, a)) =
          (a', a') ∧ Norm p a' ∧ a'.sig = o' * 2 ^ i' ∧ o' = oa * ob ^ (k % 2) := by
        by_cases hk : k % 2 = 1
        · have hle : oa * ob ≤ oa * ob ^ k :=
            Nat.mul_le_mul_left _ (by
              have := Nat.pow_le_pow_right pb (show 1 ≤ k by omega); rwa [Nat.pow_one] at this)
          obtain ⟨e, l, el⟩ := times_exact hp ha hb ea eb (by omega)
          exact ⟨times p false a b, _, l, by rw [if_pos hk, e], norm ha hb, el, by rw [hk, Nat.pow_one]⟩
        · exact ⟨a, oa, i, by rw [if_neg hk], ha, ea, by
            rw [show k % 2 = 0 by omega, Nat.pow_zero, Nat.mul_one]⟩
      obtain ⟨a', o', i', e1, na, ea', eo⟩ := acc
      simp only [e1]
      by_cases h1 : k / 2 = 0
      · rw [h1]; cases fuel <;> simp [powLoop]
      · have hle : ob * ob ≤ oa * ob ^ k := by
          have h2 := Nat.pow_le_pow_right pb (show 2 ≤ k by omega)
          rw [Nat.pow_two] at h2
          exact Nat.le_trans h2 (Nat.le_mul_of_pos_left _ pa)
        obtain ⟨e, l, el⟩ := times_exact hp hb hb eb eb (by omega)
        rw [e]
        refine ih (k / 2) na (norm hb hb) ea' el ?_ (Nat.mul_pos pb pb) ?_
        · rw [eo]; exact Nat.mul_pos pa (Nat.pow_pos pb)
        · rw [eo, Nat.mul_assoc, ← pow_half]; exact h

/-- The odd part of a word appears in its value and in its endpoints. -/
theorem word_odd {w : Nat} (hw : 2 ^ 52 ≤ w) : ∃ o x, o % 2 = 1 ∧ dval w = o * 2 ^ x ∧
    (∀ p, 53 ≤ p → ∃ i, (ofBits p w).sig = o * 2 ^ i) ∧ (w % 2 ^ 29 = 0 → o < 2 ^ 24) := by
  obtain ⟨o, k, ho, e⟩ := odd_part (2 ^ 52 + w % 2 ^ 52) (by omega)
  refine ⟨o, k + (w / 2 ^ 52 - 1), ho, ?_, fun p _ => ⟨k + (p - 53), ?_⟩, fun h => ?_⟩
  · unfold dval; rw [e, Nat.pow_add, Nat.mul_assoc]
  · show (2 ^ 52 + w % 2 ^ 52) * 2 ^ (p - 53) = _
    rw [e, Nat.pow_add, Nat.mul_assoc]
  · have e2 : 2 ^ 52 + w % 2 ^ 52 = (2 ^ 23 + w % 2 ^ 52 / 2 ^ 29) * 2 ^ 29 := by omega
    have hd : o ∣ (2 ^ 23 + w % 2 ^ 52 / 2 ^ 29) * 2 ^ 29 := ⟨2 ^ k, by rw [← e2, e]⟩
    have := Nat.le_of_dvd (by omega) (odd_dvd ho 29 hd)
    omega

variable {u w : Nat} {n : Int}

theorem sideAt_exact (hp : 53 ≤ p) (hn : n ≠ 0) (h0 : 0 < u) (h : u < 2 ^ 31) (hw : 2 ^ 52 ≤ w)
    (hN : n.natAbs < 2 ^ 33) (hb : ¬ Below u n (dval w) (2 ^ 1074))
    (ha : ¬ Above u n (dval w) (2 ^ 1074)) : sideAt p (widen u) n w = some 0 := by
  rw [below_iff] at hb; rw [above_iff] at ha
  have heq : dval w ^ n.natAbs * rhs u n = lhs u n * (2 ^ 1074) ^ n.natAbs := by omega
  have en := bounds_enc hp hn h0 h hw hN
  obtain ⟨hr, hr', hr0⟩ := refWord_spec hn h0 h
  obtain ⟨hs, hs'⟩ := startWord_spec hn h0 h
  obtain ⟨nr, er⟩ := ofBits_spec hp hr'
  rw [hr] at er
  have hp1 : 1 ≤ p := by omega
  -- The product of odd parts divides the odd part of the reference.
  obtain ⟨og, xg, og1, eg, sg, _⟩ := word_odd hw
  obtain ⟨os, xs, os1, es, ss, _⟩ := word_odd hs'
  obtain ⟨or, xr, or1, eor, _, lr⟩ := word_odd hr'
  have hodd : (os * og ^ n.natAbs) % 2 = 1 := by
    have : ∀ N, og ^ N % 2 = 1 := by
      intro N; induction N with
      | zero => rfl
      | succ N ih => rw [Nat.pow_succ, Nat.mul_mod, ih, og1]
    rw [Nat.mul_mod, this, os1]
  have hdvd : os * og ^ n.natAbs ∣ or * 2 ^ (xr + 1074 * n.natAbs) := by
    refine ⟨2 ^ (xs + xg * n.natAbs), ?_⟩
    calc or * 2 ^ (xr + 1074 * n.natAbs) = or * 2 ^ xr * (2 ^ 1074) ^ n.natAbs := by
          rw [Nat.pow_add, Nat.pow_mul, Nat.mul_assoc]
      _ = lhs u n * 2 ^ 925 * (2 ^ 1074) ^ n.natAbs := by rw [← eor, hr]
      _ = lhs u n * (2 ^ 1074) ^ n.natAbs * 2 ^ 925 := by rw [Nat.mul_right_comm]
      _ = dval w ^ n.natAbs * (rhs u n * 2 ^ 925) := by rw [← heq, Nat.mul_assoc]
      _ = (og * 2 ^ xg) ^ n.natAbs * (os * 2 ^ xs) := by rw [← hs, es, eg]
      _ = _ := by rw [Nat.mul_pow, ← Nat.pow_mul, Nat.pow_add]; ac_rfl
  have hlt : os * og ^ n.natAbs < 2 ^ (p - 1) := by
    have h1 := Nat.le_of_dvd (by omega) (odd_dvd hodd _ hdvd)
    have h2 := lr hr0
    have h3 : 2 ^ 24 ≤ 2 ^ (p - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  obtain ⟨i, ei⟩ := ss p hp
  obtain ⟨j, ej⟩ := sg p hp
  have same : (bounds p (widen u) n w).1 = (bounds p (widen u) n w).2 :=
    powLoop_exact hp1 33 _ (ofBits_spec hp hs').1 (ofBits_spec hp hw).1 ei ej (by omega) (by omega) hlt
  have pq : 0 < 2 ^ 1074 * (2 ^ 1074) ^ n.natAbs := Nat.mul_pos (two_pos _) (Nat.pow_pos (two_pos _))
  have c1 : (ofBits p (refWord (widen u) n)).lt (bounds p (widen u) n w).1 = false := by
    rw [Bool.eq_false_iff]; intro hl
    have := lt_right hp1 nr en.nlo er.ge en.lo (Nat.mul_pos (two_pos _) pq) hl
    rw [cross_left, cross_right, heq] at this
    exact Nat.lt_irrefl _ this
  have c2 : (bounds p (widen u) n w).2.lt (ofBits p (refWord (widen u) n)) = false := by
    rw [Bool.eq_false_iff]; intro hl
    have := lt_right hp1 en.nhi nr en.hi er.le (Nat.mul_pos pq (two_pos _)) hl
    rw [cross_left, cross_right, heq] at this
    exact Nat.lt_irrefl _ this
  rw [sideAt_eq, c2, c1, ← same, c1, same, c2]; rfl

end Root
