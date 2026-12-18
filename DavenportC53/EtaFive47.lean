/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.
Bridges the kernel-verified pure-Init certificates in `EtaFiveCert.lean`
(Lluís Eriksson, MIT) into Mathlib to prove unconditionally:
  `etaConstant 5 (Fin 3 → ZMod 5) ≤ 47` and
  `∀ k, 1 ≤ k → kDavenport k (Fin 3 → ZMod 5) ≤ 5 * k + 16` (`A(5) = 16`, `c(5) = 8`).
-/
module

public import DavenportC53.EtaFiveCert
public import DavenportC53.ReiherSq
public import DavenportC53.TwoPack
public import DavenportC53.SmallPrimes

@[expose] public section

namespace DavenportC53

private local instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

/-! ### Part 1: Bitmask Encoding & Soundness of `shift2D` and `shift3D` -/

private def idx2 (v : Fin 2 → ZMod 5) : ℕ :=
  (v 0).val * 5 + (v 1).val

private def idx3 (v : Fin 3 → ZMod 5) : ℕ :=
  (v 0).val * 25 + (v 1).val * 5 + (v 2).val

private lemma idx2_lt (v : Fin 2 → ZMod 5) : idx2 v < 25 := by
  have h0 : (v 0).val < 5 := (v 0).val_lt
  have h1 : (v 1).val < 5 := (v 1).val_lt
  unfold idx2; omega

private lemma idx3_lt (v : Fin 3 → ZMod 5) : idx3 v < 125 := by
  have h0 : (v 0).val < 5 := (v 0).val_lt
  have h1 : (v 1).val < 5 := (v 1).val_lt
  have h2 : (v 2).val < 5 := (v 2).val_lt
  unfold idx3; omega

private lemma idx2_inj {u v : Fin 2 → ZMod 5} (h : idx2 u = idx2 v) : u = v := by
  have hu0 : (u 0).val < 5 := (u 0).val_lt
  have hu1 : (u 1).val < 5 := (u 1).val_lt
  have hv0 : (v 0).val < 5 := (v 0).val_lt
  have hv1 : (v 1).val < 5 := (v 1).val_lt
  unfold idx2 at h
  funext i; fin_cases i
  · exact ZMod.val_injective 5 (by dsimp; omega)
  · exact ZMod.val_injective 5 (by dsimp; omega)

private lemma idx3_inj {u v : Fin 3 → ZMod 5} (h : idx3 u = idx3 v) : u = v := by
  have hu0 : (u 0).val < 5 := (u 0).val_lt
  have hu1 : (u 1).val < 5 := (u 1).val_lt
  have hu2 : (u 2).val < 5 := (u 2).val_lt
  have hv0 : (v 0).val < 5 := (v 0).val_lt
  have hv1 : (v 1).val < 5 := (v 1).val_lt
  have hv2 : (v 2).val < 5 := (v 2).val_lt
  unfold idx3 at h
  funext i; fin_cases i
  · exact ZMod.val_injective 5 (by dsimp; omega)
  · exact ZMod.val_injective 5 (by dsimp; omega)
  · exact ZMod.val_injective 5 (by dsimp; omega)

private lemma idx2_zero : idx2 (0 : Fin 2 → ZMod 5) = 0 := by
  simp [idx2]

private lemma idx3_zero : idx3 (0 : Fin 3 → ZMod 5) = 0 := by
  simp [idx3]

private lemma lo2_testBit :
    ∀ (k : Fin 25) (vy : Fin 5),
      (mask5_5 * ((1 <<< (5 - vy.val)) - 1)).testBit k.val = decide (k.val % 5 < 5 - vy.val) := by
  decide

private lemma hi2_testBit :
    ∀ (k : Fin 25) (vy : Fin 5),
      (mask5_5 * (((1 <<< vy.val) - 1) <<< (5 - vy.val))).testBit k.val =
        decide (5 - vy.val ≤ k.val % 5) := by
  decide

private lemma maskAll25_testBit :
    ∀ k : Fin 25, maskAll25.testBit k.val = true := by
  decide

private lemma lo2_lt : ∀ vy : Fin 5,
    mask5_5 * ((1 <<< (5 - vy.val)) - 1) < 2 ^ (25 - vy.val) := by decide

private lemma hi2_lt : ∀ vy : Fin 5,
    mask5_5 * (((1 <<< vy.val) - 1) <<< (5 - vy.val)) < 2 ^ 25 := by decide

private lemma maskAll25_lt : maskAll25 < 2 ^ 25 := by decide

private lemma shift2D_lt {m : ℕ} (hm : m < 2 ^ 25) (vx vy : ZMod 5) :
    shift2D m vx.val vy.val < 2 ^ 25 := by
  unfold shift2D
  have hvx : vx.val < 5 := vx.val_lt
  have hvy : vy.val < 5 := vy.val_lt
  set m1 :=
    if vy.val == 0 then m
    else
      let lo := mask5_5 * ((1 <<< (5 - vy.val)) - 1)
      let hi := mask5_5 * (((1 <<< vy.val) - 1) <<< (5 - vy.val))
      ((m &&& lo) <<< vy.val) ||| ((m &&& hi) >>> (5 - vy.val))
  have hm1 : m1 < 2 ^ 25 := by
    dsimp only [m1]
    split_ifs
    · exact hm
    · apply Nat.or_lt_two_pow
      · have hlo : m &&& (mask5_5 * ((1 <<< (5 - vy.val)) - 1)) < 2 ^ (25 - vy.val) :=
          Nat.and_lt_two_pow m (lo2_lt ⟨vy.val, hvy⟩)
        rw [Nat.shiftLeft_eq]
        have hmul := Nat.mul_lt_mul_of_pos_right hlo (Nat.two_pow_pos vy.val)
        simpa [← Nat.pow_add, show 25 - vy.val + vy.val = 25 by omega] using hmul
      · have hhi : m &&& (mask5_5 * (((1 <<< vy.val) - 1) <<< (5 - vy.val))) < 2 ^ 25 :=
          Nat.and_lt_two_pow m (hi2_lt ⟨vy.val, hvy⟩)
        exact lt_of_le_of_lt (Nat.shiftRight_le _ _) hhi
  change (if vx.val == 0 then m1 else ((m1 <<< (5 * vx.val)) ||| (m1 >>> (25 - 5 * vx.val))) &&& maskAll25) < 2 ^ 25
  split_ifs
  · exact hm1
  · exact Nat.and_lt_two_pow _ maskAll25_lt

private lemma shift2D_testBit {m : ℕ} (hm : m < 2 ^ 25) (v u : Fin 2 → ZMod 5) :
    (shift2D m (v 0).val (v 1).val).testBit (idx2 (u + v)) = m.testBit (idx2 u) := by
  set vx := (v 0).val
  set vy := (v 1).val
  set ux := (u 0).val
  set uy := (u 1).val
  have hvx : vx < 5 := (v 0).val_lt
  have hvy : vy < 5 := (v 1).val_lt
  have hux : ux < 5 := (u 0).val_lt
  have huy : uy < 5 := (u 1).val_lt
  have hidx_uv : idx2 (u + v) = ((ux + vx) % 5) * 5 + ((uy + vy) % 5) := by
    simp [idx2, ZMod.val_add, ux, uy, vx, vy]
  have hidx_u : idx2 u = ux * 5 + uy := rfl
  rw [hidx_uv, hidx_u]
  set m1 :=
    if vy == 0 then m
    else
      let lo := mask5_5 * ((1 <<< (5 - vy)) - 1)
      let hi := mask5_5 * (((1 <<< vy) - 1) <<< (5 - vy))
      ((m &&& lo) <<< vy) ||| ((m &&& hi) >>> (5 - vy))
  have hm1_lt : m1 < 2 ^ 25 := by
    dsimp only [m1]
    split_ifs
    · exact hm
    · apply Nat.or_lt_two_pow
      · have hlo : m &&& (mask5_5 * ((1 <<< (5 - vy)) - 1)) < 2 ^ (25 - vy) :=
          Nat.and_lt_two_pow m (lo2_lt ⟨vy, hvy⟩)
        rw [Nat.shiftLeft_eq]
        have hmul := Nat.mul_lt_mul_of_pos_right hlo (Nat.two_pow_pos vy)
        simpa [← Nat.pow_add, show 25 - vy + vy = 25 by omega] using hmul
      · exact lt_of_le_of_lt (Nat.shiftRight_le _ _) (Nat.and_lt_two_pow m (hi2_lt ⟨vy, hvy⟩))
  have hm1 : ∀ (ax : ℕ), ax < 5 →
      m1.testBit (ax * 5 + (uy + vy) % 5) = m.testBit (ax * 5 + uy) := by
    intro ax hax
    dsimp only [m1]
    by_cases hvy0 : vy = 0
    · simp [hvy0, Nat.mod_eq_of_lt huy]
    · have hvy_beq : (vy == 0) = false := beq_false_of_ne hvy0
      simp only [hvy_beq, Bool.false_eq_true, ↓reduceIte]
      simp only [Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_shiftRight, Nat.testBit_and]
      by_cases hsum : uy + vy < 5
      · rw [Nat.mod_eq_of_lt hsum]
        have hsub : ax * 5 + (uy + vy) - vy = ax * 5 + uy := by omega
        have hlo_t : (mask5_5 * ((1 <<< (5 - vy)) - 1)).testBit (ax * 5 + uy) = true := by
          rw [lo2_testBit ⟨ax * 5 + uy, by omega⟩ ⟨vy, hvy⟩]; simp only [decide_eq_true_eq]; omega
        have hhi_f :
            (mask5_5 * (((1 <<< vy) - 1) <<< (5 - vy))).testBit (5 - vy + (ax * 5 + (uy + vy))) = false := by
          by_cases hlt : 5 - vy + (ax * 5 + (uy + vy)) < 25
          · rw [hi2_testBit ⟨_, hlt⟩ ⟨vy, hvy⟩]; simp only [decide_eq_false_iff_not]; omega
          · exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (hi2_lt ⟨vy, hvy⟩)
              (Nat.pow_le_pow_right (by omega) (by omega)))
        simp [show vy ≤ ax * 5 + (uy + vy) by omega, hsub, hlo_t, hhi_f]
      · have hmod : (uy + vy) % 5 = uy + vy - 5 := by omega
        rw [hmod]
        have hhi_t : (mask5_5 * (((1 <<< vy) - 1) <<< (5 - vy))).testBit
            (5 - vy + (ax * 5 + (uy + vy - 5))) = true := by
          rw [hi2_testBit ⟨_, by omega⟩ ⟨vy, hvy⟩]; simp only [decide_eq_true_eq]; omega
        have hadd : 5 - vy + (ax * 5 + (uy + vy - 5)) = ax * 5 + uy := by omega
        have hlo_f : (decide (ax * 5 + (uy + vy - 5) ≥ vy) &&
            (m.testBit (ax * 5 + (uy + vy - 5) - vy) &&
              (mask5_5 * ((1 <<< (5 - vy)) - 1)).testBit (ax * 5 + (uy + vy - 5) - vy))) = false := by
          by_cases hge : ax * 5 + (uy + vy - 5) ≥ vy
          · have hlo' : (mask5_5 * ((1 <<< (5 - vy)) - 1)).testBit
                (ax * 5 + (uy + vy - 5) - vy) = false := by
              rw [lo2_testBit ⟨_, by omega⟩ ⟨vy, hvy⟩]; simp only [decide_eq_false_iff_not]; omega
            simp [hlo']
          · simp [hge]
        rw [hlo_f, Bool.false_or, hhi_t, Bool.and_true, hadd]
  have hdef : shift2D m vx vy =
      if vx == 0 then m1
      else ((m1 <<< (5 * vx)) ||| (m1 >>> (25 - 5 * vx))) &&& maskAll25 := rfl
  rw [hdef]
  by_cases hvx0 : vx = 0
  · simp [hvx0, Nat.mod_eq_of_lt hux, hm1 ux hux]
  · have hvx_beq : (vx == 0) = false := beq_false_of_ne hvx0
    simp only [hvx_beq, Bool.false_eq_true, ↓reduceIte]
    have hk_lt : ((ux + vx) % 5) * 5 + (uy + vy) % 5 < 25 := by omega
    simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_shiftRight,
      maskAll25_testBit ⟨_, hk_lt⟩, Bool.and_true]
    by_cases hsum : ux + vx < 5
    · rw [Nat.mod_eq_of_lt hsum]
      have hge : 5 * vx ≤ (ux + vx) * 5 + (uy + vy) % 5 := by omega
      have hsub : (ux + vx) * 5 + (uy + vy) % 5 - 5 * vx = ux * 5 + (uy + vy) % 5 := by omega
      have hhi_f : m1.testBit (25 - 5 * vx + ((ux + vx) * 5 + (uy + vy) % 5)) = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hm1_lt (Nat.pow_le_pow_right (by omega) (by omega)))
      simp [hge, hsub, hhi_f, hm1 ux hux]
    · have hmod : (ux + vx) % 5 = ux + vx - 5 := by omega
      rw [hmod]
      have hlt : ¬ (5 * vx ≤ (ux + vx - 5) * 5 + (uy + vy) % 5) := by omega
      have hadd : 25 - 5 * vx + ((ux + vx - 5) * 5 + (uy + vy) % 5) = ux * 5 + (uy + vy) % 5 := by omega
      simp [hlt, hadd, hm1 ux hux]

private lemma lo3z_testBit :
    ∀ (k : Fin 125) (vz : Fin 5),
      (mask5_25 * ((1 <<< (5 - vz.val)) - 1)).testBit k.val = decide (k.val % 5 < 5 - vz.val) := by
  decide

private lemma hi3z_testBit :
    ∀ (k : Fin 125) (vz : Fin 5),
      (mask5_25 * (((1 <<< vz.val) - 1) <<< (5 - vz.val))).testBit k.val =
        decide (5 - vz.val ≤ k.val % 5) := by
  decide

private lemma lo3y_testBit :
    ∀ (k : Fin 125) (vy : Fin 5),
      (mask25_5 * ((1 <<< (25 - 5 * vy.val)) - 1)).testBit k.val =
        decide (k.val % 25 < 25 - 5 * vy.val) := by
  decide

private lemma hi3y_testBit :
    ∀ (k : Fin 125) (vy : Fin 5),
      (mask25_5 * (((1 <<< (5 * vy.val)) - 1) <<< (25 - 5 * vy.val))).testBit k.val =
        decide (25 - 5 * vy.val ≤ k.val % 25) := by
  decide

private lemma maskAll125_testBit :
    ∀ k : Fin 125, maskAll125.testBit k.val = true := by
  decide

private lemma lo3z_lt : ∀ vz : Fin 5,
    mask5_25 * ((1 <<< (5 - vz.val)) - 1) < 2 ^ (125 - vz.val) := by decide

private lemma hi3z_lt : ∀ vz : Fin 5,
    mask5_25 * (((1 <<< vz.val) - 1) <<< (5 - vz.val)) < 2 ^ 125 := by decide

private lemma lo3y_lt : ∀ vy : Fin 5,
    mask25_5 * ((1 <<< (25 - 5 * vy.val)) - 1) < 2 ^ (125 - 5 * vy.val) := by decide

private lemma hi3y_lt : ∀ vy : Fin 5,
    mask25_5 * (((1 <<< (5 * vy.val)) - 1) <<< (25 - 5 * vy.val)) < 2 ^ 125 := by decide

private lemma maskAll125_lt : maskAll125 < 2 ^ 125 := by decide

private lemma shift3D_lt {m : ℕ} (hm : m < 2 ^ 125) (vx vy vz : ZMod 5) :
    shift3D m vx.val vy.val vz.val < 2 ^ 125 := by
  unfold shift3D
  have hvx : vx.val < 5 := vx.val_lt
  have hvy : vy.val < 5 := vy.val_lt
  have hvz : vz.val < 5 := vz.val_lt
  set m1 :=
    if vz.val == 0 then m
    else
      let lo := mask5_25 * ((1 <<< (5 - vz.val)) - 1)
      let hi := mask5_25 * (((1 <<< vz.val) - 1) <<< (5 - vz.val))
      ((m &&& lo) <<< vz.val) ||| ((m &&& hi) >>> (5 - vz.val))
  have hm1 : m1 < 2 ^ 125 := by
    dsimp only [m1]
    split_ifs
    · exact hm
    · apply Nat.or_lt_two_pow
      · have hlo : m &&& (mask5_25 * ((1 <<< (5 - vz.val)) - 1)) < 2 ^ (125 - vz.val) :=
          Nat.and_lt_two_pow m (lo3z_lt ⟨vz.val, hvz⟩)
        rw [Nat.shiftLeft_eq]
        have hmul := Nat.mul_lt_mul_of_pos_right hlo (Nat.two_pow_pos vz.val)
        simpa [← Nat.pow_add, show 125 - vz.val + vz.val = 125 by omega] using hmul
      · exact lt_of_le_of_lt (Nat.shiftRight_le _ _) (Nat.and_lt_two_pow m (hi3z_lt ⟨vz.val, hvz⟩))
  set m2 :=
    if vy.val == 0 then m1
    else
      let sy := 5 * vy.val
      let lo := mask25_5 * ((1 <<< (25 - sy)) - 1)
      let hi := mask25_5 * (((1 <<< sy) - 1) <<< (25 - sy))
      ((m1 &&& lo) <<< sy) ||| ((m1 &&& hi) >>> (25 - sy))
  have hm2 : m2 < 2 ^ 125 := by
    dsimp only [m2]
    split_ifs
    · exact hm1
    · apply Nat.or_lt_two_pow
      · have hlo : m1 &&& (mask25_5 * ((1 <<< (25 - 5 * vy.val)) - 1)) < 2 ^ (125 - 5 * vy.val) :=
          Nat.and_lt_two_pow m1 (lo3y_lt ⟨vy.val, hvy⟩)
        rw [Nat.shiftLeft_eq]
        have hmul := Nat.mul_lt_mul_of_pos_right hlo (Nat.two_pow_pos (5 * vy.val))
        simpa [← Nat.pow_add, show 125 - 5 * vy.val + 5 * vy.val = 125 by omega] using hmul
      · exact lt_of_le_of_lt (Nat.shiftRight_le _ _) (Nat.and_lt_two_pow m1 (hi3y_lt ⟨vy.val, hvy⟩))
  change (if vx.val == 0 then m2 else ((m2 <<< (25 * vx.val)) ||| (m2 >>> (125 - 25 * vx.val))) &&& maskAll125) < 2 ^ 125
  split_ifs
  · exact hm2
  · exact Nat.and_lt_two_pow _ maskAll125_lt

private lemma shift3D_testBit {m : ℕ} (hm : m < 2 ^ 125) (v u : Fin 3 → ZMod 5) :
    (shift3D m (v 0).val (v 1).val (v 2).val).testBit (idx3 (u + v)) = m.testBit (idx3 u) := by
  set vx := (v 0).val; set vy := (v 1).val; set vz := (v 2).val
  set ux := (u 0).val; set uy := (u 1).val; set uz := (u 2).val
  have hvx : vx < 5 := (v 0).val_lt; have hvy : vy < 5 := (v 1).val_lt; have hvz : vz < 5 := (v 2).val_lt
  have hux : ux < 5 := (u 0).val_lt; have huy : uy < 5 := (u 1).val_lt; have huz : uz < 5 := (u 2).val_lt
  have hidx_uv : idx3 (u + v) = ((ux + vx) % 5) * 25 + ((uy + vy) % 5) * 5 + (uz + vz) % 5 := by
    simp [idx3, ZMod.val_add, ux, uy, uz, vx, vy, vz]
  have hidx_u : idx3 u = ux * 25 + uy * 5 + uz := rfl
  rw [hidx_uv, hidx_u]
  set m1 :=
    if vz == 0 then m
    else
      let lo := mask5_25 * ((1 <<< (5 - vz)) - 1)
      let hi := mask5_25 * (((1 <<< vz) - 1) <<< (5 - vz))
      ((m &&& lo) <<< vz) ||| ((m &&& hi) >>> (5 - vz))
  have hm1_lt : m1 < 2 ^ 125 := by
    dsimp only [m1]; split_ifs
    · exact hm
    · apply Nat.or_lt_two_pow
      · have hlo := Nat.and_lt_two_pow m (lo3z_lt ⟨vz, hvz⟩)
        rw [Nat.shiftLeft_eq]
        simpa [← Nat.pow_add, show 125 - vz + vz = 125 by omega] using
          Nat.mul_lt_mul_of_pos_right hlo (Nat.two_pow_pos vz)
      · exact lt_of_le_of_lt (Nat.shiftRight_le _ _) (Nat.and_lt_two_pow m (hi3z_lt ⟨vz, hvz⟩))
  have hm1 : ∀ ax ay : ℕ, ax < 5 → ay < 5 →
      m1.testBit (ax * 25 + ay * 5 + (uz + vz) % 5) = m.testBit (ax * 25 + ay * 5 + uz) := by
    intro ax ay hax hay
    dsimp only [m1]
    by_cases hvz0 : vz = 0
    · simp [hvz0, Nat.mod_eq_of_lt huz]
    · have hb : (vz == 0) = false := beq_false_of_ne hvz0
      simp only [hb, Bool.false_eq_true, ↓reduceIte]
      simp only [Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_shiftRight, Nat.testBit_and]
      by_cases hsum : uz + vz < 5
      · rw [Nat.mod_eq_of_lt hsum]
        have hsub : ax * 25 + ay * 5 + (uz + vz) - vz = ax * 25 + ay * 5 + uz := by omega
        have hlo_t : (mask5_25 * ((1 <<< (5 - vz)) - 1)).testBit (ax * 25 + ay * 5 + uz) = true := by
          rw [lo3z_testBit ⟨_, by omega⟩ ⟨vz, hvz⟩]; simp only [decide_eq_true_eq]; omega
        have hhi_f : (mask5_25 * (((1 <<< vz) - 1) <<< (5 - vz))).testBit
            (5 - vz + (ax * 25 + ay * 5 + (uz + vz))) = false := by
          by_cases hlt : 5 - vz + (ax * 25 + ay * 5 + (uz + vz)) < 125
          · rw [hi3z_testBit ⟨_, hlt⟩ ⟨vz, hvz⟩]; simp only [decide_eq_false_iff_not]; omega
          · exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (hi3z_lt ⟨vz, hvz⟩)
              (Nat.pow_le_pow_right (by omega) (by omega)))
        simp [show vz ≤ ax * 25 + ay * 5 + (uz + vz) by omega, hsub, hlo_t, hhi_f]
      · have hmod : (uz + vz) % 5 = uz + vz - 5 := by omega
        rw [hmod]
        have hhi_t : (mask5_25 * (((1 <<< vz) - 1) <<< (5 - vz))).testBit
            (5 - vz + (ax * 25 + ay * 5 + (uz + vz - 5))) = true := by
          rw [hi3z_testBit ⟨_, by omega⟩ ⟨vz, hvz⟩]; simp only [decide_eq_true_eq]; omega
        have hadd : 5 - vz + (ax * 25 + ay * 5 + (uz + vz - 5)) = ax * 25 + ay * 5 + uz := by omega
        have hlo_f : (decide (ax * 25 + ay * 5 + (uz + vz - 5) ≥ vz) &&
            (m.testBit (ax * 25 + ay * 5 + (uz + vz - 5) - vz) &&
              (mask5_25 * ((1 <<< (5 - vz)) - 1)).testBit (ax * 25 + ay * 5 + (uz + vz - 5) - vz))) = false := by
          by_cases hge : ax * 25 + ay * 5 + (uz + vz - 5) ≥ vz
          · have hlo' : (mask5_25 * ((1 <<< (5 - vz)) - 1)).testBit
                (ax * 25 + ay * 5 + (uz + vz - 5) - vz) = false := by
              rw [lo3z_testBit ⟨_, by omega⟩ ⟨vz, hvz⟩]; simp only [decide_eq_false_iff_not]; omega
            simp [hlo']
          · simp [hge]
        rw [hlo_f, Bool.false_or, hhi_t, Bool.and_true, hadd]
  set m2 :=
    if vy == 0 then m1
    else
      let sy := 5 * vy
      let lo := mask25_5 * ((1 <<< (25 - sy)) - 1)
      let hi := mask25_5 * (((1 <<< sy) - 1) <<< (25 - sy))
      ((m1 &&& lo) <<< sy) ||| ((m1 &&& hi) >>> (25 - sy))
  have hm2_lt : m2 < 2 ^ 125 := by
    dsimp only [m2]; split_ifs
    · exact hm1_lt
    · apply Nat.or_lt_two_pow
      · have hlo := Nat.and_lt_two_pow m1 (lo3y_lt ⟨vy, hvy⟩)
        rw [Nat.shiftLeft_eq]
        simpa [← Nat.pow_add, show 125 - 5 * vy + 5 * vy = 125 by omega] using
          Nat.mul_lt_mul_of_pos_right hlo (Nat.two_pow_pos (5 * vy))
      · exact lt_of_le_of_lt (Nat.shiftRight_le _ _) (Nat.and_lt_two_pow m1 (hi3y_lt ⟨vy, hvy⟩))
  have hm2 : ∀ ax : ℕ, ax < 5 →
      m2.testBit (ax * 25 + ((uy + vy) % 5) * 5 + (uz + vz) % 5) =
        m.testBit (ax * 25 + uy * 5 + uz) := by
    intro ax hax
    rw [← hm1 ax uy hax huy]
    dsimp only [m2]
    by_cases hvy0 : vy = 0
    · simp [hvy0, Nat.mod_eq_of_lt huy]
    · have hb : (vy == 0) = false := beq_false_of_ne hvy0
      simp only [hb, Bool.false_eq_true, ↓reduceIte]
      simp only [Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_shiftRight, Nat.testBit_and]
      by_cases hsum : uy + vy < 5
      · rw [Nat.mod_eq_of_lt hsum]
        have hsub : ax * 25 + (uy + vy) * 5 + (uz + vz) % 5 - 5 * vy =
            ax * 25 + uy * 5 + (uz + vz) % 5 := by omega
        have hlo_t : (mask25_5 * ((1 <<< (25 - 5 * vy)) - 1)).testBit
            (ax * 25 + uy * 5 + (uz + vz) % 5) = true := by
          rw [lo3y_testBit ⟨_, by omega⟩ ⟨vy, hvy⟩]; simp only [decide_eq_true_eq]; omega
        have hhi_f : (mask25_5 * (((1 <<< (5 * vy)) - 1) <<< (25 - 5 * vy))).testBit
            (25 - 5 * vy + (ax * 25 + (uy + vy) * 5 + (uz + vz) % 5)) = false := by
          by_cases hlt : 25 - 5 * vy + (ax * 25 + (uy + vy) * 5 + (uz + vz) % 5) < 125
          · rw [hi3y_testBit ⟨_, hlt⟩ ⟨vy, hvy⟩]; simp only [decide_eq_false_iff_not]; omega
          · exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (hi3y_lt ⟨vy, hvy⟩)
              (Nat.pow_le_pow_right (by omega) (by omega)))
        simp [show 5 * vy ≤ ax * 25 + (uy + vy) * 5 + (uz + vz) % 5 by omega, hsub, hlo_t, hhi_f]
      · have hmod : (uy + vy) % 5 = uy + vy - 5 := by omega
        rw [hmod]
        have hhi_t : (mask25_5 * (((1 <<< (5 * vy)) - 1) <<< (25 - 5 * vy))).testBit
            (25 - 5 * vy + (ax * 25 + (uy + vy - 5) * 5 + (uz + vz) % 5)) = true := by
          rw [hi3y_testBit ⟨_, by omega⟩ ⟨vy, hvy⟩]; simp only [decide_eq_true_eq]; omega
        have hadd : 25 - 5 * vy + (ax * 25 + (uy + vy - 5) * 5 + (uz + vz) % 5) =
            ax * 25 + uy * 5 + (uz + vz) % 5 := by omega
        have hlo_f : (decide (ax * 25 + (uy + vy - 5) * 5 + (uz + vz) % 5 ≥ 5 * vy) &&
            (m1.testBit (ax * 25 + (uy + vy - 5) * 5 + (uz + vz) % 5 - 5 * vy) &&
              (mask25_5 * ((1 <<< (25 - 5 * vy)) - 1)).testBit
                (ax * 25 + (uy + vy - 5) * 5 + (uz + vz) % 5 - 5 * vy))) = false := by
          by_cases hge : ax * 25 + (uy + vy - 5) * 5 + (uz + vz) % 5 ≥ 5 * vy
          · have hlo' : (mask25_5 * ((1 <<< (25 - 5 * vy)) - 1)).testBit
                (ax * 25 + (uy + vy - 5) * 5 + (uz + vz) % 5 - 5 * vy) = false := by
              rw [lo3y_testBit ⟨_, by omega⟩ ⟨vy, hvy⟩]; simp only [decide_eq_false_iff_not]; omega
            simp [hlo']
          · simp [hge]
        rw [hlo_f, Bool.false_or, hhi_t, Bool.and_true, hadd]
  have hdef : shift3D m vx vy vz =
      if vx == 0 then m2
      else ((m2 <<< (25 * vx)) ||| (m2 >>> (125 - 25 * vx))) &&& maskAll125 := rfl
  rw [hdef]
  by_cases hvx0 : vx = 0
  · simp [hvx0, Nat.mod_eq_of_lt hux, hm2 ux hux]
  · have hb : (vx == 0) = false := beq_false_of_ne hvx0
    simp only [hb, Bool.false_eq_true, ↓reduceIte]
    have hk_lt : ((ux + vx) % 5) * 25 + ((uy + vy) % 5) * 5 + (uz + vz) % 5 < 125 := by omega
    simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_shiftRight,
      maskAll125_testBit ⟨_, hk_lt⟩, Bool.and_true]
    by_cases hsum : ux + vx < 5
    · rw [Nat.mod_eq_of_lt hsum]
      have hge : 25 * vx ≤ (ux + vx) * 25 + ((uy + vy) % 5) * 5 + (uz + vz) % 5 := by omega
      have hsub : (ux + vx) * 25 + ((uy + vy) % 5) * 5 + (uz + vz) % 5 - 25 * vx =
          ux * 25 + ((uy + vy) % 5) * 5 + (uz + vz) % 5 := by omega
      have hhi_f : m2.testBit (125 - 25 * vx + ((ux + vx) * 25 + ((uy + vy) % 5) * 5 + (uz + vz) % 5)) = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hm2_lt (Nat.pow_le_pow_right (by omega) (by omega)))
      simp [hge, hsub, hhi_f, hm2 ux hux]
    · have hmod : (ux + vx) % 5 = ux + vx - 5 := by omega
      rw [hmod]
      have hlt : ¬ (25 * vx ≤ (ux + vx - 5) * 25 + ((uy + vy) % 5) * 5 + (uz + vz) % 5) := by omega
      have hadd : 125 - 25 * vx + ((ux + vx - 5) * 25 + ((uy + vy) % 5) * 5 + (uz + vz) % 5) =
          ux * 25 + ((uy + vy) % 5) * 5 + (uz + vz) % 5 := by omega
      simp [hlt, hadd, hm2 ux hux]

/-! ### Part 2: Multiset Short-Zero-Free Predicate & `DP5` Soundness (2D & 3D) -/

private def IsSZF {G : Type*} [AddCommMonoid G] (M : Multiset G) : Prop :=
  ∀ s : Multiset G, s ≤ M → 1 ≤ s.card → s.card ≤ 5 → s.sum ≠ 0

private lemma isSZF_of_le {G : Type*} [AddCommMonoid G] {M₁ M₂ : Multiset G}
    (h : M₁ ≤ M₂) (h2 : IsSZF M₂) : IsSZF M₁ :=
  fun s hs => h2 s (hs.trans h)

private lemma isSZF_map_addEquiv {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (e : G ≃+ H) {M : Multiset G} (hM : IsSZF M) : IsSZF (M.map e) := by
  intro s hs h1 h5 hsum
  have hse : s = (s.map e.symm).map e := by
    rw [Multiset.map_map]
    simp
  have hle : s.map e.symm ≤ M := by
    have h1' := Multiset.map_le_map (f := e.symm) hs
    rw [Multiset.map_map] at h1'
    simpa using h1'
  have hsum0 : (s.map e.symm).sum = 0 := by
    have := map_multiset_sum e.symm s
    rw [hsum, map_zero] at this
    exact this.symm
  exact hM (s.map e.symm) hle (by simpa using h1) (by simpa using h5) hsum0

private lemma multiset_exists_le_of_le_map {α β : Type*} [DecidableEq β]
    {f : α → β} {M : Multiset α} {s : Multiset β} (hs : s ≤ M.map f) :
    ∃ t ≤ M, t.map f = s := by
  induction M using Multiset.induction_on generalizing s with
  | empty =>
    simp only [Multiset.map_zero, Multiset.le_zero] at hs
    exact ⟨0, le_rfl, by simp [hs]⟩
  | cons a M ih =>
    rw [Multiset.map_cons] at hs
    by_cases hmem : f a ∈ s
    · have hs' : s.erase (f a) ≤ M.map f :=
        (Multiset.cons_le_cons_iff (f a)).mp (by rwa [Multiset.cons_erase hmem])
      obtain ⟨t, ht, hteq⟩ := ih hs'
      exact ⟨a ::ₘ t, Multiset.cons_le_cons a ht, by rw [Multiset.map_cons, hteq, Multiset.cons_erase hmem]⟩
    · have hs' : s ≤ M.map f := by
        rw [Multiset.le_iff_count]; intro b
        by_cases hb : b = f a
        · subst hb; simp [Multiset.count_eq_zero.mpr hmem]
        · have := Multiset.le_iff_count.mp hs b; simpa [Multiset.count_cons, hb] using this
      obtain ⟨t, ht, hteq⟩ := ih hs'
      exact ⟨t, ht.trans (Multiset.le_cons_self M a), hteq⟩

private lemma sub_cons_iff {G : Type*} [AddCommGroup G] [DecidableEq G]
    {v w : G} {M : Multiset G} {k : ℕ} (hk : 1 ≤ k) :
    (∃ s ≤ v ::ₘ M, s.card = k ∧ s.sum = w) ↔
      (∃ s ≤ M, s.card = k ∧ s.sum = w) ∨
      (∃ s ≤ M, s.card = k - 1 ∧ s.sum = w - v) := by
  constructor
  · rintro ⟨s, hs, hcard, hsum⟩
    by_cases hv : v ∈ s
    · right
      refine ⟨s.erase v, ?_, ?_, ?_⟩
      · exact (Multiset.cons_le_cons_iff v).mp (by rwa [Multiset.cons_erase hv])
      · rw [Multiset.card_erase_of_mem hv, hcard]; rfl
      · have hsum' : v + (s.erase v).sum = s.sum := by
          rw [← Multiset.sum_cons, Multiset.cons_erase hv]
        rw [hsum] at hsum'
        exact eq_sub_of_add_eq' hsum'
    · left
      refine ⟨s, Multiset.le_iff_count.mpr fun a => ?_, hcard, hsum⟩
      by_cases ha : a = v
      · subst ha; simp [Multiset.count_eq_zero.mpr hv]
      · have hcnt := Multiset.le_iff_count.mp hs a
        simpa [Multiset.count_cons, ha] using hcnt
  · rintro (⟨s, hs, hcard, hsum⟩ | ⟨s, hs, hcard, hsum⟩)
    · exact ⟨s, hs.trans (Multiset.le_cons_self M v), hcard, hsum⟩
    · refine ⟨v ::ₘ s, Multiset.cons_le_cons v hs, ?_, ?_⟩
      · rw [Multiset.card_cons, hcard]; omega
      · rw [Multiset.sum_cons, hsum]; abel

private lemma and_one_ne_zero_iff (n : ℕ) : ((n &&& 1) != 0) = n.testBit 0 := by
  rw [Nat.and_one_is_mod, Nat.testBit_zero]
  have hlt : n % 2 < 2 := Nat.mod_lt n (by omega)
  interval_cases (n % 2) <;> decide

private lemma one_testBit_eq_zero (k : ℕ) : (1 : ℕ).testBit k = (k == 0) := by
  cases k with
  | zero => decide
  | succ n => simp [Nat.testBit_succ]

private structure DPValid2D (M : Multiset (Fin 2 → ZMod 5)) (dp : DP5) : Prop where
  lt1 : dp.d1 < 2 ^ 25
  lt2 : dp.d2 < 2 ^ 25
  lt3 : dp.d3 < 2 ^ 25
  lt4 : dp.d4 < 2 ^ 25
  lt5 : dp.d5 < 2 ^ 25
  h1 : ∀ w, dp.d1.testBit (idx2 w) = true ↔ ∃ s ≤ M, s.card = 1 ∧ s.sum = w
  h2 : ∀ w, dp.d2.testBit (idx2 w) = true ↔ ∃ s ≤ M, s.card = 2 ∧ s.sum = w
  h3 : ∀ w, dp.d3.testBit (idx2 w) = true ↔ ∃ s ≤ M, s.card = 3 ∧ s.sum = w
  h4 : ∀ w, dp.d4.testBit (idx2 w) = true ↔ ∃ s ≤ M, s.card = 4 ∧ s.sum = w
  h5 : ∀ w, dp.d5.testBit (idx2 w) = true ↔ ∃ s ≤ M, s.card = 5 ∧ s.sum = w

private lemma dpValid2D_init : DPValid2D 0 dp5Init := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · intro w
    simp only [dp5Init, Nat.zero_testBit, Bool.false_eq_true, false_iff, not_exists, not_and]
    intro s hs hcard
    have := Multiset.le_zero.mp hs
    subst this; simp at hcard

private lemma addVec2D_sound {M : Multiset (Fin 2 → ZMod 5)} {dp : DP5} {v : Fin 2 → ZMod 5}
    (hdp : DPValid2D M dp) (hszf : IsSZF (v ::ₘ M)) :
    ∃ dp', addVec2D dp (v 0).val (v 1).val = some dp' ∧ DPValid2D (v ::ₘ M) dp' := by
  unfold addVec2D
  set d5' := dp.d5 ||| shift2D dp.d4 (v 0).val (v 1).val
  set d4' := dp.d4 ||| shift2D dp.d3 (v 0).val (v 1).val
  set d3' := dp.d3 ||| shift2D dp.d2 (v 0).val (v 1).val
  set d2' := dp.d2 ||| shift2D dp.d1 (v 0).val (v 1).val
  set d1' := dp.d1 ||| shift2D 1 (v 0).val (v 1).val
  have h1' : ∀ w, d1'.testBit (idx2 w) = true ↔ ∃ s ≤ v ::ₘ M, s.card = 1 ∧ s.sum = w := by
    intro w
    have hsh : (shift2D 1 (v 0).val (v 1).val).testBit (idx2 w) = (1 : ℕ).testBit (idx2 (w - v)) := by
      have := shift2D_testBit (by decide : (1 : ℕ) < 2 ^ 25) v (w - v)
      simpa [sub_add_cancel] using this
    simp only [d1', Nat.testBit_or, Bool.or_eq_true, hdp.h1, hsh, one_testBit_eq_zero, beq_iff_eq]
    rw [sub_cons_iff (by omega)]
    constructor
    · rintro (h | h)
      · exact Or.inl h
      · right; refine ⟨0, Multiset.zero_le M, rfl, ?_⟩
        rw [Multiset.sum_zero]
        have : w - v = 0 := idx2_inj (by rw [h, idx2_zero])
        exact this.symm
    · rintro (h | ⟨s, _, hc, hs⟩)
      · exact Or.inl h
      · right
        have hs0 : s = 0 := Multiset.card_eq_zero.mp hc
        subst hs0; simp at hs
        rw [← hs, idx2_zero]
  have hstep : ∀ {dprev dcur : ℕ} {k : ℕ}, dprev < 2 ^ 25 → 2 ≤ k →
      (∀ w, dprev.testBit (idx2 w) = true ↔ ∃ s ≤ M, s.card = k - 1 ∧ s.sum = w) →
      (∀ w, dcur.testBit (idx2 w) = true ↔ ∃ s ≤ M, s.card = k ∧ s.sum = w) →
      ∀ w, (dcur ||| shift2D dprev (v 0).val (v 1).val).testBit (idx2 w) = true ↔
        ∃ s ≤ v ::ₘ M, s.card = k ∧ s.sum = w := by
    intro dprev dcur k hlt hk hp hc w
    have hsh : (shift2D dprev (v 0).val (v 1).val).testBit (idx2 w) = dprev.testBit (idx2 (w - v)) := by
      have := shift2D_testBit hlt v (w - v)
      simpa [sub_add_cancel] using this
    simp only [Nat.testBit_or, Bool.or_eq_true, hc, hsh, hp]
    exact (sub_cons_iff (by omega)).symm
  have h2' := hstep hdp.lt1 (by omega) hdp.h1 hdp.h2
  have h3' := hstep hdp.lt2 (by omega) hdp.h2 hdp.h3
  have h4' := hstep hdp.lt3 (by omega) hdp.h3 hdp.h4
  have h5' := hstep hdp.lt4 (by omega) hdp.h4 hdp.h5
  have hzero : (((d1' ||| d2' ||| d3' ||| d4' ||| d5') &&& 1) != 0) = false := by
    rw [and_one_ne_zero_iff]
    simp only [Nat.testBit_or, Bool.or_eq_false_iff]
    have hf : ∀ (d k : ℕ), 1 ≤ k → k ≤ 5 →
        (d.testBit 0 = true ↔ ∃ s ≤ v ::ₘ M, s.card = k ∧ s.sum = 0) → d.testBit 0 = false := by
      intro d k hk1 hk5 hiff
      cases hd : d.testBit 0
      · rfl
      · obtain ⟨s, hs, hc, hsum⟩ := hiff.mp hd
        exact absurd hsum (hszf s hs (by omega) (by omega))
    refine ⟨⟨⟨⟨hf d1' 1 (by omega) (by omega) (by have := h1' 0; rw [idx2_zero] at this; exact this),
               hf d2' 2 (by omega) (by omega) (by have := h2' 0; rw [idx2_zero] at this; exact this)⟩,
               hf d3' 3 (by omega) (by omega) (by have := h3' 0; rw [idx2_zero] at this; exact this)⟩,
               hf d4' 4 (by omega) (by omega) (by have := h4' 0; rw [idx2_zero] at this; exact this)⟩,
               hf d5' 5 (by omega) (by omega) (by have := h5' 0; rw [idx2_zero] at this; exact this)⟩
  simp only [hzero, Bool.false_eq_true, ↓reduceIte]
  refine ⟨⟨d1', d2', d3', d4', d5'⟩, rfl, ?_⟩
  exact ⟨Nat.or_lt_two_pow hdp.lt1 (shift2D_lt (by decide) _ _),
         Nat.or_lt_two_pow hdp.lt2 (shift2D_lt hdp.lt1 _ _),
         Nat.or_lt_two_pow hdp.lt3 (shift2D_lt hdp.lt2 _ _),
         Nat.or_lt_two_pow hdp.lt4 (shift2D_lt hdp.lt3 _ _),
         Nat.or_lt_two_pow hdp.lt5 (shift2D_lt hdp.lt4 _ _),
         h1', h2', h3', h4', h5'⟩

private lemma addList2D_sound (vs : List (Fin 2 → ZMod 5)) :
    ∀ {M : Multiset (Fin 2 → ZMod 5)} {dp : DP5},
      DPValid2D M dp → IsSZF ((vs : Multiset (Fin 2 → ZMod 5)) + M) →
      ∃ dp', addList2D dp (vs.map fun v => ((v 0).val, (v 1).val)) = some dp' ∧
        DPValid2D ((vs : Multiset (Fin 2 → ZMod 5)) + M) dp' := by
  induction vs with
  | nil =>
    intro M dp hdp _
    exact ⟨dp, rfl, by simpa using hdp⟩
  | cons v rest ih =>
    intro M dp hdp hszf
    have hcons : ((v :: rest : List _) : Multiset _) + M = (rest : Multiset _) + (v ::ₘ M) := by
      change (v ::ₘ (rest : Multiset _)) + M = (rest : Multiset _) + (v ::ₘ M)
      rw [Multiset.cons_add, ← Multiset.add_cons]
    rw [hcons] at hszf ⊢
    have hszf1 : IsSZF (v ::ₘ M) := isSZF_of_le (Multiset.le_add_left _ _) hszf
    obtain ⟨dp1, hadd1, hdp1⟩ := addVec2D_sound hdp hszf1
    simp only [List.map_cons, addList2D, hadd1]
    exact ih hdp1 hszf

private structure DPValid3D (M : Multiset (Fin 3 → ZMod 5)) (dp : DP5) : Prop where
  lt1 : dp.d1 < 2 ^ 125
  lt2 : dp.d2 < 2 ^ 125
  lt3 : dp.d3 < 2 ^ 125
  lt4 : dp.d4 < 2 ^ 125
  lt5 : dp.d5 < 2 ^ 125
  h1 : ∀ w, dp.d1.testBit (idx3 w) = true ↔ ∃ s ≤ M, s.card = 1 ∧ s.sum = w
  h2 : ∀ w, dp.d2.testBit (idx3 w) = true ↔ ∃ s ≤ M, s.card = 2 ∧ s.sum = w
  h3 : ∀ w, dp.d3.testBit (idx3 w) = true ↔ ∃ s ≤ M, s.card = 3 ∧ s.sum = w
  h4 : ∀ w, dp.d4.testBit (idx3 w) = true ↔ ∃ s ≤ M, s.card = 4 ∧ s.sum = w
  h5 : ∀ w, dp.d5.testBit (idx3 w) = true ↔ ∃ s ≤ M, s.card = 5 ∧ s.sum = w

private lemma dpValid3D_init : DPValid3D 0 dp5Init := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · intro w
    simp only [dp5Init, Nat.zero_testBit, Bool.false_eq_true, false_iff, not_exists, not_and]
    intro s hs hcard
    have := Multiset.le_zero.mp hs
    subst this; simp at hcard

private lemma addVec3D_sound {M : Multiset (Fin 3 → ZMod 5)} {dp : DP5} {v : Fin 3 → ZMod 5}
    (hdp : DPValid3D M dp) (hszf : IsSZF (v ::ₘ M)) :
    ∃ dp', addVec3D dp (v 0).val (v 1).val (v 2).val = some dp' ∧ DPValid3D (v ::ₘ M) dp' := by
  unfold addVec3D
  set d5' := dp.d5 ||| shift3D dp.d4 (v 0).val (v 1).val (v 2).val
  set d4' := dp.d4 ||| shift3D dp.d3 (v 0).val (v 1).val (v 2).val
  set d3' := dp.d3 ||| shift3D dp.d2 (v 0).val (v 1).val (v 2).val
  set d2' := dp.d2 ||| shift3D dp.d1 (v 0).val (v 1).val (v 2).val
  set d1' := dp.d1 ||| shift3D 1 (v 0).val (v 1).val (v 2).val
  have h1' : ∀ w, d1'.testBit (idx3 w) = true ↔ ∃ s ≤ v ::ₘ M, s.card = 1 ∧ s.sum = w := by
    intro w
    have hsh : (shift3D 1 (v 0).val (v 1).val (v 2).val).testBit (idx3 w) =
        (1 : ℕ).testBit (idx3 (w - v)) := by
      have := shift3D_testBit (by decide : (1 : ℕ) < 2 ^ 125) v (w - v)
      simpa [sub_add_cancel] using this
    simp only [d1', Nat.testBit_or, Bool.or_eq_true, hdp.h1, hsh, one_testBit_eq_zero, beq_iff_eq]
    rw [sub_cons_iff (by omega)]
    constructor
    · rintro (h | h)
      · exact Or.inl h
      · right; refine ⟨0, Multiset.zero_le M, rfl, ?_⟩
        rw [Multiset.sum_zero]
        have : w - v = 0 := idx3_inj (by rw [h, idx3_zero])
        exact this.symm
    · rintro (h | ⟨s, _, hc, hs⟩)
      · exact Or.inl h
      · right
        have hs0 : s = 0 := Multiset.card_eq_zero.mp hc
        subst hs0; simp at hs
        rw [← hs, idx3_zero]
  have hstep : ∀ {dprev dcur : ℕ} {k : ℕ}, dprev < 2 ^ 125 → 2 ≤ k →
      (∀ w, dprev.testBit (idx3 w) = true ↔ ∃ s ≤ M, s.card = k - 1 ∧ s.sum = w) →
      (∀ w, dcur.testBit (idx3 w) = true ↔ ∃ s ≤ M, s.card = k ∧ s.sum = w) →
      ∀ w, (dcur ||| shift3D dprev (v 0).val (v 1).val (v 2).val).testBit (idx3 w) = true ↔
        ∃ s ≤ v ::ₘ M, s.card = k ∧ s.sum = w := by
    intro dprev dcur k hlt hk hp hc w
    have hsh : (shift3D dprev (v 0).val (v 1).val (v 2).val).testBit (idx3 w) =
        dprev.testBit (idx3 (w - v)) := by
      have := shift3D_testBit hlt v (w - v)
      simpa [sub_add_cancel] using this
    simp only [Nat.testBit_or, Bool.or_eq_true, hc, hsh, hp]
    exact (sub_cons_iff (by omega)).symm
  have h2' := hstep hdp.lt1 (by omega) hdp.h1 hdp.h2
  have h3' := hstep hdp.lt2 (by omega) hdp.h2 hdp.h3
  have h4' := hstep hdp.lt3 (by omega) hdp.h3 hdp.h4
  have h5' := hstep hdp.lt4 (by omega) hdp.h4 hdp.h5
  have hzero : (((d1' ||| d2' ||| d3' ||| d4' ||| d5') &&& 1) != 0) = false := by
    rw [and_one_ne_zero_iff]
    simp only [Nat.testBit_or, Bool.or_eq_false_iff]
    have hf : ∀ (d k : ℕ), 1 ≤ k → k ≤ 5 →
        (d.testBit 0 = true ↔ ∃ s ≤ v ::ₘ M, s.card = k ∧ s.sum = 0) → d.testBit 0 = false := by
      intro d k hk1 hk5 hiff
      cases hd : d.testBit 0
      · rfl
      · obtain ⟨s, hs, hc, hsum⟩ := hiff.mp hd
        exact absurd hsum (hszf s hs (by omega) (by omega))
    refine ⟨⟨⟨⟨hf d1' 1 (by omega) (by omega) (by have := h1' 0; rw [idx3_zero] at this; exact this),
               hf d2' 2 (by omega) (by omega) (by have := h2' 0; rw [idx3_zero] at this; exact this)⟩,
               hf d3' 3 (by omega) (by omega) (by have := h3' 0; rw [idx3_zero] at this; exact this)⟩,
               hf d4' 4 (by omega) (by omega) (by have := h4' 0; rw [idx3_zero] at this; exact this)⟩,
               hf d5' 5 (by omega) (by omega) (by have := h5' 0; rw [idx3_zero] at this; exact this)⟩
  simp only [hzero, Bool.false_eq_true, ↓reduceIte]
  refine ⟨⟨d1', d2', d3', d4', d5'⟩, rfl, ?_⟩
  exact ⟨Nat.or_lt_two_pow hdp.lt1 (shift3D_lt (by decide) _ _ _),
         Nat.or_lt_two_pow hdp.lt2 (shift3D_lt hdp.lt1 _ _ _),
         Nat.or_lt_two_pow hdp.lt3 (shift3D_lt hdp.lt2 _ _ _),
         Nat.or_lt_two_pow hdp.lt4 (shift3D_lt hdp.lt3 _ _ _),
         Nat.or_lt_two_pow hdp.lt5 (shift3D_lt hdp.lt4 _ _ _),
         h1', h2', h3', h4', h5'⟩

private lemma addMult4_3D_sound {M : Multiset (Fin 3 → ZMod 5)} {dp : DP5} {v : Fin 3 → ZMod 5}
    (hdp : DPValid3D M dp) (hszf : IsSZF (Multiset.replicate 4 v + M)) :
    ∃ dp', addMult4_3D dp (v 0).val (v 1).val (v 2).val = some dp' ∧
      DPValid3D (Multiset.replicate 4 v + M) dp' := by
  have hrep : Multiset.replicate 4 v + M = v ::ₘ v ::ₘ v ::ₘ v ::ₘ M := by
    simp [Multiset.replicate_succ]
  rw [hrep] at hszf ⊢
  obtain ⟨d1, ha1, hv1⟩ := addVec3D_sound hdp
    (isSZF_of_le (Multiset.cons_le_cons v (Multiset.le_cons_self _ _ |>.trans
      (Multiset.le_cons_self _ _ |>.trans (Multiset.le_cons_self _ _)))) hszf)
  obtain ⟨d2, ha2, hv2⟩ := addVec3D_sound hv1
    (isSZF_of_le (Multiset.cons_le_cons v (Multiset.cons_le_cons v
      (Multiset.le_cons_self _ _ |>.trans (Multiset.le_cons_self _ _)))) hszf)
  obtain ⟨d3, ha3, hv3⟩ := addVec3D_sound hv2
    (isSZF_of_le (Multiset.cons_le_cons v (Multiset.cons_le_cons v
      (Multiset.cons_le_cons v (Multiset.le_cons_self _ _)))) hszf)
  obtain ⟨d4, ha4, hv4⟩ := addVec3D_sound hv3 hszf
  refine ⟨d4, ?_, hv4⟩
  simp [addMult4_3D, ha1, ha2, ha3, ha4]

private lemma zmod5_neg_val (x : ZMod 5) : (-x).val = (5 - x.val) % 5 := by
  fin_cases x <;> decide

private lemma zmod5_neg_mul_val (c : ℕ) (x : ZMod 5) :
    (-(c • x)).val = (5 - (c * x.val) % 5) % 5 := by
  have h : (c • x).val = (c * x.val) % 5 := by
    rw [nsmul_eq_mul, ZMod.val_mul, ZMod.val_natCast]
    simp [Nat.mod_mul_mod]
  rw [zmod5_neg_val, h]

private lemma and_pow_two_eq_zero_iff (m k : ℕ) : (m &&& (1 <<< k)) == 0 ↔ m.testBit k = false := by
  simp only [beq_iff_eq, Nat.shiftLeft_eq, one_mul]
  constructor
  · intro h
    have ht := congrArg (fun n => n.testBit k) h
    simp only [Nat.testBit_and, Nat.testBit_two_pow_self, Bool.and_true, Nat.zero_testBit] at ht
    exact ht
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
    by_cases hik : k = i
    · subst hik; simp [h]
    · simp [hik]

private lemma okMult4_3D_sound {M : Multiset (Fin 3 → ZMod 5)} {dp : DP5} {v : Fin 3 → ZMod 5}
    (hdp : DPValid3D M dp) (hszf : IsSZF (Multiset.replicate 4 v + M)) :
    okMult4_3D dp (v 0).val (v 1).val (v 2).val = true := by
  unfold okMult4_3D
  simp only [Bool.and_eq_true, and_pow_two_eq_zero_iff, Nat.testBit_or, Bool.or_eq_false_iff]
  have hidx_neg : ∀ c : ℕ,
      ((5 - (c * (v 0).val) % 5) % 5) * 25 +
      ((5 - (c * (v 1).val) % 5) % 5) * 5 +
      ((5 - (c * (v 2).val) % 5) % 5) = idx3 (-(c • v)) := by
    intro c
    simp only [idx3, Pi.neg_apply, Pi.smul_apply, zmod5_neg_mul_val]
  have hidx_neg1 :
      ((5 - (v 0).val) % 5) * 25 + ((5 - (v 1).val) % 5) * 5 + ((5 - (v 2).val) % 5) = idx3 (-v) := by
    simp only [idx3, Pi.neg_apply, zmod5_neg_val]
  rw [hidx_neg1, hidx_neg 2, hidx_neg 3, hidx_neg 4]
  have hno0 : ∀ c : ℕ, 1 ≤ c → c ≤ 4 → (1 : ℕ).testBit (idx3 (-(c • v))) = false := by
    intro c hc1 hc4
    rw [one_testBit_eq_zero, beq_eq_false_iff_ne]
    intro h0
    have hv0 : -(c • v) = 0 := idx3_inj (by rw [h0, idx3_zero])
    have hc0 : c • v = 0 := neg_eq_zero.mp hv0
    have hle : Multiset.replicate c v ≤ Multiset.replicate 4 v + M :=
      ((Multiset.replicate_le_replicate v).mpr hc4).trans (Multiset.le_add_right _ _)
    exact hszf (Multiset.replicate c v) hle (by simp [hc1]) (by simp; omega) (by simp [hc0])
  have hno : ∀ (c k : ℕ) (d : ℕ), 1 ≤ c → c ≤ 4 → 1 ≤ k → c + k ≤ 5 →
      (d.testBit (idx3 (-(c • v))) = true ↔ ∃ s ≤ M, s.card = k ∧ s.sum = -(c • v)) →
      d.testBit (idx3 (-(c • v))) = false := by
    intro c k d hc1 hc4 hk1 hck hiff
    cases hd : d.testBit (idx3 (-(c • v)))
    · rfl
    · obtain ⟨s, hs, hcard, hsum⟩ := hiff.mp hd
      have hle : Multiset.replicate c v + s ≤ Multiset.replicate 4 v + M :=
        add_le_add ((Multiset.replicate_le_replicate v).mpr hc4) hs
      have hsum0 : (Multiset.replicate c v + s).sum = 0 := by
        rw [Multiset.sum_add, Multiset.sum_replicate, hsum, add_neg_cancel]
      exact absurd hsum0 (hszf _ hle (by rw [Multiset.card_add, Multiset.card_replicate]; omega)
        (by rw [Multiset.card_add, Multiset.card_replicate, hcard]; omega))
  refine ⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩⟩, ⟨⟨?_, ?_⟩, ?_⟩⟩, ⟨?_, ?_⟩⟩
  · simpa using hno0 1 (by omega) (by omega)
  · simpa using hno 1 1 dp.d1 (by omega) (by omega) (by omega) (by omega) (by simpa using hdp.h1 (-v))
  · simpa using hno 1 2 dp.d2 (by omega) (by omega) (by omega) (by omega) (by simpa using hdp.h2 (-v))
  · simpa using hno 1 3 dp.d3 (by omega) (by omega) (by omega) (by omega) (by simpa using hdp.h3 (-v))
  · simpa using hno 1 4 dp.d4 (by omega) (by omega) (by omega) (by omega) (by simpa using hdp.h4 (-v))
  · exact hno0 2 (by omega) (by omega)
  · exact hno 2 1 dp.d1 (by omega) (by omega) (by omega) (by omega) (hdp.h1 _)
  · exact hno 2 2 dp.d2 (by omega) (by omega) (by omega) (by omega) (hdp.h2 _)
  · exact hno 2 3 dp.d3 (by omega) (by omega) (by omega) (by omega) (hdp.h3 _)
  · exact hno0 3 (by omega) (by omega)
  · exact hno 3 1 dp.d1 (by omega) (by omega) (by omega) (by omega) (hdp.h1 _)
  · exact hno 3 2 dp.d2 (by omega) (by omega) (by omega) (by omega) (hdp.h2 _)
  · exact hno0 4 (by omega) (by omega)
  · exact hno 4 1 dp.d1 (by omega) (by omega) (by omega) (by omega) (hdp.h1 _)

private def enc3 (v : Fin 3 → ZMod 5) : ℕ × ℕ × ℕ :=
  ((v 0).val, (v 1).val, (v 2).val)

private lemma enc3_inj {u v : Fin 3 → ZMod 5} (h : enc3 u = enc3 v) : u = v := by
  apply idx3_inj
  simp only [enc3, Prod.mk.injEq] at h
  simp [idx3, h.1, h.2.1, h.2.2]

private lemma enc3_mem_allPts3D {v : Fin 3 → ZMod 5} (hv : v ≠ 0) :
    enc3 v ∈ allPts3D := by
  unfold allPts3D
  rw [List.mem_map]
  have hpos : 0 < idx3 v := by
    by_contra h0
    have : idx3 v = 0 := by omega
    exact hv (idx3_inj (by rw [this, idx3_zero]))
  have hlt : idx3 v < 125 := idx3_lt v
  refine ⟨idx3 v - 1, List.mem_range.mpr (by omega), ?_⟩
  have h0 : (v 0).val < 5 := (v 0).val_lt
  have h1 : (v 1).val < 5 := (v 1).val_lt
  have h2 : (v 2).val < 5 := (v 2).val_lt
  have hidx_eq : idx3 v = (v 0).val * 25 + (v 1).val * 5 + (v 2).val := rfl
  have heq : idx3 v - 1 + 1 = (v 0).val * 25 + (v 1).val * 5 + (v 2).val := by omega
  simp only [heq, enc3, Prod.mk.injEq]
  omega

private lemma isSaturated3D_contradiction {M : Multiset (Fin 3 → ZMod 5)} {dp : DP5}
    {core : List (ℕ × ℕ × ℕ)} {x : Fin 3 → ZMod 5}
    (hdp : DPValid3D M dp) (hsat : isSaturated3D dp core = true)
    (hx0 : x ≠ 0) (hxnot : enc3 x ∉ core) (hszf : IsSZF (x ::ₘ M)) : False := by
  unfold isSaturated3D at hsat
  rw [List.all_eq_true] at hsat
  have hpt := hsat (enc3 x) (enc3_mem_allPts3D hx0)
  have hnc : core.contains (enc3 x) = false := by
    cases hc : core.contains (enc3 x)
    · rfl
    · exact absurd (List.elem_iff.mp hc) hxnot
  rw [hnc, Bool.false_or] at hpt
  dsimp only [enc3] at hpt
  have hneg : ((5 - (x 0).val) % 5) * 25 + ((5 - (x 1).val) % 5) * 5 + ((5 - (x 2).val) % 5) =
      idx3 (-x) := by
    simp only [idx3, Pi.neg_apply, zmod5_neg_val]
  rw [hneg] at hpt
  have hbit : (1 ||| dp.d1 ||| dp.d2 ||| dp.d3 ||| dp.d4).testBit (idx3 (-x)) = true := by
    by_contra hf
    have hff : (1 ||| dp.d1 ||| dp.d2 ||| dp.d3 ||| dp.d4).testBit (idx3 (-x)) = false := by
      cases h : (1 ||| dp.d1 ||| dp.d2 ||| dp.d3 ||| dp.d4).testBit (idx3 (-x)) <;> simp_all
    have h0 := (and_pow_two_eq_zero_iff (1 ||| dp.d1 ||| dp.d2 ||| dp.d3 ||| dp.d4) (idx3 (-x))).mpr hff
    simp only [beq_iff_eq] at h0
    simp [h0] at hpt
  simp only [Nat.testBit_or, Bool.or_eq_true, one_testBit_eq_zero, beq_iff_eq] at hbit
  rcases hbit with (((h0 | h1) | h2) | h3) | h4
  · exact hx0 (neg_eq_zero.mp (idx3_inj (by rw [h0, idx3_zero])))
  · obtain ⟨s, hs, hc, hsum⟩ := (hdp.h1 (-x)).mp h1
    exact hszf (x ::ₘ s) (Multiset.cons_le_cons x hs) (by simp) (by simp [hc]) (by simp [hsum])
  · obtain ⟨s, hs, hc, hsum⟩ := (hdp.h2 (-x)).mp h2
    exact hszf (x ::ₘ s) (Multiset.cons_le_cons x hs) (by simp) (by simp [hc]) (by simp [hsum])
  · obtain ⟨s, hs, hc, hsum⟩ := (hdp.h3 (-x)).mp h3
    exact hszf (x ::ₘ s) (Multiset.cons_le_cons x hs) (by simp) (by simp [hc]) (by simp [hsum])
  · obtain ⟨s, hs, hc, hsum⟩ := (hdp.h4 (-x)).mp h4
    exact hszf (x ::ₘ s) (Multiset.cons_le_cons x hs) (by simp) (by simp [hc]) (by simp [hsum])


/-! ### Part 3: 1D Pattern Classification & 2D Plane Bounds (`f5_1..3`, `lemma_2D_mult4_ok`) -/

private lemma zmod5_pat2_mem :
    ∀ a b : ZMod 5, a ≠ 0 → b ≠ 0 → a.val ≤ b.val → a + b ≠ 0 →
      [a.val, b.val] ∈ pats5C 2 := by
  decide

private lemma zmod5_pat3_mem :
    ∀ a b c : ZMod 5, a ≠ 0 → b ≠ 0 → c ≠ 0 →
      a.val ≤ b.val → b.val ≤ c.val →
      a + b ≠ 0 → a + c ≠ 0 → b + c ≠ 0 → a + b + c ≠ 0 →
      [a.val, b.val, c.val] ∈ pats5C 3 := by
  decide

private lemma zmod5_pat4_eq (a b c d : ZMod 5)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (hab : a + b ≠ 0) (hac : a + c ≠ 0) (had : a + d ≠ 0)
    (hbc : b + c ≠ 0) (hbd : b + d ≠ 0) (hcd : c + d ≠ 0)
    (habc : a + b + c ≠ 0) (habd : a + b + d ≠ 0) (hacd : a + c + d ≠ 0)
    (hbcd : b + c + d ≠ 0) (habcd : a + b + c + d ≠ 0) :
    a = b ∧ b = c ∧ c = d ∧ [a.val, b.val, c.val, d.val] ∈ pats5C 4 := by
  have h : (List.finRange 5).all (fun fa : Fin 5 =>
      (List.finRange 5).all (fun fb : Fin 5 =>
        (List.finRange 5).all (fun fc : Fin 5 =>
          (List.finRange 5).all (fun fd : Fin 5 =>
            let a : ZMod 5 := fa; let b : ZMod 5 := fb; let c : ZMod 5 := fc; let d : ZMod 5 := fd
            !(a != 0 && b != 0 && c != 0 && d != 0 &&
              a + b != 0 && a + c != 0 && a + d != 0 && b + c != 0 && b + d != 0 && c + d != 0 &&
              a + b + c != 0 && a + b + d != 0 && a + c + d != 0 && b + c + d != 0 &&
              a + b + c + d != 0) ||
            (a == b && b == c && c == d && decide ([a.val, b.val, c.val, d.val] ∈ pats5C 4)))))) = true := by
    decide
  rw [List.all_eq_true] at h
  have h1 := h ⟨a.val, a.val_lt⟩ (List.mem_finRange _); rw [List.all_eq_true] at h1
  have h2 := h1 ⟨b.val, b.val_lt⟩ (List.mem_finRange _); rw [List.all_eq_true] at h2
  have h3 := h2 ⟨c.val, c.val_lt⟩ (List.mem_finRange _); rw [List.all_eq_true] at h3
  have h4 := h3 ⟨d.val, d.val_lt⟩ (List.mem_finRange _)
  have ha' : (⟨a.val, a.val_lt⟩ : Fin 5) = a := Fin.ext rfl
  have hb' : (⟨b.val, b.val_lt⟩ : Fin 5) = b := Fin.ext rfl
  have hc' : (⟨c.val, c.val_lt⟩ : Fin 5) = c := Fin.ext rfl
  have hd' : (⟨d.val, d.val_lt⟩ : Fin 5) = d := Fin.ext rfl
  dsimp only at h4
  rw [ha', hb', hc', hd'] at h4
  simp [ha, hb, hc, hd, hab, hac, had, hbc, hbd, hcd, habc, habd, hacd, hbcd, habcd] at h4
  exact ⟨h4.1.1.1, h4.1.1.2, h4.1.2, h4.2⟩

private lemma zmod5_multiset_card_le_four {M : Multiset (ZMod 5)} (hszf : IsSZF M) :
    M.card ≤ 4 := by
  by_contra h
  push Not at h
  have h5 : 5 ≤ M.card := h
  obtain ⟨L, rfl⟩ := Quotient.exists_rep M
  have hL : 5 ≤ L.length := by simpa using h5
  let S : Fin 5 → (Fin 1 → ZMod 5) := fun i _ => L[i.val]'(lt_of_lt_of_le i.isLt hL)
  have hD : Constant53.davenportConstant (Fin 1 → ZMod 5) ≤ 5 := by
    have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    have h1 := davenportConstant_prime_pow_rank_le 5 1 1
    simpa using h1
  obtain ⟨I, hIne, hIsum⟩ := hasZeroSum_of_davenportConstant_le (G := Fin 1 → ZMod 5) hD S
  let s : Multiset (ZMod 5) := (I.val.map fun i : Fin 5 => L[i.val]'(lt_of_lt_of_le i.isLt hL))
  have hs_le : s ≤ (L : Multiset (ZMod 5)) := by
    have hsub : I.val.map (fun i : Fin 5 => i.val) ≤ ((List.finRange L.length).map Fin.val : Multiset ℕ) := by
      rw [Multiset.le_iff_count]
      intro k
      have hnd : (I.val.map (fun i : Fin 5 => i.val)).Nodup :=
        I.nodup.map (fun a b hab => Fin.ext hab)
      by_cases hk : k ∈ I.val.map (fun i : Fin 5 => i.val)
      · rw [Multiset.count_eq_one_of_mem hnd hk]
        rcases Multiset.mem_map.mp hk with ⟨i, _, rfl⟩
        have hmem : i.val ∈ (List.finRange L.length).map Fin.val := by
          rw [List.mem_map]
          exact ⟨⟨i.val, lt_of_lt_of_le i.isLt hL⟩, List.mem_finRange _, rfl⟩
        exact Nat.one_le_iff_ne_zero.mpr (Multiset.count_ne_zero.mpr (Multiset.mem_coe.mpr hmem))
      · rw [Multiset.count_eq_zero.mpr hk]; exact Nat.zero_le _
    have hsub_r : I.val.map (fun i : Fin 5 => i.val) ≤ ((List.range L.length : List ℕ) : Multiset ℕ) := by
      simpa using hsub
    have hL_eq : (((List.range L.length).map fun k => L.getD k 0) : Multiset (ZMod 5)) =
        (L : Multiset (ZMod 5)) := by
      congr 1
      apply List.ext_getElem
      · simp
      · intro i _ hi2
        simp [List.getD_eq_getElem?_getD, hi2]
    have hs_eq : s = I.val.map (fun i : Fin 5 => L.getD i.val 0) := by
      apply Multiset.map_congr rfl
      intro i _
      simp [List.getD_eq_getElem?_getD, lt_of_lt_of_le i.isLt hL]
    rw [hs_eq, ← hL_eq]
    have hmap := Multiset.map_le_map (f := fun k => L.getD k 0) hsub_r
    simpa [Multiset.map_map, Multiset.map_coe, Function.comp] using hmap
  have hscard1 : 1 ≤ s.card := by
    simp only [s, Multiset.card_map]
    exact Finset.one_le_card.mpr hIne
  have hscard5 : s.card ≤ 5 := by
    simp only [s, Multiset.card_map]
    exact (Finset.card_le_univ I).trans (by simp)
  have hssum : s.sum = 0 := by
    have h0 := congrFun hIsum 0
    rw [Finset.sum_apply, Pi.zero_apply] at h0
    rw [Finset.sum_eq_multiset_sum] at h0
    exact h0
  exact hszf s hs_le hscard1 hscard5 hssum

private lemma zmod5_multiset_pat {M : Multiset (ZMod 5)} (hszf : IsSZF M) :
    ∃ pat : List ℕ, pat ∈ pats5C M.card ∧
      ((pat.map (fun c : ℕ => (c : ZMod 5)) : List (ZMod 5)) : Multiset (ZMod 5)) = M := by
  have hle4 := zmod5_multiset_card_le_four hszf
  have hne0 : ∀ x ∈ M, x ≠ 0 := by
    intro x hx hx0
    subst hx0
    exact hszf {0} (Multiset.singleton_le.mpr hx) (by simp) (by simp) (by simp)
  have hcast : ∀ a : ZMod 5, ((a.val : ℕ) : ZMod 5) = a := ZMod.natCast_zmod_val
  rcases hcard : M.card with _ | _ | _ | _ | _ | n
  · have hM0 : M = 0 := Multiset.card_eq_zero.mp hcard
    subst hM0; exact ⟨[], by decide, rfl⟩
  · obtain ⟨a, rfl⟩ := Multiset.card_eq_one.mp hcard
    have ha : a ≠ 0 := hne0 a (by simp)
    refine ⟨[a.val], ?_, by simp only [List.map_cons, List.map_nil, hcast]; rfl⟩
    fin_cases a
    · exact absurd rfl ha
    all_goals decide
  · obtain ⟨a, b, rfl⟩ := Multiset.card_eq_two.mp hcard
    have ha : a ≠ 0 := hne0 a (by simp)
    have hb : b ≠ 0 := hne0 b (by simp)
    have hab : a + b ≠ 0 := by
      have := hszf {a, b} le_rfl (by simp) (by simp); simpa using this
    by_cases hord : a.val ≤ b.val
    · refine ⟨[a.val, b.val], zmod5_pat2_mem a b ha hb hord hab, ?_⟩
      simp [hcast]; rfl
    · refine ⟨[b.val, a.val], zmod5_pat2_mem b a hb ha (by omega) (by rwa [add_comm]), ?_⟩
      simp only [List.map_cons, List.map_nil, hcast]
      exact Multiset.pair_comm b a
  · obtain ⟨a, b, c, rfl⟩ := Multiset.card_eq_three.mp hcard
    have hsub : ∀ s : Multiset (ZMod 5), s ≤ {a, b, c} → 1 ≤ s.card → s.sum ≠ 0 :=
      fun s hs h1 => hszf s hs h1 ((Multiset.card_le_card hs).trans (by simp))
    have hsort : ∃ x y z : ZMod 5, ({x, y, z} : Multiset (ZMod 5)) = {a, b, c} ∧
        x.val ≤ y.val ∧ y.val ≤ z.val := by
      by_cases h1 : a.val ≤ b.val
      · by_cases h2 : b.val ≤ c.val
        · exact ⟨a, b, c, rfl, h1, h2⟩
        · by_cases h3 : a.val ≤ c.val
          · exact ⟨a, c, b, by ext u; simp [Multiset.count_cons, Multiset.count_singleton]; split_ifs <;> omega, h3, by omega⟩
          · exact ⟨c, a, b, by ext u; simp [Multiset.count_cons, Multiset.count_singleton]; split_ifs <;> omega, by omega, h1⟩
      · by_cases h2 : a.val ≤ c.val
        · exact ⟨b, a, c, by ext u; simp [Multiset.count_cons, Multiset.count_singleton]; split_ifs <;> omega, by omega, h2⟩
        · by_cases h3 : b.val ≤ c.val
          · exact ⟨b, c, a, by ext u; simp [Multiset.count_cons, Multiset.count_singleton]; split_ifs <;> omega, h3, by omega⟩
          · exact ⟨c, b, a, by ext u; simp [Multiset.count_cons, Multiset.count_singleton]; split_ifs <;> omega, by omega, by omega⟩
    obtain ⟨x, y, z, heq, hxy, hyz⟩ := hsort
    rw [← heq] at hsub hne0 ⊢
    have hx : x ≠ 0 := hne0 x (by simp)
    have hy : y ≠ 0 := hne0 y (by simp)
    have hz : z ≠ 0 := hne0 z (by simp)
    have hle3 : ∀ s : Multiset (ZMod 5),
        (∀ u, s.count u ≤ ({x, y, z} : Multiset (ZMod 5)).count u) → s ≤ {x, y, z} :=
      fun s h => Multiset.le_iff_count.mpr h
    have hxy0 : x + y ≠ 0 := by
      have := hsub {x, y} (hle3 _ fun u => by simp [Multiset.count_cons, Multiset.count_singleton]) (by simp)
      simpa using this
    have hxz0 : x + z ≠ 0 := by
      have := hsub {x, z} (hle3 _ fun u => by simp [Multiset.count_cons, Multiset.count_singleton]) (by simp)
      simpa using this
    have hyz0 : y + z ≠ 0 := by
      have := hsub {y, z} (hle3 _ fun u => by simp [Multiset.count_cons, Multiset.count_singleton]) (by simp)
      simpa using this
    have hxyz0 : x + y + z ≠ 0 := by
      have := hsub {x, y, z} le_rfl (by simp)
      simpa [add_assoc] using this
    refine ⟨[x.val, y.val, z.val], zmod5_pat3_mem x y z hx hy hz hxy hyz hxy0 hxz0 hyz0 hxyz0, ?_⟩
    simp [hcast]; rfl
  · have hcard4 : M.card = 4 := hcard
    obtain ⟨a, haM⟩ := Multiset.exists_mem_of_ne_zero (show M ≠ 0 from by intro h0; rw [h0] at hcard4; simp at hcard4)
    have hM_eq : a ::ₘ M.erase a = M := Multiset.cons_erase haM
    set M3 := M.erase a
    rw [← hM_eq] at hcard hszf hne0 ⊢
    have hcard3 : M3.card = 3 := by simp at hcard; omega
    obtain ⟨b, c, d, hM3⟩ := Multiset.card_eq_three.mp hcard3
    rw [hM3] at hszf hne0 ⊢
    have hsub : ∀ s : Multiset (ZMod 5), s ≤ a ::ₘ {b, c, d} → 1 ≤ s.card → s.sum ≠ 0 :=
      fun s hs h1 => hszf s hs h1 ((Multiset.card_le_card hs).trans (by simp))
    have hle4' : ∀ s : Multiset (ZMod 5),
        (∀ u, s.count u ≤ (a ::ₘ {b, c, d}).count u) → s ≤ a ::ₘ {b, c, d} :=
      fun s h => Multiset.le_iff_count.mpr h
    have ha : a ≠ 0 := hne0 a (by simp)
    have hb : b ≠ 0 := hne0 b (by simp)
    have hc : c ≠ 0 := hne0 c (by simp)
    have hd : d ≠ 0 := hne0 d (by simp)
    have hab : a + b ≠ 0 := by
      have := hsub {a, b} (hle4' _ fun u => by simp [Multiset.count_cons, Multiset.count_singleton]) (by simp); simpa using this
    have hac : a + c ≠ 0 := by
      have := hsub {a, c} (hle4' _ fun u => by simp [Multiset.count_cons, Multiset.count_singleton]; split_ifs <;> omega) (by simp); simpa using this
    have had : a + d ≠ 0 := by
      have := hsub {a, d} (hle4' _ fun u => by simp [Multiset.count_cons, Multiset.count_singleton]; split_ifs <;> omega) (by simp); simpa using this
    have hbc : b + c ≠ 0 := by
      have := hsub {b, c} (hle4' _ fun u => by simp [Multiset.count_cons, Multiset.count_singleton]; split_ifs <;> omega) (by simp); simpa using this
    have hbd : b + d ≠ 0 := by
      have := hsub {b, d} (hle4' _ fun u => by simp [Multiset.count_cons, Multiset.count_singleton]; split_ifs <;> omega) (by simp); simpa using this
    have hcd : c + d ≠ 0 := by
      have := hsub {c, d} (hle4' _ fun u => by simp [Multiset.count_cons, Multiset.count_singleton]; split_ifs <;> omega) (by simp); simpa using this
    have habc : a + b + c ≠ 0 := by
      have := hsub {a, b, c} (hle4' _ fun u => by simp [Multiset.count_cons, Multiset.count_singleton]) (by simp)
      simpa [add_assoc] using this
    have habd : a + b + d ≠ 0 := by
      have := hsub {a, b, d} (hle4' _ fun u => by simp [Multiset.count_cons, Multiset.count_singleton]) (by simp)
      simpa [add_assoc] using this
    have hacd : a + c + d ≠ 0 := by
      have := hsub {a, c, d} (hle4' _ fun u => by simp [Multiset.count_cons, Multiset.count_singleton]) (by simp)
      simpa [add_assoc] using this
    have hbcd : b + c + d ≠ 0 := by
      have := hsub {b, c, d} (hle4' _ fun u => by simp [Multiset.count_cons, Multiset.count_singleton]) (by simp)
      simpa [add_assoc] using this
    have habcd : a + b + c + d ≠ 0 := by
      have := hsub (a ::ₘ {b, c, d}) le_rfl (by simp)
      simpa [add_assoc] using this
    have ⟨_, _, _, hmem⟩ := zmod5_pat4_eq a b c d ha hb hc hd hab hac had hbc hbd hcd habc habd hacd hbcd habcd
    exact ⟨[a.val, b.val, c.val, d.val], hmem, by simp [hcast]; rfl⟩
  · omega

private lemma zmod5_card4_eq_replicate {M : Multiset (ZMod 5)} (hszf : IsSZF M) (h4 : M.card = 4) :
    ∃ g : ZMod 5, g ≠ 0 ∧ M = Multiset.replicate 4 g := by
  obtain ⟨pat, hpat, hMeq⟩ := zmod5_multiset_pat hszf
  rw [h4] at hpat
  simp only [pats5C, List.mem_cons, List.not_mem_nil, or_false] at hpat
  rcases hpat with rfl | rfl | rfl | rfl
  · exact ⟨1, by decide, by rw [← hMeq]; rfl⟩
  · exact ⟨2, by decide, by rw [← hMeq]; rfl⟩
  · exact ⟨3, by decide, by rw [← hMeq]; rfl⟩
  · exact ⟨4, by decide, by rw [← hMeq]; rfl⟩

private def stdDir2 : Fin 6 → (Fin 2 → ZMod 5)
  | 0 => ![0, 1]
  | 1 => ![1, 0]
  | 2 => ![1, 1]
  | 3 => ![1, 2]
  | 4 => ![1, 3]
  | 5 => ![1, 4]

private def dir2Idx (v : Fin 2 → ZMod 5) : Fin 6 :=
  if v 0 = 0 then 0
  else
    match ((v 0)⁻¹ * v 1).val with
    | 0 => 1
    | 1 => 2
    | 2 => 3
    | 3 => 4
    | _ => 5

private def dir2Coord (v : Fin 2 → ZMod 5) : ZMod 5 :=
  if v 0 = 0 then v 1 else v 0

private lemma dir2_recon (v : Fin 2 → ZMod 5) :
    dir2Coord v • stdDir2 (dir2Idx v) = v := by
  by_cases h0 : v 0 = 0
  · simp only [dir2Coord, dir2Idx, h0, ↓reduceIte, stdDir2]
    funext i; fin_cases i <;> simp [h0]
  · simp only [dir2Coord, dir2Idx, h0, ↓reduceIte]
    have hmul : v 0 * ((v 0)⁻¹ * v 1) = v 1 := mul_inv_cancel_left₀ h0 (v 1)
    have hq5 : ∀ q : ZMod 5, q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 := by decide
    have hv0 : (0 : ZMod 5).val = 0 := rfl
    have hv1 : (1 : ZMod 5).val = 1 := rfl
    have hv2 : (2 : ZMod 5).val = 2 := rfl
    have hv3 : (3 : ZMod 5).val = 3 := rfl
    have hv4 : (4 : ZMod 5).val = 4 := rfl
    rcases hq5 ((v 0)⁻¹ * v 1) with hq | hq | hq | hq | hq <;> (
      rw [hq] at hmul ⊢
      simp only [hv0, hv1, hv2, hv3, hv4, stdDir2]
      funext i; fin_cases i
      · change v 0 * 1 = v 0; ring
      · dsimp only; change v 0 * _ = v 1; exact hmul)

private lemma dir2Idx_smul (k : Fin 6) {c : ZMod 5} (hc : c ≠ 0) :
    dir2Idx (c • stdDir2 k) = k := by
  fin_cases k
  · simp [dir2Idx, stdDir2]
  · dsimp only
    simp only [dir2Idx, stdDir2, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_one, hc, ↓reduceIte, mul_zero]; rfl
  · dsimp only
    simp only [dir2Idx, stdDir2, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_one, hc, ↓reduceIte, inv_mul_cancel₀ hc]; rfl
  all_goals
    dsimp only
    simp only [dir2Idx, stdDir2, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_one, hc, ↓reduceIte, inv_mul_cancel_left₀ hc]; rfl

private lemma dir2Coord_smul (k : Fin 6) (c : ZMod 5) :
    dir2Coord (c • stdDir2 k) = c := by
  fin_cases k
  · simp [dir2Coord, stdDir2]
  all_goals
    dsimp only; simp only [dir2Coord, stdDir2, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, mul_one]
    split_ifs with h <;> simp [h]

private lemma line2DVecs_eq_map (d : Fin 2 → ZMod 5) (pat : List ℕ) :
    line2DVecs (d 0).val (d 1).val pat =
      (pat.map fun c : ℕ => (c : ZMod 5) • d).map fun v => ((v 0).val, (v 1).val) := by
  induction pat with
  | nil => rfl
  | cons c rest ih =>
    simp only [line2DVecs, List.map_cons, Pi.smul_apply, smul_eq_mul,
      ZMod.val_mul, ZMod.val_natCast, Nat.mod_mul_mod]
    exact congrArg _ ih

private lemma flatMap_zip_length_le {α β : Type*} (mMax : ℕ)
    (lines : List α) (pats : List (List ℕ)) (f : α → ℕ → β)
    (hlen : pats.length = lines.length)
    (hbound : ∀ p ∈ pats, p.length ≤ mMax) :
    ((lines.zip pats).flatMap fun (d, pat) => pat.map (f d)).length ≤ mMax * lines.length := by
  induction lines generalizing pats with
  | nil => simp
  | cons d rest ih =>
    rcases pats with _ | ⟨p, prest⟩
    · simp at hlen
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    have hp : p.length ≤ mMax := hbound p (by simp)
    have hrest := ih prest hlen (fun q hq => hbound q (by simp [hq]))
    simp only [List.zip_cons_cons, List.flatMap_cons, List.length_append, List.length_map,
      List.length_cons, Nat.mul_succ]
    linarith

private def zipPlaneVecs (lines : List (Fin 2 → ZMod 5)) (pats : List (List ℕ)) :
    List (Fin 2 → ZMod 5) :=
  (lines.zip pats).flatMap fun (d, pat) => pat.map fun c : ℕ => (c : ZMod 5) • d

private lemma existsPlane2DGo_complete (mMax targetLen : ℕ) :
    ∀ (lines : List (Fin 2 → ZMod 5)) (sz : ℕ) (M0 : Multiset (Fin 2 → ZMod 5)) (dp : DP5)
      (pats : List (List ℕ)),
      pats.length = lines.length →
      DPValid2D M0 dp →
      (∀ p ∈ pats, p.length ≤ mMax ∧ p ∈ pats5C p.length) →
      IsSZF ((zipPlaneVecs lines pats : Multiset _) + M0) →
      sz + (zipPlaneVecs lines pats).length ≥ targetLen →
      existsPlane2DGo mMax targetLen sz dp
        (lines.map fun d => ((d 0).val, (d 1).val)) = true := by
  intro lines
  induction lines with
  | nil =>
    intro sz M0 dp pats hlen _ _ _ hge
    have hp : pats = [] := List.eq_nil_of_length_eq_zero hlen
    subst hp
    simp only [List.map_nil, existsPlane2DGo, decide_eq_true_eq]
    simpa [zipPlaneVecs] using hge
  | cons d rest ih =>
    intro sz M0 dp pats hlen hdp hpats hszf hge
    rcases pats with _ | ⟨pat, prest⟩
    · simp at hlen
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    have hpat0 := hpats pat (by simp)
    have hrest_pats : ∀ p ∈ prest, p.length ≤ mMax ∧ p ∈ pats5C p.length :=
      fun p hp => hpats p (by simp [hp])
    let vs : List (Fin 2 → ZMod 5) := pat.map fun c : ℕ => (c : ZMod 5) • d
    let restList : List (Fin 2 → ZMod 5) :=
      (rest.zip prest).flatMap fun (d', p') => p'.map fun c : ℕ => (c : ZMod 5) • d'
    have hextra : zipPlaneVecs (d :: rest) (pat :: prest) = vs ++ zipPlaneVecs rest prest := rfl
    have hcard_le : (zipPlaneVecs rest prest).length ≤ mMax * rest.length :=
      flatMap_zip_length_le mMax rest prest (fun d' c => (c : ZMod 5) • d') hlen
        (fun p hp => (hrest_pats p hp).1)
    have hvs_len : vs.length = pat.length := List.length_map _
    have hge' : sz + (pat.length + (zipPlaneVecs rest prest).length) ≥ targetLen := by
      rw [hextra, List.length_append, hvs_len] at hge; omega
    have hnot_prune : ¬ (sz + mMax * ((rest.map fun d => ((d 0).val, (d 1).val)).length + 1) < targetLen) := by
      simp only [List.length_map]
      have := hpat0.1
      nlinarith
    simp only [List.map_cons, existsPlane2DGo, hnot_prune, ↓reduceIte, List.any_eq_true]
    refine ⟨pat.length, ?_, ?_⟩
    · simp only [List.mem_reverse, List.mem_range]; omega
    · refine ⟨pat, hpat0.2, ?_⟩
      have hszf_split : IsSZF ((zipPlaneVecs rest prest : Multiset _) + ((vs : Multiset _) + M0)) := by
        rw [hextra, ← Multiset.coe_add] at hszf
        have heq : (zipPlaneVecs rest prest : Multiset _) + ((vs : Multiset _) + M0) =
            ((vs : Multiset _) + (zipPlaneVecs rest prest : Multiset _)) + M0 := by ac_rfl
        rwa [heq]
      have hszf1 : IsSZF ((vs : Multiset _) + M0) :=
        isSZF_of_le (Multiset.le_add_left _ _) hszf_split
      obtain ⟨dp', hadd, hdp'⟩ := addList2D_sound vs hdp hszf1
      rw [line2DVecs_eq_map d pat]
      change (match addList2D dp (vs.map fun v => ((v 0).val, (v 1).val)) with
        | none => false
        | some dp' => existsPlane2DGo mMax targetLen (sz + pat.length) dp'
            (rest.map fun d => ((d 0).val, (d 1).val))) = true
      rw [hadd]
      exact ih (sz + pat.length) ((vs : Multiset _) + M0) dp' prest hlen hdp' hrest_pats
        hszf_split (by omega)

private lemma check2DMult4Go_sound :
    ∀ (lines : List (Fin 2 → ZMod 5)) (sz m4cnt : ℕ) (M0 : Multiset (Fin 2 → ZMod 5)) (dp : DP5)
      (pats : List (List ℕ)),
      pats.length = lines.length →
      DPValid2D M0 dp →
      (∀ p ∈ pats, p.length ≤ 4 ∧ p ∈ pats5C p.length) →
      IsSZF ((zipPlaneVecs lines pats : Multiset _) + M0) →
      sz + (zipPlaneVecs lines pats).length ≤ 8 →
      check2DMult4Go sz m4cnt dp (lines.map fun d => ((d 0).val, (d 1).val)) = true →
      (sz + (zipPlaneVecs lines pats).length = 8 →
        m4cnt + (pats.filter fun p => p.length == 4).length = 2) ∧
      (sz + (zipPlaneVecs lines pats).length = 7 →
        m4cnt + (pats.filter fun p => p.length == 4).length ≥ 1) := by
  intro lines
  induction lines with
  | nil =>
    intro sz m4cnt M0 dp pats hlen _ _ _ _ hchk
    have hp : pats = [] := List.eq_nil_of_length_eq_zero hlen
    subst hp
    simp only [List.map_nil, check2DMult4Go] at hchk
    simp only [zipPlaneVecs, List.zip_nil_left, List.flatMap_nil, List.length_nil,
      add_zero, List.filter_nil]
    constructor
    · intro h8; subst h8; simpa using hchk
    · intro h7; subst h7; simpa using hchk
  | cons d rest ih =>
    intro sz m4cnt M0 dp pats hlen hdp hpats hszf hle8 hchk
    rcases pats with _ | ⟨pat, prest⟩
    · simp at hlen
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    have hpat0 := hpats pat (by simp)
    have hrest_pats : ∀ p ∈ prest, p.length ≤ 4 ∧ p ∈ pats5C p.length :=
      fun p hp => hpats p (by simp [hp])
    let vs : List (Fin 2 → ZMod 5) := pat.map fun c : ℕ => (c : ZMod 5) • d
    have hextra : zipPlaneVecs (d :: rest) (pat :: prest) = vs ++ zipPlaneVecs rest prest := rfl
    have hvs_len : vs.length = pat.length := List.length_map _
    have hszf_split : IsSZF ((zipPlaneVecs rest prest : Multiset _) + ((vs : Multiset _) + M0)) := by
      rw [hextra, ← Multiset.coe_add] at hszf
      have heq : (zipPlaneVecs rest prest : Multiset _) + ((vs : Multiset _) + M0) =
          ((vs : Multiset _) + (zipPlaneVecs rest prest : Multiset _)) + M0 := by ac_rfl
      rwa [heq]
    have hszf1 : IsSZF ((vs : Multiset _) + M0) :=
      isSZF_of_le (Multiset.le_add_left _ _) hszf_split
    obtain ⟨dp', hadd, hdp'⟩ := addList2D_sound vs hdp hszf1
    have hw_mem : pat.length ∈ ([0, 1, 2, 3, 4] : List ℕ) := by
      have := hpat0.1; interval_cases pat.length <;> decide
    have hlen_split : (zipPlaneVecs (d :: rest) (pat :: prest)).length =
        pat.length + (zipPlaneVecs rest prest).length := by
      rw [hextra, List.length_append, hvs_len]
    have hsz_le8 : sz + pat.length ≤ 8 := by omega
    simp only [List.map_cons, check2DMult4Go, List.all_eq_true] at hchk
    have h1 := hchk pat.length hw_mem
    have hnotgt : ¬ (sz + pat.length > 8) := by omega
    simp only [hnotgt, ↓reduceIte, List.all_eq_true] at h1
    have h2 := h1 pat hpat0.2
    rw [line2DVecs_eq_map d pat] at h2
    change (match addList2D dp (vs.map fun v => ((v 0).val, (v 1).val)) with
      | none => true
      | some dp' => check2DMult4Go (sz + pat.length) (m4cnt + if pat.length == 4 then 1 else 0)
          dp' (rest.map fun d => ((d 0).val, (d 1).val))) = true at h2
    rw [hadd] at h2
    have hres := ih (sz + pat.length) (m4cnt + if pat.length == 4 then 1 else 0)
      ((vs : Multiset _) + M0) dp' prest hlen hdp' hrest_pats hszf_split (by omega) h2
    have htotM4 : m4cnt + ((pat :: prest).filter fun p => p.length == 4).length =
        m4cnt + (if pat.length == 4 then 1 else 0) + (prest.filter fun p => p.length == 4).length := by
      by_cases h4 : pat.length == 4
      · simp [h4]; omega
      · simp [h4]
    rw [hlen_split, ← add_assoc, htotM4]
    exact hres

private lemma plane2D_line_decomp (M : Multiset (Fin 2 → ZMod 5)) (hszf : IsSZF M) :
    ∃ pats : Fin 6 → List ℕ,
      (∀ k : Fin 6, (pats k).length = (M.filter fun v => dir2Idx v = k).card) ∧
      (∀ k : Fin 6, (pats k).length ≤ 4 ∧ pats k ∈ pats5C (pats k).length) ∧
      (∀ k : Fin 6, (((pats k).map fun c : ℕ => (c : ZMod 5) • stdDir2 k : List _) : Multiset _) =
        M.filter fun v => dir2Idx v = k) := by
  have hline : ∀ k : Fin 6,
      ∃ pat : List ℕ, pat.length = (M.filter fun v => dir2Idx v = k).card ∧
        pat.length ≤ 4 ∧ pat ∈ pats5C pat.length ∧
        ((pat.map fun c : ℕ => (c : ZMod 5) • stdDir2 k : List _) : Multiset _) =
          M.filter fun v => dir2Idx v = k := by
    intro k
    let Mk := M.filter fun v => dir2Idx v = k
    let Ck : Multiset (ZMod 5) := Mk.map dir2Coord
    have hCk_szf : IsSZF Ck := by
      intro s hs h1 h5 hsum
      obtain ⟨t, ht, rfl⟩ := Multiset.le_iff_exists_add.mp hs |> fun _ =>
        (by
          -- Pull back submultiset t ≤ Mk with t.map dir2Coord = s
          exact multiset_exists_le_of_le_map hs)
      have htsum : t.sum = 0 := by
        have hrecon : t = (t.map dir2Coord).map (fun c : ZMod 5 => c • stdDir2 k) := by
          rw [Multiset.map_map]
          conv_lhs => rw [← Multiset.map_id' t]
          apply Multiset.map_congr rfl
          intro v hv
          have hvMk : v ∈ Mk := Multiset.mem_of_le ht hv
          have hk : dir2Idx v = k := (Multiset.mem_filter.mp hvMk).2
          simpa [Function.comp, hk] using (dir2_recon v).symm
        rw [hrecon]
        have hlin : ((t.map dir2Coord).map fun c : ZMod 5 => c • stdDir2 k).sum =
            (t.map dir2Coord).sum • stdDir2 k := by
          clear h1 h5 hsum ht hrecon
          induction (t.map dir2Coord) using Multiset.induction_on with
          | empty => simp
          | cons a u ih => simp [ih, add_smul]
        rw [hlin, hsum, zero_smul]
      exact hszf t (ht.trans (Multiset.filter_le _ M)) (by simpa using h1) (by simpa using h5) htsum
    obtain ⟨pat, hpat, hMeq⟩ := zmod5_multiset_pat hCk_szf
    have hcard4 : Ck.card ≤ 4 := zmod5_multiset_card_le_four hCk_szf
    have hplen : pat.length = Mk.card := by
      have := congrArg Multiset.card hMeq
      simpa [Ck] using this
    have hCk_card : Ck.card = Mk.card := Multiset.card_map _ _
    refine ⟨pat, hplen, by omega, by rwa [hplen, ← hCk_card], ?_⟩
    have hrecon : Mk = Ck.map (fun c : ZMod 5 => c • stdDir2 k) := by
      simp only [Ck, Multiset.map_map]
      conv_lhs => rw [← Multiset.map_id' Mk]
      apply Multiset.map_congr rfl
      intro v hv
      have hk : dir2Idx v = k := (Multiset.mem_filter.mp hv).2
      simpa [Function.comp, hk] using (dir2_recon v).symm
    change _ = Mk; rw [hrecon, ← hMeq, Multiset.map_coe, List.map_map]; rfl
  choose pats h1 h2 h3 h4 using hline
  exact ⟨pats, h1, fun k => ⟨h2 k, h3 k⟩, h4⟩

private lemma multiset_scale_orbit {pat : List ℕ} {w : ℕ} (hw : w = 1 ∨ w = 2 ∨ w = 3)
    (hpat : pat ∈ pats5C w) :
    ∃ c : ZMod 5, c ≠ 0 ∧
      ∃ pat0 : List ℕ,
        pat0 ∈ (if w = 1 then [[1]] else if w = 2 then [[1, 1], [1, 2]] else [[1, 1, 1], [1, 1, 2]]) ∧
        ((pat0.map fun x : ℕ => (x : ZMod 5) : List _) : Multiset (ZMod 5)) =
          ((pat.map fun x : ℕ => c * (x : ZMod 5) : List _) : Multiset (ZMod 5)) := by
  rcases hw with rfl | rfl | rfl
  · simp only [pats5C, List.mem_cons, List.not_mem_nil, or_false] at hpat
    rcases hpat with rfl | rfl | rfl | rfl
    · exact ⟨1, by decide, [1], by decide, by decide⟩
    · exact ⟨3, by decide, [1], by decide, by decide⟩
    · exact ⟨2, by decide, [1], by decide, by decide⟩
    · exact ⟨4, by decide, [1], by decide, by decide⟩
  · simp only [pats5C, List.mem_cons, List.not_mem_nil, or_false] at hpat
    rcases hpat with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨1, by decide, [1, 1], by decide, by decide⟩
    · exact ⟨1, by decide, [1, 2], by decide, by decide⟩
    · exact ⟨2, by decide, [1, 2], by decide, by ext x; fin_cases x <;> decide⟩
    · exact ⟨3, by decide, [1, 1], by decide, by decide⟩
    · exact ⟨3, by decide, [1, 2], by decide, by decide⟩
    · exact ⟨2, by decide, [1, 1], by decide, by decide⟩
    · exact ⟨4, by decide, [1, 2], by decide, by ext x; fin_cases x <;> decide⟩
    · exact ⟨4, by decide, [1, 1], by decide, by decide⟩
  · simp only [pats5C, List.mem_cons, List.not_mem_nil, or_false] at hpat
    rcases hpat with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨1, by decide, [1, 1, 1], by decide, by decide⟩
    · exact ⟨1, by decide, [1, 1, 2], by decide, by decide⟩
    · exact ⟨2, by decide, [1, 1, 2], by decide, by ext x; fin_cases x <;> decide⟩
    · exact ⟨3, by decide, [1, 1, 1], by decide, by decide⟩
    · exact ⟨3, by decide, [1, 1, 2], by decide, by decide⟩
    · exact ⟨2, by decide, [1, 1, 1], by decide, by decide⟩
    · exact ⟨4, by decide, [1, 1, 2], by decide, by ext x; fin_cases x <;> decide⟩
    · exact ⟨4, by decide, [1, 1, 1], by decide, by decide⟩

private def smulAddEquiv {V : Type*} [AddCommGroup V] [Module (ZMod 5) V]
    {c : ZMod 5} (hc : c ≠ 0) : V ≃+ V where
  toFun v := c • v
  invFun v := c⁻¹ • v
  left_inv v := by simp [smul_smul, inv_mul_cancel₀ hc]
  right_inv v := by simp [smul_smul, mul_inv_cancel₀ hc]
  map_add' u v := smul_add c u v

private lemma plane2D_card_bound_m123 {M : Multiset (Fin 2 → ZMod 5)} (hszf : IsSZF M)
    {m : ℕ} (hm : m = 1 ∨ m = 2 ∨ m = 3)
    (h0 : (M.filter fun v => dir2Idx v = 0).card = m)
    (hmax : ∀ k : Fin 6, (M.filter fun v => dir2Idx v = k).card ≤ m) :
    M.card ≤ (if m = 1 then 5 else if m = 2 then 8 else 9) := by
  by_contra hgt
  push Not at hgt
  set target := (if m = 1 then 5 else if m = 2 then 8 else 9) + 1
  have hge : M.card ≥ target := hgt
  obtain ⟨pats0, hlen0, hmem0, hrec0⟩ := plane2D_line_decomp M hszf
  have hp0_mem : pats0 0 ∈ pats5C m := by simpa [hlen0 0, h0] using (hmem0 0).2
  obtain ⟨c, hc, pat0, hpat0_mem, hpat0_eq⟩ := multiset_scale_orbit hm hp0_mem
  let e := smulAddEquiv (V := Fin 2 → ZMod 5) hc
  let M' := M.map e
  have hM'_szf : IsSZF M' := isSZF_map_addEquiv e hszf
  have hM'_card : M'.card = M.card := Multiset.card_map _ _
  have hM'_filter : ∀ k : Fin 6,
      (M'.filter fun v => dir2Idx v = k) = (M.filter fun v => dir2Idx v = k).map e := by
    intro k
    rw [Multiset.filter_map]
    congr 1
    apply Multiset.filter_congr
    intro v hv
    have hv0 : v ≠ 0 := fun h => hszf {0} (Multiset.singleton_le.mpr (h ▸ hv)) (by simp) (by simp) (by simp)
    have hcoord0 : dir2Coord v ≠ 0 := by
      intro h0'; have := dir2_recon v; rw [h0', zero_smul] at this; exact hv0 this.symm
    have hidx_e : dir2Idx (e v) = dir2Idx v := by
      conv_lhs => rw [← dir2_recon v]
      change dir2Idx (c • (dir2Coord v • stdDir2 (dir2Idx v))) = dir2Idx v
      rw [smul_smul]
      exact dir2Idx_smul (dir2Idx v) (mul_ne_zero hc hcoord0)
    simp [hidx_e]
  obtain ⟨pats, hlen, hmem, hrec⟩ := plane2D_line_decomp M' hM'_szf
  let restDirs : List (Fin 2 → ZMod 5) := [stdDir2 1, stdDir2 2, stdDir2 3, stdDir2 4, stdDir2 5]
  let restPats : List (List ℕ) := [pats 1, pats 2, pats 3, pats 4, pats 5]
  let M0 : Multiset (Fin 2 → ZMod 5) :=
    ((pat0.map fun x : ℕ => (x : ZMod 5) • stdDir2 0 : List _) : Multiset _)
  have hM0_eq : M0 = M'.filter fun v => dir2Idx v = 0 := by
    rw [hM'_filter 0, ← hrec0 0]
    have h1 : M0 = ((pat0.map fun x : ℕ => (x : ZMod 5) : List _) : Multiset (ZMod 5)).map
        (fun a : ZMod 5 => a • stdDir2 0) := by
      rw [Multiset.map_coe, List.map_map]; rfl
    rw [h1, hpat0_eq, Multiset.map_coe, Multiset.map_coe, List.map_map, List.map_map]
    congr 1; apply List.map_congr_left; intro x _
    simp [e, smulAddEquiv, smul_smul]
  have hdecomp : M' = (((restDirs.zip restPats).flatMap fun (d, p) =>
      p.map fun x : ℕ => (x : ZMod 5) • d : List _) : Multiset _) + M0 := by
    have hpart : M' = ∑ k : Fin 6, M'.filter (fun v => dir2Idx v = k) := by
      ext v
      rw [Multiset.count_sum']
      simp only [Multiset.count_filter]
      rw [Finset.sum_eq_single (dir2Idx v)]
      · simp
      · intro k _ hk; simp [Ne.symm hk]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hpart, Fin.sum_univ_six, ← hM0_eq, ← hrec 1, ← hrec 2, ← hrec 3, ← hrec 4, ← hrec 5]
    simp only [restDirs, restPats, List.zip_cons_cons, List.zip_nil_left, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, ← Multiset.coe_add]
    ac_rfl
  have hM0_szf : IsSZF M0 := by
    have : M0 ≤ M' := by rw [hdecomp]; exact Multiset.le_add_left _ _
    exact isSZF_of_le this hM'_szf
  obtain ⟨dp0, hadd0, hdp0⟩ := addList2D_sound (pat0.map fun x : ℕ => (x : ZMod 5) • stdDir2 0)
    dpValid2D_init (by simpa [M0] using hM0_szf)
  rw [add_zero] at hdp0
  have hM0_card : M0.card = m := by
    rw [hM0_eq, hM'_filter 0, Multiset.card_map, h0]
  have hrest_pats : ∀ p ∈ restPats, p.length ≤ m ∧ p ∈ pats5C p.length := by
    intro p hp
    simp only [restPats, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl
    all_goals
      refine ⟨?_, (hmem _).2⟩
      rw [hlen, hM'_filter, Multiset.card_map]; exact hmax _
  have hgo := existsPlane2DGo_complete m target restDirs m M0 dp0 restPats rfl hdp0 hrest_pats
    (by unfold zipPlaneVecs; rwa [← hdecomp]) (by
      have hsum : M'.card = (zipPlaneVecs restDirs restPats).length + M0.card := by
        have := congrArg Multiset.card hdecomp
        simpa [zipPlaneVecs] using this
      omega)
  have hcanon : existsPlane2DCanon m target
      (if m = 1 then [[1]] else if m = 2 then [[1, 1], [1, 2]] else [[1, 1, 1], [1, 1, 2]]) = true := by
    unfold existsPlane2DCanon
    rw [List.any_eq_true]
    refine ⟨pat0, hpat0_mem, ?_⟩
    have hline0 : line2DVecs 0 1 pat0 =
        (pat0.map fun x : ℕ => (x : ZMod 5) • stdDir2 0).map fun v => ((v 0).val, (v 1).val) :=
      line2DVecs_eq_map (stdDir2 0) pat0
    rw [hline0, hadd0]
    exact hgo
  rcases hm with rfl | rfl | rfl
  · simp [target, f5_1_le_5] at hcanon
  · simp [target, f5_2_le_8] at hcanon
  · simp [target, f5_3_le_9] at hcanon

private lemma plane2D_mult4_struct {M : Multiset (Fin 2 → ZMod 5)} (hszf : IsSZF M)
    (h0 : (M.filter fun v => dir2Idx v = 0).card = 4) :
    let w := M.card - 4
    w ≤ 8 ∧
    (w = 8 → (Finset.univ.filter fun k : Fin 6 =>
      k ≠ 0 ∧ (M.filter fun v => dir2Idx v = k).card = 4).card = 2) ∧
    (w = 7 → 1 ≤ (Finset.univ.filter fun k : Fin 6 =>
      k ≠ 0 ∧ (M.filter fun v => dir2Idx v = k).card = 4).card) := by
  have hM_le12 : M.card ≤ 12 := by
    by_contra h13
    push Not at h13
    obtain ⟨L, rfl⟩ := Quotient.exists_rep M
    have hL : 13 ≤ L.length := by simpa [Nat.succ_le_iff] using h13
    let S : Fin 13 → (Fin 2 → ZMod 5) := fun i => L[i.val]'(lt_of_lt_of_le i.isLt hL)
    have hbz : HasBoundedZeroSum 5 S := by
      have h := hasBoundedZeroSum_sq_reiher 5 S
      exact h
    obtain ⟨I, hIne, hIle, hIsum⟩ := hbz
    let s : Multiset (Fin 2 → ZMod 5) := I.val.map S
    have hs_le : s ≤ (L : Multiset (Fin 2 → ZMod 5)) := by
      have hsub : I.val.map (fun i : Fin 13 => i.val) ≤ ((List.range L.length : List ℕ) : Multiset ℕ) := by
        have hfr : ((List.finRange L.length).map Fin.val : Multiset ℕ) = ((List.range L.length : List ℕ) : Multiset ℕ) := by simp
        rw [← hfr]
        rw [Multiset.le_iff_count]; intro k
        have hnd : (I.val.map (fun i : Fin 13 => i.val)).Nodup := I.nodup.map (fun a b hab => Fin.ext hab)
        by_cases hk : k ∈ I.val.map (fun i : Fin 13 => i.val)
        · rw [Multiset.count_eq_one_of_mem hnd hk]
          rcases Multiset.mem_map.mp hk with ⟨i, _, rfl⟩
          have hmem : i.val ∈ (List.finRange L.length).map Fin.val := by
            rw [List.mem_map]
            exact ⟨⟨i.val, lt_of_lt_of_le i.isLt hL⟩, List.mem_finRange _, rfl⟩
          exact Nat.one_le_iff_ne_zero.mpr (Multiset.count_ne_zero.mpr (Multiset.mem_coe.mpr hmem))
        · rw [Multiset.count_eq_zero.mpr hk]; exact Nat.zero_le _
      have hL_eq : (((List.range L.length).map fun k => L.getD k 0) : Multiset (Fin 2 → ZMod 5)) = (L : Multiset (Fin 2 → ZMod 5)) := by
        congr 1; apply List.ext_getElem; · simp
        · intro i _ hi2; simp [List.getD_eq_getElem?_getD, hi2]
      have hs_eq : s = I.val.map (fun i : Fin 13 => L.getD i.val 0) := by
        apply Multiset.map_congr rfl; intro i _; simp [S, List.getD_eq_getElem?_getD, lt_of_lt_of_le i.isLt hL]
      rw [hs_eq, ← hL_eq]
      have := Multiset.map_le_map (f := fun k => L.getD k 0) hsub
      simpa [Multiset.map_map, Multiset.map_coe, Function.comp] using this
    exact hszf s hs_le (by simp only [s, Multiset.card_map]; exact Finset.one_le_card.mpr hIne)
      (by simpa [s] using hIle) (by rw [← Finset.sum_eq_multiset_sum]; exact hIsum)
  have hw_le8 : M.card - 4 ≤ 8 := by omega
  -- Scale so line 0 is replicate 4 ![0, 1]
  have hC0_szf : IsSZF ((M.filter fun v => dir2Idx v = 0).map dir2Coord) := by
    intro s hs h1 h5 hsum
    obtain ⟨t, ht, rfl⟩ := multiset_exists_le_of_le_map hs
    have htsum : t.sum = 0 := by
      have hrecon : t = (t.map dir2Coord).map (fun c : ZMod 5 => c • stdDir2 0) := by
        rw [Multiset.map_map]; conv_lhs => rw [← Multiset.map_id' t]
        apply Multiset.map_congr rfl; intro v hv
        have hk : dir2Idx v = 0 := (Multiset.mem_filter.mp (Multiset.mem_of_le ht hv)).2
        simpa [Function.comp, hk] using (dir2_recon v).symm
      rw [hrecon]
      have hlin : ((t.map dir2Coord).map fun c : ZMod 5 => c • stdDir2 0).sum =
          (t.map dir2Coord).sum • stdDir2 0 := by
        clear h1 h5 hsum ht hrecon
        induction (t.map dir2Coord) using Multiset.induction_on with
        | empty => simp
        | cons a u ih => simp [ih, add_smul]
      rw [hlin, hsum, zero_smul]
    exact hszf t (ht.trans (Multiset.filter_le _ M)) (by simpa using h1) (by simpa using h5) htsum
  obtain ⟨g, hg, hC0_rep⟩ := zmod5_card4_eq_replicate hC0_szf (by simp [h0])
  let e := smulAddEquiv (V := Fin 2 → ZMod 5) (inv_ne_zero hg)
  let M' := M.map e
  have hM'_szf : IsSZF M' := isSZF_map_addEquiv e hszf
  have hM'_filter : ∀ k : Fin 6,
      (M'.filter fun v => dir2Idx v = k) = (M.filter fun v => dir2Idx v = k).map e := by
    intro k
    rw [Multiset.filter_map]; congr 1
    apply Multiset.filter_congr; intro v hv
    have hv0 : v ≠ 0 := fun h => hszf {0} (Multiset.singleton_le.mpr (h ▸ hv)) (by simp) (by simp) (by simp)
    have hcoord0 : dir2Coord v ≠ 0 := by
      intro h0'; have := dir2_recon v; rw [h0', zero_smul] at this; exact hv0 this.symm
    have hidx_e : dir2Idx (e v) = dir2Idx v := by
      conv_lhs => rw [← dir2_recon v]
      change dir2Idx (g⁻¹ • (dir2Coord v • stdDir2 (dir2Idx v))) = dir2Idx v
      rw [smul_smul]; exact dir2Idx_smul (dir2Idx v) (mul_ne_zero (inv_ne_zero hg) hcoord0)
    simp [hidx_e]
  have hM'0 : M'.filter (fun v => dir2Idx v = 0) = Multiset.replicate 4 (stdDir2 0) := by
    rw [hM'_filter 0]
    have hrecon : M.filter (fun v => dir2Idx v = 0) =
        ((M.filter fun v => dir2Idx v = 0).map dir2Coord).map (fun c : ZMod 5 => c • stdDir2 0) := by
      rw [Multiset.map_map]; conv_lhs => rw [← Multiset.map_id' (M.filter _)]
      apply Multiset.map_congr rfl; intro v hv
      have hk := (Multiset.mem_filter.mp hv).2
      simpa [Function.comp, hk] using (dir2_recon v).symm
    rw [hrecon, hC0_rep]
    simp [e, smulAddEquiv, smul_smul, inv_mul_cancel₀ hg]
  obtain ⟨pats, hlen, hmem, hrec⟩ := plane2D_line_decomp M' hM'_szf
  let restDirs : List (Fin 2 → ZMod 5) := [stdDir2 1, stdDir2 2, stdDir2 3, stdDir2 4, stdDir2 5]
  let restPats : List (List ℕ) := [pats 1, pats 2, pats 3, pats 4, pats 5]
  let M0 : Multiset (Fin 2 → ZMod 5) := Multiset.replicate 4 (stdDir2 0)
  have hdecomp : M' = (((restDirs.zip restPats).flatMap fun (d, p) =>
      p.map fun x : ℕ => (x : ZMod 5) • d : List _) : Multiset _) + M0 := by
    have hpart : M' = ∑ k : Fin 6, M'.filter (fun v => dir2Idx v = k) := by
      ext v; rw [Multiset.count_sum']; simp only [Multiset.count_filter]
      rw [Finset.sum_eq_single (dir2Idx v)]
      · simp
      · intro k _ hk; simp [Ne.symm hk]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hpart, Fin.sum_univ_six, hM'0, ← hrec 1, ← hrec 2, ← hrec 3, ← hrec 4, ← hrec 5]
    simp only [M0, restDirs, restPats, List.zip_cons_cons, List.zip_nil_left, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, ← Multiset.coe_add]
    ac_rfl
  have hM0_szf : IsSZF M0 := isSZF_of_le (by rw [hdecomp]; exact Multiset.le_add_left _ _) hM'_szf
  have hM0_list : (([stdDir2 0, stdDir2 0, stdDir2 0, stdDir2 0] : List _) : Multiset _) + 0 = M0 := by rfl
  obtain ⟨dpBase, haddBase, hdpBase⟩ := addList2D_sound
    [stdDir2 0, stdDir2 0, stdDir2 0, stdDir2 0] dpValid2D_init (by rwa [hM0_list])
  rw [hM0_list] at hdpBase
  have hchk : check2DMult4Go 0 0 dpBase (restDirs.map fun d => ((d 0).val, (d 1).val)) = true := by
    have hlem := lemma_2D_mult4_ok
    unfold check2DMult4 at hlem
    have hadd' : addList2D dp5Init [(0, 1), (0, 1), (0, 1), (0, 1)] = some dpBase := haddBase
    rw [hadd'] at hlem
    exact hlem
  have hextra_card : (zipPlaneVecs restDirs restPats).length = M.card - 4 := by
    have h1 := congrArg Multiset.card hdecomp
    simp only [M', Multiset.card_map, Multiset.card_add, M0, Multiset.card_replicate,
      Multiset.coe_card] at h1
    change M.card = (zipPlaneVecs restDirs restPats).length + 4 at h1
    omega
  have hres := check2DMult4Go_sound restDirs 0 0 M0 dpBase restPats rfl hdpBase
    (fun p hp => by
      simp only [restPats, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl <;> exact hmem _)
    (by unfold zipPlaneVecs; rwa [← hdecomp]) (by omega) hchk
  have hcnt_eq : (restPats.filter fun p => p.length == 4).length =
      (Finset.univ.filter fun k : Fin 6 =>
        k ≠ 0 ∧ (M.filter fun v => dir2Idx v = k).card = 4).card := by
    have hlen' : ∀ k : Fin 6, (pats k).length = (M.filter fun v => dir2Idx v = k).card := fun k => by
      rw [hlen k, hM'_filter k, Multiset.card_map]
    have hlist_cnt : ∀ a b c d e : ℕ,
        ([a, b, c, d, e].filter fun n => n == 4).length =
        (if a = 4 then 1 else 0) + (if b = 4 then 1 else 0) +
        (if c = 4 then 1 else 0) + (if d = 4 then 1 else 0) + (if e = 4 then 1 else 0) := by
      intro a b c d e
      simp only [List.filter_cons, List.filter_nil]
      by_cases ha : a = 4 <;> by_cases hb : b = 4 <;> by_cases hc : c = 4 <;>
        by_cases hd : d = 4 <;> by_cases he : e = 4 <;> simp [ha, hb, hc, hd, he]
    have hfilt_len : (restPats.filter fun p => p.length == 4).length =
        ([(pats 1).length, (pats 2).length, (pats 3).length, (pats 4).length, (pats 5).length].filter
          fun n => n == 4).length := by
      simp only [restPats, List.filter_cons, List.filter_nil]
      by_cases h1 : (pats 1).length = 4 <;> by_cases h2 : (pats 2).length = 4 <;>
        by_cases h3 : (pats 3).length = 4 <;> by_cases h4 : (pats 4).length = 4 <;>
        by_cases h5 : (pats 5).length = 4 <;> simp [h1, h2, h3, h4, h5]
    rw [hfilt_len, hlist_cnt, Finset.card_filter, Fin.sum_univ_six]
    simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte, zero_add,
      Fin.isValue, Fin.reduceEq, not_false_eq_true, true_and, hlen']
  dsimp only at hres ⊢
  rw [zero_add, hextra_card, zero_add, hcnt_eq] at hres
  exact ⟨hw_le8, hres.1, hres.2⟩

/-! ### Part 4: 3D Six-Plane Partition & 8-Mult-4 Saturation (`etaConstant 5 ≤ 47`) -/

private lemma allSuffixes_of_sublist {α : Type} {f : α → List α → Bool} {a : α} {l cands : List α}
    (hall : allSuffixes f cands = true) (hsub : (a :: l).Sublist cands) :
    ∃ rest, l.Sublist rest ∧ f a rest = true := by
  induction cands with
  | nil => cases hsub
  | cons x xs ih =>
    simp only [allSuffixes, Bool.and_eq_true] at hall
    cases hsub with
    | cons _ hsub' => exact ih hall.2 hsub'
    | cons_cons _ hsub' => exact ⟨xs, hsub', hall.1⟩

private lemma mem_le_sum_map_replicate {α : Type*} {l : List α} {u : α} (hu : u ∈ l) :
    Multiset.replicate 4 u ≤ (l.map (Multiset.replicate 4)).sum := by
  induction l with
  | nil => cases hu
  | cons a rest ih =>
    simp only [List.mem_cons] at hu
    rcases hu with rfl | hrest
    · simp
    · rw [List.map_cons, List.sum_cons]; exact (ih hrest).trans (Multiset.le_add_left _ _)

private lemma dfsSat8_sound :
    ∀ (ws : List (Fin 3 → ZMod 5)) (M : Multiset (Fin 3 → ZMod 5)) (dp : DP5)
      (core : List (ℕ × ℕ × ℕ)) (cands : List (ℕ × ℕ × ℕ)),
      DPValid3D M dp →
      dfsSat8 ws.length dp core cands = true →
      (ws.map enc3).Sublist cands →
      IsSZF ((ws.map (Multiset.replicate 4)).sum + M) →
      ∃ dp', DPValid3D ((ws.map (Multiset.replicate 4)).sum + M) dp' ∧
        isSaturated3D dp' (ws.reverse.map enc3 ++ core) = true := by
  intro ws
  induction ws with
  | nil =>
    intro M dp core cands hdp hdfs _ _
    exact ⟨dp, by simpa using hdp, by simpa [dfsSat8] using hdfs⟩
  | cons w ws' ih =>
    intro M dp core cands hdp hdfs hsub hszf
    simp only [List.length_cons, dfsSat8] at hdfs
    simp only [List.map_cons] at hsub
    obtain ⟨rest, hsub_rest, hstep⟩ := allSuffixes_of_sublist hdfs hsub
    have hlen_ge : ws'.length ≤ rest.length := by
      have := hsub_rest.length_le; simpa using this
    have hnotlt : ¬ (rest.length < ws'.length) := by omega
    simp only [hnotlt, ↓reduceIte] at hstep
    have hsum_eq : (((w :: ws').map (Multiset.replicate 4)).sum + M) =
        (ws'.map (Multiset.replicate 4)).sum + (Multiset.replicate 4 w + M) := by
      simp [add_comm, add_left_comm]
    rw [hsum_eq] at hszf ⊢
    have hszf1 : IsSZF (Multiset.replicate 4 w + M) :=
      isSZF_of_le (Multiset.le_add_left _ _) hszf
    obtain ⟨dp1, hadd1, hdp1⟩ := addMult4_3D_sound hdp hszf1
    change (match addMult4_3D dp (w 0).val (w 1).val (w 2).val with
      | none => true
      | some dp' =>
        if ws'.length == 0 then isSaturated3D dp' (enc3 w :: core)
        else
          let rest' := rest.filter fun u => okMult4_3D dp' u.1 u.2.1 u.2.2
          dfsSat8 ws'.length dp' (enc3 w :: core) rest') = true at hstep
    rw [hadd1] at hstep
    by_cases hnil : ws' = []
    · subst hnil
      simp only [List.length_nil] at hstep
      exact ⟨dp1, by simpa using hdp1, by simpa using hstep⟩
    · have hne0 : (ws'.length == 0) = false := by
        cases ws' with
        | nil => exact absurd rfl hnil
        | cons _ _ => rfl
      simp only [hne0, Bool.false_eq_true, ↓reduceIte] at hstep
      have hsub_filt : (ws'.map enc3).Sublist
          (rest.filter fun u => okMult4_3D dp1 u.1 u.2.1 u.2.2) := by
        have hfilt_eq : (ws'.map enc3).filter (fun u => okMult4_3D dp1 u.1 u.2.1 u.2.2) =
            ws'.map enc3 := by
          rw [List.filter_eq_self]
          intro pt hpt
          rcases List.mem_map.mp hpt with ⟨u, hu, rfl⟩
          have hle_u : Multiset.replicate 4 u ≤ (ws'.map (Multiset.replicate 4)).sum := mem_le_sum_map_replicate hu
          exact okMult4_3D_sound hdp1 (isSZF_of_le (add_le_add hle_u le_rfl) hszf)
        rw [← hfilt_eq]
        exact hsub_rest.filter _
      obtain ⟨dp', hdp', hsat⟩ := ih (Multiset.replicate 4 w + M) dp1 (enc3 w :: core)
        (rest.filter fun u => okMult4_3D dp1 u.1 u.2.1 u.2.2) hdp1 hstep hsub_filt hszf
      exact ⟨dp', hdp', by simpa [List.reverse_cons, List.map_append, List.append_assoc] using hsat⟩

private lemma allPts3D_nodup : allPts3D.Nodup := by
  unfold allPts3D
  exact List.nodup_range.map fun a b h => by simp only [Prod.mk.injEq] at h; omega

private def dec3 (p : ℕ × ℕ × ℕ) : Fin 3 → ZMod 5 :=
  ![(p.1 : ZMod 5), (p.2.1 : ZMod 5), (p.2.2 : ZMod 5)]

private lemma dec3_enc3 (v : Fin 3 → ZMod 5) : dec3 (enc3 v) = v := by
  funext i; fin_cases i <;> simp [dec3, enc3]

private lemma sat8_canon_contradiction (v1 : Fin 3 → ZMod 5)
    (hv1 : v1 = ![1, 0, 1] ∨ v1 = ![1, 0, 2])
    {M : Multiset (Fin 3 → ZMod 5)} (hszf : IsSZF M)
    {S8 : Finset (Fin 3 → ZMod 5)} (hS8_card : S8.card = 8)
    (hS8_sub : ∀ v ∈ S8, Multiset.replicate 4 v ≤ M)
    (he0 : (![1, 0, 0] : Fin 3 → ZMod 5) ∈ S8)
    (he1 : (![0, 1, 0] : Fin 3 → ZMod 5) ∈ S8)
    (he2 : (![0, 0, 1] : Fin 3 → ZMod 5) ∈ S8)
    (hv1_mem : v1 ∈ S8)
    {x : Fin 3 → ZMod 5} (hx_mem : x ∈ M) (hx_not : x ∉ S8) : False := by
  have hchk : (match addMult4_3D dp5Init 1 0 0 with
      | none => false
      | some d1 =>
        match addMult4_3D d1 0 1 0 with
        | none => false
        | some d2 =>
          match addMult4_3D d2 0 0 1 with
          | none => false
          | some d3 =>
            match addMult4_3D d3 (enc3 v1).1 (enc3 v1).2.1 (enc3 v1).2.2 with
            | none => false
            | some d4 =>
              dfsSat8 4 d4 [(1, 0, 0), (0, 1, 0), (0, 0, 1), enc3 v1]
                (allPts3D.filter fun pt =>
                  !([(1, 0, 0), (0, 1, 0), (0, 0, 1), enc3 v1].contains pt) &&
                    okMult4_3D d4 pt.1 pt.2.1 pt.2.2)) = true := by
    rcases hv1 with rfl | rfl
    · exact sat8_orbit1_ok
    · exact sat8_orbit2_ok
  have hx0 : x ≠ 0 := fun h => hszf {0} (Multiset.singleton_le.mpr (h ▸ hx_mem)) (by simp) (by simp) (by simp)
  have hbase_nodup : ([![1, 0, 0], ![0, 1, 0], ![0, 0, 1], v1] : List (Fin 3 → ZMod 5)).Nodup := by
    rcases hv1 with rfl | rfl <;> decide
  let base4Set : Finset (Fin 3 → ZMod 5) := {![1, 0, 0], ![0, 1, 0], ![0, 0, 1], v1}
  have hbase4_sub : base4Set ⊆ S8 := by
    intro v hv
    simp only [base4Set, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl <;> assumption
  have hbase4_card : base4Set.card = 4 := by
    rcases hv1 with rfl | rfl <;> decide
  let restSet : Finset (Fin 3 → ZMod 5) := S8 \ base4Set
  have hrest_card : restSet.card = 4 := by
    have h := Finset.card_sdiff_add_card_eq_card hbase4_sub; simp only [restSet] at *; omega
  have hS8_le : (∑ v ∈ S8, Multiset.replicate 4 v) ≤ M := by
    rw [Multiset.le_iff_count]
    intro a
    rw [Multiset.count_sum']
    by_cases ha : a ∈ S8
    · rw [Finset.sum_eq_single a]
      · have hle := Multiset.le_iff_count.mp (hS8_sub a ha) a
        simpa only [Multiset.count_replicate_self] using hle
      · intro b _ hba; simp [Ne.symm hba]
      · intro h; exact absurd ha h
    · rw [Finset.sum_eq_zero]
      · exact Nat.zero_le _
      · intro b hb; simp only [Multiset.count_replicate, show b ≠ a from fun h => ha (h ▸ hb), ↓reduceIte]
  have hx_S8_le : x ::ₘ (∑ v ∈ S8, Multiset.replicate 4 v) ≤ M := by
    rw [Multiset.le_iff_count]
    intro a
    by_cases hax : a = x
    · subst a
      have hcnt0 : (∑ v ∈ S8, Multiset.replicate 4 v).count x = 0 := by
        rw [Multiset.count_sum']
        apply Finset.sum_eq_zero
        intro b hb
        simp only [Multiset.count_replicate, show b ≠ x from fun h => hx_not (h ▸ hb), ↓reduceIte]
      rw [Multiset.count_cons_self, hcnt0]
      exact Nat.one_le_iff_ne_zero.mpr (Multiset.count_ne_zero.mpr hx_mem)
    · rw [Multiset.count_cons_of_ne hax]
      exact Multiset.le_iff_count.mp hS8_le a
  have hcore_szf : IsSZF (x ::ₘ (∑ v ∈ S8, Multiset.replicate 4 v)) := isSZF_of_le hx_S8_le hszf
  have hS8_szf : IsSZF (∑ v ∈ S8, Multiset.replicate 4 v) :=
    isSZF_of_le (Multiset.le_cons_self _ _) hcore_szf
  -- Build base4 multiset M4
  let M4 : Multiset (Fin 3 → ZMod 5) :=
    Multiset.replicate 4 v1 + (Multiset.replicate 4 ![0, 0, 1] +
      (Multiset.replicate 4 ![0, 1, 0] + (Multiset.replicate 4 ![1, 0, 0] + 0)))
  have hM4_eq : M4 = ∑ v ∈ base4Set, Multiset.replicate 4 v := by
    rcases hv1 with rfl | rfl <;> (simp only [M4, base4Set, Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton, add_zero, show (![1, 0, 0] : Fin 3 → ZMod 5) ≠ ![0, 1, 0] by decide, show (![1, 0, 0] : Fin 3 → ZMod 5) ≠ ![0, 0, 1] by decide, show (![0, 1, 0] : Fin 3 → ZMod 5) ≠ ![0, 0, 1] by decide, show (![1, 0, 0] : Fin 3 → ZMod 5) ≠ ![1, 0, 1] by decide, show (![0, 1, 0] : Fin 3 → ZMod 5) ≠ ![1, 0, 1] by decide, show (![0, 0, 1] : Fin 3 → ZMod 5) ≠ ![1, 0, 1] by decide, show (![1, 0, 0] : Fin 3 → ZMod 5) ≠ ![1, 0, 2] by decide, show (![0, 1, 0] : Fin 3 → ZMod 5) ≠ ![1, 0, 2] by decide, show (![0, 0, 1] : Fin 3 → ZMod 5) ≠ ![1, 0, 2] by decide, or_self, not_false_eq_true]; ac_rfl)
  have hS8_split : (∑ v ∈ S8, Multiset.replicate 4 v) =
      (∑ v ∈ restSet, Multiset.replicate 4 v) + M4 := by
    rw [hM4_eq, ← Finset.sum_union Finset.sdiff_disjoint, Finset.sdiff_union_of_subset hbase4_sub]
  have hM4_szf : IsSZF M4 := isSZF_of_le (by rw [hS8_split]; exact Multiset.le_add_left _ _) hS8_szf
  obtain ⟨d1, ha1, hd1⟩ := addMult4_3D_sound dpValid3D_init
    (isSZF_of_le (by dsimp only [M4]; exact (Multiset.le_add_left _ _).trans ((Multiset.le_add_left _ _).trans (Multiset.le_add_left _ _))) hM4_szf)
  obtain ⟨d2, ha2, hd2⟩ := addMult4_3D_sound hd1
    (isSZF_of_le (by dsimp only [M4]; exact (Multiset.le_add_left _ _).trans (Multiset.le_add_left _ _)) hM4_szf)
  obtain ⟨d3, ha3, hd3⟩ := addMult4_3D_sound hd2
    (isSZF_of_le (by dsimp only [M4]; exact Multiset.le_add_left _ _) hM4_szf)
  obtain ⟨d4, ha4, hd4⟩ := addMult4_3D_sound hd3 hM4_szf
  have ha1' : addMult4_3D dp5Init 1 0 0 = some d1 := ha1
  have ha2' : addMult4_3D d1 0 1 0 = some d2 := ha2
  have ha3' : addMult4_3D d2 0 0 1 = some d3 := ha3
  rw [ha1'] at hchk; dsimp only at hchk
  rw [ha2'] at hchk; dsimp only at hchk
  rw [ha3'] at hchk; dsimp only at hchk
  have ha4' : addMult4_3D d3 (enc3 v1).1 (enc3 v1).2.1 (enc3 v1).2.2 = some d4 := ha4
  rw [ha4'] at hchk; dsimp only at hchk
  -- Extract ws by filtering allPts3D to restSet
  let restEnc : Finset (ℕ × ℕ × ℕ) := restSet.image enc3
  let wsEnc : List (ℕ × ℕ × ℕ) := allPts3D.filter fun pt => pt ∈ restEnc
  let ws : List (Fin 3 → ZMod 5) := wsEnc.map dec3
  have hrest_ne0 : ∀ v ∈ restSet, v ≠ 0 := fun v hv hv0 =>
    hS8_szf {0} (by
      have h1 : ({0} : Multiset _) ≤ Multiset.replicate 4 v := by rw [hv0]; decide
      exact h1.trans (Multiset.le_iff_count.mpr fun a => by
        rw [Multiset.count_sum']
        exact Finset.single_le_sum (f := fun u => (Multiset.replicate 4 u).count a)
          (fun _ _ => Nat.zero_le _) (Finset.sdiff_subset hv))) (by simp) (by simp) (by simp)
  have hwsEnc_mem : ∀ pt, pt ∈ wsEnc ↔ pt ∈ restEnc := by
    intro pt
    simp only [wsEnc, List.mem_filter, decide_eq_true_eq, and_iff_right_iff_imp]
    intro hpt
    rcases Finset.mem_image.mp hpt with ⟨v, hv, rfl⟩
    exact enc3_mem_allPts3D (hrest_ne0 v hv)
  have hwsEnc_nodup : wsEnc.Nodup := allPts3D_nodup.filter _
  have hwsEnc_len : wsEnc.length = 4 := by
    have htoFinset : wsEnc.toFinset = restEnc := by
      ext pt; simp [hwsEnc_mem]
    rw [← List.toFinset_card_of_nodup hwsEnc_nodup, htoFinset,
      Finset.card_image_of_injective restSet (fun _ _ h => enc3_inj h), hrest_card]
  have hws_map : ws.map enc3 = wsEnc := by
    simp only [ws, List.map_map]
    conv_rhs => rw [← List.map_id wsEnc]
    apply List.map_congr_left
    intro pt hpt
    rcases Finset.mem_image.mp ((hwsEnc_mem pt).mp hpt) with ⟨v, _, rfl⟩
    simp [Function.comp, dec3_enc3]
  have hws_len : ws.length = 4 := by simp [ws, hwsEnc_len]
  have hws_sum : (ws.map (Multiset.replicate 4)).sum = ∑ v ∈ restSet, Multiset.replicate 4 v := by
    have hws_nodup : ws.Nodup := by
      have : (ws.map enc3).Nodup := by rw [hws_map]; exact hwsEnc_nodup
      exact List.Nodup.of_map enc3 this
    have hws_toFinset : ws.toFinset = restSet := by
      ext v
      simp only [List.mem_toFinset, ws, List.mem_map]
      constructor
      · rintro ⟨pt, hpt, rfl⟩
        rcases Finset.mem_image.mp ((hwsEnc_mem pt).mp hpt) with ⟨u, hu, rfl⟩
        simpa [dec3_enc3] using hu
      · intro hv
        exact ⟨enc3 v, (hwsEnc_mem _).mpr (Finset.mem_image_of_mem enc3 hv), dec3_enc3 v⟩
    rw [← hws_toFinset, ← List.sum_toFinset _ hws_nodup]
  have hws_sub_cands : (ws.map enc3).Sublist
      (allPts3D.filter fun pt =>
        !([(1, 0, 0), (0, 1, 0), (0, 0, 1), enc3 v1].contains pt) &&
          okMult4_3D d4 pt.1 pt.2.1 pt.2.2) := by
    rw [hws_map]
    have hfilt : wsEnc = allPts3D.filter (fun pt => pt ∈ restEnc) := rfl
    rw [hfilt]
    have hsub1 : (allPts3D.filter fun pt => pt ∈ restEnc).Sublist allPts3D := List.filter_sublist
    have hself : (allPts3D.filter fun pt => pt ∈ restEnc).filter
        (fun pt => !([(1, 0, 0), (0, 1, 0), (0, 0, 1), enc3 v1].contains pt) &&
          okMult4_3D d4 pt.1 pt.2.1 pt.2.2) =
        allPts3D.filter fun pt => pt ∈ restEnc := by
      rw [List.filter_eq_self]
      intro pt hpt
      have hptR : pt ∈ restEnc := (hwsEnc_mem pt).mp hpt
      rcases Finset.mem_image.mp hptR with ⟨v, hv, rfl⟩
      simp only [Bool.and_eq_true, Bool.not_eq_true']
      constructor
      · cases hc : ([(1, 0, 0), (0, 1, 0), (0, 0, 1), enc3 v1] : List _).contains (enc3 v)
        · rfl
        · exfalso
          have hmem := List.elem_iff.mp hc
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
          have hv_in_base : v ∈ base4Set := by
            simp only [base4Set, Finset.mem_insert, Finset.mem_singleton]
            rcases hmem with h | h | h | h
            · left; exact enc3_inj h
            · right; left; exact enc3_inj h
            · right; right; left; exact enc3_inj h
            · right; right; right; exact enc3_inj h
          exact (Finset.mem_sdiff.mp hv).2 hv_in_base
      · have hle_v : Multiset.replicate 4 v ≤ ∑ u ∈ restSet, Multiset.replicate 4 u := by
          rw [Multiset.le_iff_count]; intro a; rw [Multiset.count_sum']
          exact Finset.single_le_sum (f := fun u => (Multiset.replicate 4 u).count a)
            (fun _ _ => Nat.zero_le _) hv
        exact okMult4_3D_sound hd4 (isSZF_of_le (by rw [hS8_split]; exact add_le_add hle_v le_rfl) hS8_szf)
    rw [← hself]
    exact hsub1.filter _
  obtain ⟨dp', hdp', hsat⟩ := dfsSat8_sound ws M4 d4
    [(1, 0, 0), (0, 1, 0), (0, 0, 1), enc3 v1] _ hd4 (by rwa [hws_len]) hws_sub_cands
    (by rw [hws_sum, ← hS8_split]; exact hS8_szf)
  have hx_not_core : enc3 x ∉ (ws.reverse.map enc3 ++ [(1, 0, 0), (0, 1, 0), (0, 0, 1), enc3 v1]) := by
    intro hmem
    simp only [List.mem_append, List.mem_map, List.mem_reverse, List.mem_cons,
      List.not_mem_nil, or_false] at hmem
    rcases hmem with ⟨u, hu, heq⟩ | h | h | h | h
    · have hux : u = x := enc3_inj heq
      subst hux
      have h1 : enc3 u ∈ wsEnc := by rw [← hws_map]; exact List.mem_map_of_mem hu
      rcases Finset.mem_image.mp ((hwsEnc_mem _).mp h1) with ⟨w, hw, hwu⟩
      have : w = u := enc3_inj hwu
      subst this
      exact hx_not (Finset.sdiff_subset hw)
    · exact hx_not (enc3_inj (h.trans (show (1, 0, 0) = enc3 ![1, 0, 0] from rfl)) ▸ he0)
    · exact hx_not (enc3_inj (h.trans (show (0, 1, 0) = enc3 ![0, 1, 0] from rfl)) ▸ he1)
    · exact hx_not (enc3_inj (h.trans (show (0, 0, 1) = enc3 ![0, 0, 1] from rfl)) ▸ he2)
    · exact hx_not (enc3_inj h ▸ hv1_mem)
  rw [hws_sum, ← hS8_split] at hdp'
  exact isSaturated3D_contradiction hdp' hsat hx0 hx_not_core hcore_szf

private lemma nine_v2_candidates :
    ∀ x z : ZMod 5, x ≠ 0 → z ≠ 0 →
      (∃ a b c : Fin 5, a.val + b.val + c.val ≥ 1 ∧ a.val + b.val + c.val ≤ 5 ∧
        (a.val : ZMod 5) + (c.val : ZMod 5) * x = 0 ∧
        (b.val : ZMod 5) + (c.val : ZMod 5) * z = 0) ∨
      (x, z) ∈ ([(1, 1), (1, 4), (4, 1), (1, 2), (1, 3), (2, 1), (3, 1), (2, 3), (3, 2)] : List (ZMod 5 × ZMod 5)) := by
  decide

private def orbitEquiv (x z : ZMod 5) :
    (Fin 3 → ZMod 5) ≃ₗ[ZMod 5] (Fin 3 → ZMod 5) :=
  let mk (a11 a13 a31 a33 : ZMod 5) (hdet : a11 * a33 - a13 * a31 ≠ 0) :
      (Fin 3 → ZMod 5) ≃ₗ[ZMod 5] (Fin 3 → ZMod 5) :=
    let d := a11 * a33 - a13 * a31
    { toFun := fun v => ![a11 * v 0 + a13 * v 2, v 1, a31 * v 0 + a33 * v 2]
      invFun := fun w => ![d⁻¹ * (a33 * w 0 - a13 * w 2), w 1, d⁻¹ * (-a31 * w 0 + a11 * w 2)]
      map_add' := fun u v => by funext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c v => by funext i; fin_cases i <;> simp <;> ring
      left_inv := fun v => by
        funext i; fin_cases i
        · change d⁻¹ * (a33 * (a11 * v 0 + a13 * v 2) - a13 * (a31 * v 0 + a33 * v 2)) = v 0
          dsimp only [d]; field_simp [hdet]; ring
        · change v 1 = v 1; rfl
        · change d⁻¹ * (-a31 * (a11 * v 0 + a13 * v 2) + a11 * (a31 * v 0 + a33 * v 2)) = v 2
          dsimp only [d]; field_simp [hdet]; ring
      right_inv := fun w => by
        funext i; fin_cases i
        · change a11 * (d⁻¹ * (a33 * w 0 - a13 * w 2)) + a13 * (d⁻¹ * (-a31 * w 0 + a11 * w 2)) = w 0
          dsimp only [d]; field_simp [hdet]; ring
        · change w 1 = w 1; rfl
        · dsimp only
          change a31 * (d⁻¹ * (a33 * w 0 - a13 * w 2)) + a33 * (d⁻¹ * (-a31 * w 0 + a11 * w 2)) = w 2
          have hd : d ≠ 0 := hdet
          have h1 : a31 * (d⁻¹ * (a33 * w 0 - a13 * w 2)) + a33 * (d⁻¹ * (-a31 * w 0 + a11 * w 2)) =
              d⁻¹ * ((a11 * a33 - a13 * a31) * w 2) := by ring
          rw [h1]; change d⁻¹ * (d * w 2) = w 2; exact inv_mul_cancel_left₀ hd (w 2) }
  if (x, z) = (1, 4) then mk 1 0 1 1 (by decide)
  else if (x, z) = (4, 1) then mk 1 1 0 1 (by decide)
  else if (x, z) = (1, 3) then mk 1 0 2 1 (by decide)
  else if (x, z) = (2, 3) then mk 1 1 0 2 (by decide)
  else if (x, z) = (2, 1) then mk 0 1 1 0 (by decide)
  else if (x, z) = (3, 1) then mk 0 1 1 2 (by decide)
  else if (x, z) = (3, 2) then mk 1 1 2 0 (by decide)
  else LinearEquiv.refl (ZMod 5) (Fin 3 → ZMod 5)

private lemma orbitEquiv_maps_four (x z : ZMod 5)
    (hmem : (x, z) ∈ ([(1, 1), (1, 4), (4, 1), (1, 2), (1, 3), (2, 1), (3, 1), (2, 3), (3, 2)] : List (ZMod 5 × ZMod 5))) :
    let T := orbitEquiv x z
    ∃ v1 : Fin 3 → ZMod 5, (v1 = ![1, 0, 1] ∨ v1 = ![1, 0, 2]) ∧
      ({T ![1, 0, 0], T ![0, 1, 0], T ![0, 0, 1], T ![x, 0, z]} : Finset (Fin 3 → ZMod 5)) =
        {![1, 0, 0], ![0, 1, 0], ![0, 0, 1], v1} := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨![1, 0, 1], Or.inl rfl, by decide⟩
  · exact ⟨![1, 0, 1], Or.inl rfl, by decide⟩
  · exact ⟨![1, 0, 1], Or.inl rfl, by decide⟩
  · exact ⟨![1, 0, 2], Or.inr rfl, by decide⟩
  · exact ⟨![1, 0, 2], Or.inr rfl, by decide⟩
  · exact ⟨![1, 0, 2], Or.inr rfl, by decide⟩
  · exact ⟨![1, 0, 2], Or.inr rfl, by decide⟩
  · exact ⟨![1, 0, 2], Or.inr rfl, by decide⟩
  · exact ⟨![1, 0, 2], Or.inr rfl, by decide⟩

private lemma exists_linearEquiv_basis3 {v0 v1 v2 : Fin 3 → ZMod 5}
    (hli : LinearIndependent (ZMod 5) ![v0, v1, v2]) :
    ∃ T : (Fin 3 → ZMod 5) ≃ₗ[ZMod 5] (Fin 3 → ZMod 5),
      T v0 = ![1, 0, 0] ∧ T v1 = ![0, 1, 0] ∧ T v2 = ![0, 0, 1] := by
  have hcard : Fintype.card (Fin 3) = Module.finrank (ZMod 5) (Fin 3 → ZMod 5) := by
    simp
  let b : Module.Basis (Fin 3) (ZMod 5) (Fin 3 → ZMod 5) :=
    basisOfLinearIndependentOfCardEqFinrank hli hcard
  refine ⟨b.equivFun, ?_, ?_, ?_⟩
  · have h0 : b 0 = v0 := by simp [b]
    funext i; rw [← h0, b.equivFun_self]; fin_cases i <;> decide
  · have h1 : b 1 = v1 := by simp [b]
    funext i; rw [← h1, b.equivFun_self]; fin_cases i <;> decide
  · have h2 : b 2 = v2 := by simp [b]
    funext i; rw [← h2, b.equivFun_self]; fin_cases i <;> decide

private lemma exists_linearEquiv_send_to_e2 {v0 : Fin 3 → ZMod 5} (hv0 : v0 ≠ 0) :
    ∃ T : (Fin 3 → ZMod 5) ≃ₗ[ZMod 5] (Fin 3 → ZMod 5), T v0 = ![0, 0, 1] := by
  obtain ⟨u, w, hli3⟩ : ∃ u w : Fin 3 → ZMod 5, LinearIndependent (ZMod 5) ![u, w, v0] := by
    -- Pick two standard basis vectors completing v0 to a basis
    have hne : v0 0 ≠ 0 ∨ v0 1 ≠ 0 ∨ v0 2 ≠ 0 := by
      by_contra h; push Not at h; exact hv0 (by funext i; fin_cases i <;> simp [h])
    rcases hne with h0 | h1 | h2
    · refine ⟨![0, 1, 0], ![0, 0, 1], ?_⟩
      rw [Fintype.linearIndependent_iff]; intro g hg i
      have c0 := congrFun hg 0; have c1 := congrFun hg 1; have c2 := congrFun hg 2
      simp only [Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons, mul_zero, zero_add, add_zero, mul_one, Pi.zero_apply] at c0 c1 c2
      have hg2 : g 2 = 0 := (mul_eq_zero.mp c0).resolve_right h0
      have hg0 : g 0 = 0 := by simpa [hg2] using c1
      have hg1 : g 1 = 0 := by simpa [hg2] using c2
      fin_cases i <;> assumption
    · refine ⟨![1, 0, 0], ![0, 0, 1], ?_⟩
      rw [Fintype.linearIndependent_iff]; intro g hg i
      have c0 := congrFun hg 0; have c1 := congrFun hg 1; have c2 := congrFun hg 2
      simp only [Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons, mul_zero, zero_add, add_zero, mul_one, Pi.zero_apply] at c0 c1 c2
      have hg2 : g 2 = 0 := (mul_eq_zero.mp c1).resolve_right h1
      have hg0 : g 0 = 0 := by simpa [hg2] using c0
      have hg1 : g 1 = 0 := by simpa [hg2] using c2
      fin_cases i <;> assumption
    · refine ⟨![1, 0, 0], ![0, 1, 0], ?_⟩
      rw [Fintype.linearIndependent_iff]; intro g hg i
      have c0 := congrFun hg 0; have c1 := congrFun hg 1; have c2 := congrFun hg 2
      simp only [Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons, mul_zero, zero_add, add_zero, mul_one, Pi.zero_apply] at c0 c1 c2
      have hg2 : g 2 = 0 := (mul_eq_zero.mp c2).resolve_right h2
      have hg0 : g 0 = 0 := by simpa [hg2] using c0
      have hg1 : g 1 = 0 := by simpa [hg2] using c1
      fin_cases i <;> assumption
  obtain ⟨T, _, _, hT2⟩ := exists_linearEquiv_basis3 hli3
  exact ⟨T, hT2⟩

private def projXY (v : Fin 3 → ZMod 5) : Fin 2 → ZMod 5 := ![v 0, v 1]

private def liftPlane (k : Fin 6) : (Fin 2 → ZMod 5) →ₗ[ZMod 5] (Fin 3 → ZMod 5) where
  toFun u := ![u 0 * stdDir2 k 0, u 0 * stdDir2 k 1, u 1]
  map_add' u v := by funext i; fin_cases i <;> simp [add_mul]
  map_smul' c u := by funext i; fin_cases i <;> simp [mul_assoc]

private lemma liftPlane_inj (k : Fin 6) : Function.Injective (liftPlane k) := by
  intro u v h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  simp only [liftPlane, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at h0 h1 h2
  funext i; fin_cases i
  · fin_cases k <;> simp [stdDir2] at h0 h1 <;> assumption
  · exact h2

private def unliftPlane (v : Fin 3 → ZMod 5) : Fin 2 → ZMod 5 :=
  ![dir2Coord (projXY v), v 2]

private lemma liftPlane_unliftPlane {k : Fin 6} {v : Fin 3 → ZMod 5}
    (hv : projXY v = 0 ∨ dir2Idx (projXY v) = k) :
    liftPlane k (unliftPlane v) = v := by
  rcases hv with h0 | hk
  · have hv0 : v 0 = 0 := by simpa [projXY] using congrFun h0 0
    have hv1 : v 1 = 0 := by simpa [projXY] using congrFun h0 1
    funext i; fin_cases i <;> simp [liftPlane, unliftPlane, projXY, dir2Coord, hv0, hv1]
  · have hr := dir2_recon (projXY v)
    rw [hk] at hr
    have h0 := congrFun hr 0
    have h1 := congrFun hr 1
    simp only [Pi.smul_apply, smul_eq_mul] at h0 h1
    have hv0 : (projXY v) 0 = v 0 := rfl
    have hv1 : (projXY v) 1 = v 1 := rfl
    rw [hv0] at h0; rw [hv1] at h1
    funext i; fin_cases i
    · simpa [liftPlane, unliftPlane] using h0
    · simpa [liftPlane, unliftPlane] using h1
    · simp [liftPlane, unliftPlane]

private lemma unliftPlane_line0 {v : Fin 3 → ZMod 5}
    (hv : projXY v = 0) : dir2Idx (unliftPlane v) = 0 := by
  have hv0 : v 0 = 0 := by simpa [projXY] using congrFun hv 0
  have hv1 : v 1 = 0 := by simpa [projXY] using congrFun hv 1
  simp [unliftPlane, dir2Idx, projXY, dir2Coord, hv0, hv1]

private lemma unliftPlane_ne_line0 {v : Fin 3 → ZMod 5}
    (hv : projXY v ≠ 0) : dir2Idx (unliftPlane v) ≠ 0 := by
  have hc : dir2Coord (projXY v) ≠ 0 := by
    intro h0; have := dir2_recon (projXY v); rw [h0, zero_smul] at this; exact hv this.symm
  simp only [unliftPlane, dir2Idx, Matrix.cons_val_zero, hc, ↓reduceIte]
  split <;> decide

/-- **Theorem 4 (Self-Contained `η(C_5^3) ≤ 47`)**:
Every sequence of length `47` over `C_5^3` contains a nonempty zero-sum subsequence of length `≤ 5`. -/
theorem hasBoundedZeroSum_five_cube_47 (S : Fin 47 → (Fin 3 → ZMod 5)) :
    HasBoundedZeroSum 5 S := by
  by_contra hno
  let M0 : Multiset (Fin 3 → ZMod 5) := Finset.univ.val.map S
  have hM0_card : M0.card = 47 := by simp [M0]
  have hM0_szf : IsSZF M0 := by
    intro s hs h1 h5 hsum
    obtain ⟨t, ht, rfl⟩ := multiset_exists_le_of_le_map hs
    have ht_nd : t.Nodup := Multiset.nodup_of_le ht (Finset.univ : Finset (Fin 47)).nodup
    let I : Finset (Fin 47) := ⟨t, ht_nd⟩
    have hI1 : 1 ≤ I.card := by simpa [I] using h1
    have hIpos : 0 < I.card := by omega
    exact hno ⟨I, Finset.card_pos.mp hIpos, by simpa [I] using h5,
      by simpa [I, Finset.sum_eq_multiset_sum] using hsum⟩
  have hM0_ne0 : ∀ v ∈ M0, v ≠ 0 := fun v hv hv0 =>
    hM0_szf {0} (Multiset.singleton_le.mpr (hv0 ▸ hv)) (by simp) (by simp) (by simp)
  -- Pick a nonzero vector in M0 whose 1D line maximizes weight
  let lineWt (v : Fin 3 → ZMod 5) : ℕ :=
    (M0.filter fun u => ∃ c : ZMod 5, u = c • v).card
  have hne_univ : (Finset.univ : Finset (Fin 47)).Nonempty := ⟨0, Finset.mem_univ _⟩
  obtain ⟨i0, _, hi0_max⟩ := Finset.exists_max_image Finset.univ (fun i => lineWt (S i)) hne_univ
  have hv0_ne0 : S i0 ≠ 0 := hM0_ne0 (S i0) (Multiset.mem_map_of_mem S (Finset.mem_univ i0))
  obtain ⟨T0, hT0⟩ := exists_linearEquiv_send_to_e2 hv0_ne0
  let M : Multiset (Fin 3 → ZMod 5) := M0.map T0
  have hM_card : M.card = 47 := by simp [M, hM0_card]
  have hM_szf : IsSZF M := isSZF_map_addEquiv T0.toAddEquiv hM0_szf
  have hM_ne0 : ∀ v ∈ M, v ≠ 0 := fun v hv hv0 =>
    hM_szf {0} (Multiset.singleton_le.mpr (hv0 ▸ hv)) (by simp) (by simp) (by simp)
  -- Line weight bound in M: every 1D line has weight ≤ m = weight on ![0, 0, 1]
  let m : ℕ := (M.filter fun v => projXY v = 0).card
  have hm_eq : m = lineWt (S i0) := by
    simp only [m, M, lineWt, Multiset.filter_map, Multiset.card_map]
    congr 1
    apply Multiset.filter_congr
    intro u _
    constructor
    · intro hproj
      have hu0 : (T0 u) 0 = 0 := by simpa [projXY] using congrFun hproj 0
      have hu1 : (T0 u) 1 = 0 := by simpa [projXY] using congrFun hproj 1
      refine ⟨(T0 u) 2, T0.injective ?_⟩
      rw [map_smul, hT0]
      funext j; fin_cases j <;> simp [hu0, hu1]
    · rintro ⟨c, rfl⟩
      change projXY (T0 (c • S i0)) = 0
      rw [map_smul, hT0]
      funext j; fin_cases j <;> simp [projXY]
  have hm_ge1 : 1 ≤ m := by
    rw [hm_eq]
    have hmem : S i0 ∈ M0.filter (fun u => ∃ c : ZMod 5, u = c • S i0) :=
      Multiset.mem_filter.mpr ⟨Multiset.mem_map_of_mem S (Finset.mem_univ i0), 1, by simp⟩
    exact Nat.one_le_iff_ne_zero.mpr (Multiset.card_pos.mpr (by intro h0; simp [h0] at hmem)).ne'
  have hm_le4 : m ≤ 4 := by
    have hC_szf : IsSZF ((M.filter fun v => projXY v = 0).map fun v => v 2) := by
      intro s hs h1 h5 hsum
      obtain ⟨t, ht, rfl⟩ := multiset_exists_le_of_le_map hs
      have htsum : t.sum = 0 := by
        have hrecon : t = (t.map fun v => v 2).map (fun c : ZMod 5 => ![0, 0, c]) := by
          rw [Multiset.map_map]; conv_lhs => rw [← Multiset.map_id' t]
          apply Multiset.map_congr rfl; intro v hv
          have hp := (Multiset.mem_filter.mp (Multiset.mem_of_le ht hv)).2
          funext j; fin_cases j
          · simpa [projXY] using congrFun hp 0
          · simpa [projXY] using congrFun hp 1
          · rfl
        rw [hrecon]
        have hlin : ((t.map fun v => v 2).map fun c : ZMod 5 => ![0, 0, c]).sum =
            ![0, 0, (t.map fun v => v 2).sum] := by
          clear h1 h5 hsum ht hrecon
          induction (t.map fun v => v 2) using Multiset.induction_on with
          | empty => funext j; fin_cases j <;> simp
          | cons a u ih => rw [Multiset.map_cons, Multiset.sum_cons, ih, Multiset.sum_cons]
                           funext j; fin_cases j <;> simp
        rw [hlin, hsum]; funext j; fin_cases j <;> simp
      exact hM_szf t (ht.trans (Multiset.filter_le _ M)) (by simpa using h1) (by simpa using h5) htsum
    simpa [m] using zmod5_multiset_card_le_four hC_szf
  have hline_max_M : ∀ w : Fin 3 → ZMod 5, w ≠ 0 →
      (M.filter fun v => ∃ c : ZMod 5, v = c • w).card ≤ m := by
    intro w hw
    by_cases hhit : (M.filter fun v => ∃ c : ZMod 5, v = c • w).card = 0
    · omega
    · obtain ⟨v, hv⟩ := Multiset.exists_mem_of_ne_zero (Multiset.card_pos.mp (Nat.pos_of_ne_zero hhit))
      rcases Multiset.mem_filter.mp hv with ⟨hvM, c, rfl⟩
      have hc : c ≠ 0 := fun h0 => hM_ne0 _ hvM (by simp [h0])
      rcases Multiset.mem_map.mp hvM with ⟨u, huM0, huT⟩
      rcases Multiset.mem_map.mp huM0 with ⟨j, _, rfl⟩
      have hsame : (M.filter fun v => ∃ a : ZMod 5, v = a • w).card = lineWt (S j) := by
        simp only [M, lineWt, Multiset.filter_map, Multiset.card_map]
        congr 1; apply Multiset.filter_congr; intro x _
        constructor
        · rintro ⟨a, ha⟩
          refine ⟨a * c⁻¹, T0.injective ?_⟩
          rw [ha, map_smul, huT, smul_smul, mul_assoc, inv_mul_cancel₀ hc, mul_one]
        · rintro ⟨b, rfl⟩
          exact ⟨b * c, by rw [map_smul, huT, smul_smul]⟩
      rw [hsame, hm_eq]
      exact hi0_max j (Finset.mem_univ j)
  -- Partition M \ {projXY = 0} into 6 slices Mk
  let Mk (k : Fin 6) : Multiset (Fin 3 → ZMod 5) :=
    M.filter fun v => projXY v ≠ 0 ∧ dir2Idx (projXY v) = k
  let Pk (k : Fin 6) : Multiset (Fin 2 → ZMod 5) :=
    (M.filter fun v => projXY v = 0 ∨ dir2Idx (projXY v) = k).map (unliftPlane)
  have hPk_szf : ∀ k : Fin 6, IsSZF (Pk k) := by
    intro k s hs h1 h5 hsum
    obtain ⟨t, ht, rfl⟩ := multiset_exists_le_of_le_map hs
    have htsum : t.sum = 0 := by
      have hrecon : t = (t.map (unliftPlane)).map (liftPlane k) := by
        rw [Multiset.map_map]; conv_lhs => rw [← Multiset.map_id' t]
        apply Multiset.map_congr rfl; intro v hv
        exact (liftPlane_unliftPlane (Multiset.mem_filter.mp (Multiset.mem_of_le ht hv)).2).symm
      rw [hrecon, ← map_multiset_sum (liftPlane k), hsum, map_zero]
    exact hM_szf t (ht.trans (Multiset.filter_le _ M)) (by simpa using h1) (by simpa using h5) htsum
  have hPk_card : ∀ k : Fin 6, (Pk k).card = m + (Mk k).card := by
    intro k
    simp only [Pk, Multiset.card_map, m, Mk]
    have hdisj : (M.filter fun v => projXY v = 0 ∨ dir2Idx (projXY v) = k) =
        (M.filter fun v => projXY v = 0) + (M.filter fun v => projXY v ≠ 0 ∧ dir2Idx (projXY v) = k) := by
      ext v; rw [Multiset.count_add, Multiset.count_filter, Multiset.count_filter, Multiset.count_filter]
      by_cases h0 : projXY v = 0 <;> by_cases hk : dir2Idx (projXY v) = k <;> simp [h0, hk]
    rw [hdisj, Multiset.card_add]
  have hPk_line0 : ∀ k : Fin 6, ((Pk k).filter fun u => dir2Idx u = 0).card = m := by
    intro k
    simp only [Pk, Multiset.filter_map, Multiset.card_map, m]
    congr 1; ext v
    rw [Multiset.count_filter, Multiset.count_filter, Multiset.count_filter]
    by_cases h0 : projXY v = 0
    · simp [h0, Function.comp, unliftPlane_line0 h0]
    · by_cases hk : dir2Idx (projXY v) = k
      · simp [h0, Function.comp, unliftPlane_ne_line0 h0]
      · simp [h0, hk]
  have hPk_linemax : ∀ (k l : Fin 6), ((Pk k).filter fun u => dir2Idx u = l).card ≤ m := by
    intro k l
    have hle : ((Pk k).filter fun u => dir2Idx u = l).card ≤
        (M.filter fun v => ∃ c : ZMod 5, v = c • liftPlane k (stdDir2 l)).card := by
      simp only [Pk, Multiset.filter_map, Multiset.card_map]
      apply Multiset.card_le_card
      rw [Multiset.le_iff_count]; intro v
      rw [Multiset.count_filter, Multiset.count_filter, Multiset.count_filter]
      split_ifs with h1 h2 h3
      · exact le_rfl
      · exfalso; apply h3
        refine ⟨dir2Coord (unliftPlane v), ?_⟩
        have h1' : dir2Idx (unliftPlane v) = l := h1
        rw [← map_smul, ← h1', dir2_recon, liftPlane_unliftPlane h2]
      all_goals exact Nat.zero_le _
    have hdir_ne0 : liftPlane k (stdDir2 l) ≠ 0 := by
      intro h0
      have hstd0 : stdDir2 l = 0 := liftPlane_inj k (by rwa [map_zero])
      fin_cases l <;> exact absurd hstd0 (by decide)
    exact hle.trans (hline_max_M _ hdir_ne0)
  have hpart_sum : m + ∑ k : Fin 6, (Mk k).card = 47 := by
    rw [← hM_card]
    have hdecomp : M = (M.filter fun v => projXY v = 0) + ∑ k : Fin 6, Mk k := by
      ext v
      rw [Multiset.count_add, Multiset.count_sum', Multiset.count_filter]
      by_cases h0 : projXY v = 0
      · simp only [h0, ↓reduceIte]
        have hzero : ∀ k : Fin 6, (Mk k).count v = 0 := fun k => by
          rw [Multiset.count_filter]; simp [h0]
        simp [hzero]
      · simp only [h0, ↓reduceIte, zero_add]
        rw [Finset.sum_eq_single (dir2Idx (projXY v))]
        · rw [Multiset.count_filter]; simp [h0]
        · intro k _ hk; rw [Multiset.count_filter]; simp [h0, Ne.symm hk]
        · intro h; exact absurd (Finset.mem_univ _) h
    conv_rhs => rw [hdecomp]
    simp [m, Multiset.card_sum]
  -- Eliminate m = 1, 2, 3 via f(5,1)=5, f(5,2)=8, f(5,3)=9
  have hm4 : m = 4 := by
    by_contra hne4
    have hm123 : m = 1 ∨ m = 2 ∨ m = 3 := by omega
    have hbound : ∀ k : Fin 6, (Mk k).card ≤ (if m = 1 then 5 else if m = 2 then 8 else 9) - m := by
      intro k
      have h1 := plane2D_card_bound_m123 (hPk_szf k) hm123 (hPk_line0 k) (hPk_linemax k)
      have h2 := hPk_card k
      omega
    have hsum_le : ∑ k : Fin 6, (Mk k).card ≤
        6 * ((if m = 1 then 5 else if m = 2 then 8 else 9) - m) := by
      have := Finset.sum_le_sum (s := Finset.univ) (fun k _ => hbound k)
      simpa using this
    rcases hm123 with h1 | h2 | h3
    · rw [h1] at hsum_le hpart_sum; norm_num at hsum_le; omega
    · rw [h2] at hsum_le hpart_sum; norm_num at hsum_le; omega
    · rw [h3] at hsum_le hpart_sum; norm_num at hsum_le; omega
  -- Now m = 4! Apply 2D mult-4 structure and 6-plane pigeonhole
  have hstruct : ∀ k : Fin 6,
      (Mk k).card ≤ 8 ∧
      ((Mk k).card = 8 → (Finset.univ.filter fun l : Fin 6 =>
        l ≠ 0 ∧ ((Pk k).filter fun u => dir2Idx u = l).card = 4).card = 2) ∧
      ((Mk k).card = 7 → 1 ≤ (Finset.univ.filter fun l : Fin 6 =>
        l ≠ 0 ∧ ((Pk k).filter fun u => dir2Idx u = l).card = 4).card) := by
    intro k
    have hs := plane2D_mult4_struct (hPk_szf k) (by rw [hPk_line0 k, hm4])
    have hc : (Pk k).card - 4 = (Mk k).card := by rw [hPk_card k, hm4]; omega
    simpa [hc] using hs
  let Aset : Finset (Fin 6) := Finset.univ.filter fun k => (Mk k).card = 8
  let Bset : Finset (Fin 6) := Finset.univ.filter fun k => (Mk k).card = 7
  have hab_le6 : Aset.card + Bset.card ≤ 6 := by
    have hdisj : Disjoint Aset Bset := Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by omega)
    rw [← Finset.card_union_of_disjoint hdisj]
    exact (Finset.card_le_univ _).trans (by simp)
  have hsum_ge43 : 8 * Aset.card + 7 * Bset.card + 6 * (6 - Aset.card - Bset.card) ≥ 43 := by
    have hle : ∑ k : Fin 6, (Mk k).card ≤
        ∑ k : Fin 6, (if (Mk k).card = 8 then 8 else if (Mk k).card = 7 then 7 else 6) := by
      apply Finset.sum_le_sum; intro k _
      have hk8 := (hstruct k).1
      split_ifs <;> omega
    have hrhs : ∑ k : Fin 6, (if (Mk k).card = 8 then 8 else if (Mk k).card = 7 then 7 else 6) =
        8 * Aset.card + 7 * Bset.card + 6 * (6 - Aset.card - Bset.card) := by
      have hrewrite : ∀ k : Fin 6,
          (if (Mk k).card = 8 then 8 else if (Mk k).card = 7 then 7 else 6) =
          6 + (if (Mk k).card = 8 then 2 else 0) + (if (Mk k).card = 7 then 1 else 0) := by
        intro k; split_ifs <;> omega
      simp_rw [hrewrite, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
      change 6 * 6 + Aset.card * 2 + Bset.card * 1 = _
      omega
    omega
  obtain ⟨ha_ge1, hab_ge4, htot_ge8⟩ := pigeonhole_6planes Aset.card Bset.card hab_le6 hsum_ge43
  -- Extract the multiplicity-4 vector v0 on line ![0,0,1]
  have hC0_szf : IsSZF ((M.filter fun v => projXY v = 0).map fun v => v 2) := by
    intro s hs h1 h5 hsum
    obtain ⟨t, ht, rfl⟩ := multiset_exists_le_of_le_map hs
    have htsum : t.sum = 0 := by
      have hrecon : t = (t.map fun v => v 2).map (fun c : ZMod 5 => ![0, 0, c]) := by
        rw [Multiset.map_map]; conv_lhs => rw [← Multiset.map_id' t]
        apply Multiset.map_congr rfl; intro v hv
        have hp := (Multiset.mem_filter.mp (Multiset.mem_of_le ht hv)).2
        funext j; fin_cases j
        · simpa [projXY] using congrFun hp 0
        · simpa [projXY] using congrFun hp 1
        · rfl
      rw [hrecon]
      have hlin : ((t.map fun v => v 2).map fun c : ZMod 5 => ![0, 0, c]).sum =
          ![0, 0, (t.map fun v => v 2).sum] := by
        clear h1 h5 hsum ht hrecon
        induction (t.map fun v => v 2) using Multiset.induction_on with
        | empty => funext j; fin_cases j <;> simp
        | cons a u ih => rw [Multiset.map_cons, Multiset.sum_cons, ih, Multiset.sum_cons]
                         funext j; fin_cases j <;> simp
      rw [hlin, hsum]; funext j; fin_cases j <;> simp
    exact hM_szf t (ht.trans (Multiset.filter_le _ M)) (by simpa using h1) (by simpa using h5) htsum
  obtain ⟨g0, hg0, hC0_rep⟩ := zmod5_card4_eq_replicate hC0_szf (by simp [m, hm4])
  let v0 : Fin 3 → ZMod 5 := ![0, 0, g0]
  have hv0_rep : Multiset.replicate 4 v0 ≤ M := by
    have h1 : M.filter (fun v => projXY v = 0) = Multiset.replicate 4 v0 := by
      have hrecon : M.filter (fun v => projXY v = 0) =
          ((M.filter fun v => projXY v = 0).map fun v => v 2).map (fun c : ZMod 5 => ![0, 0, c]) := by
        rw [Multiset.map_map]; conv_lhs => rw [← Multiset.map_id' (M.filter _)]
        apply Multiset.map_congr rfl; intro v hv
        have hp := (Multiset.mem_filter.mp hv).2
        funext j; fin_cases j
        · simpa [projXY] using congrFun hp 0
        · simpa [projXY] using congrFun hp 1
        · rfl
      rw [hrecon, hC0_rep]; rfl
    rw [← h1]; exact Multiset.filter_le _ M
  -- Extract multiplicity-4 vectors from every (k, l) with l ≠ 0 and weight 4 in Pk k
  have hkl_vec : ∀ (k l : Fin 6), l ≠ 0 → ((Pk k).filter fun u => dir2Idx u = l).card = 4 →
      ∃ v : Fin 3 → ZMod 5, projXY v ≠ 0 ∧ dir2Idx (projXY v) = k ∧
        dir2Idx (unliftPlane v) = l ∧ Multiset.replicate 4 v ≤ M := by
    intro k l hl0 hcard4
    have hCl_szf : IsSZF (((Pk k).filter fun u => dir2Idx u = l).map dir2Coord) := by
      intro s hs h1 h5 hsum
      obtain ⟨t, ht, rfl⟩ := multiset_exists_le_of_le_map hs
      have htsum : t.sum = 0 := by
        have hrecon : t = (t.map dir2Coord).map (fun c : ZMod 5 => c • stdDir2 l) := by
          rw [Multiset.map_map]; conv_lhs => rw [← Multiset.map_id' t]
          apply Multiset.map_congr rfl; intro u hu
          have hl' := (Multiset.mem_filter.mp (Multiset.mem_of_le ht hu)).2
          simpa [Function.comp, hl'] using (dir2_recon u).symm
        rw [hrecon]
        have hlin : ((t.map dir2Coord).map fun c : ZMod 5 => c • stdDir2 l).sum =
            (t.map dir2Coord).sum • stdDir2 l := by
          clear h1 h5 hsum ht hrecon
          induction (t.map dir2Coord) using Multiset.induction_on with
          | empty => simp
          | cons a u ih => simp [ih, add_smul]
        rw [hlin, hsum, zero_smul]
      exact hPk_szf k t (ht.trans (Multiset.filter_le _ _)) (by simpa using h1) (by simpa using h5) htsum
    obtain ⟨g, hg, hrep⟩ := zmod5_card4_eq_replicate hCl_szf (by simp [hcard4])
    let u0 : Fin 2 → ZMod 5 := g • stdDir2 l
    let v : Fin 3 → ZMod 5 := liftPlane k u0
    have hrec_l : (Pk k).filter (fun u => dir2Idx u = l) = Multiset.replicate 4 u0 := by
      have h1 : (Pk k).filter (fun u => dir2Idx u = l) =
          (((Pk k).filter fun u => dir2Idx u = l).map dir2Coord).map (fun c : ZMod 5 => c • stdDir2 l) := by
        rw [Multiset.map_map]; conv_lhs => rw [← Multiset.map_id' ((Pk k).filter fun u => dir2Idx u = l)]
        apply Multiset.map_congr rfl; intro u hu
        have hl' := (Multiset.mem_filter.mp hu).2
        simpa [Function.comp, hl'] using (dir2_recon u).symm
      rw [h1, hrep]; simp [u0]
    have hM_sub : Multiset.replicate 4 v ≤ M := by
      have hsub1 : (M.filter fun x => (projXY x = 0 ∨ dir2Idx (projXY x) = k) ∧ dir2Idx (unliftPlane x) = l) =
          Multiset.replicate 4 v := by
        have h2 : ((M.filter fun x => (projXY x = 0 ∨ dir2Idx (projXY x) = k) ∧ dir2Idx (unliftPlane x) = l).map
            (unliftPlane)).map (liftPlane k) = Multiset.replicate 4 v := by
          have h3 : (M.filter fun x => (projXY x = 0 ∨ dir2Idx (projXY x) = k) ∧ dir2Idx (unliftPlane x) = l).map
              (unliftPlane) = (Pk k).filter (fun u => dir2Idx u = l) := by
            simp only [Pk, Multiset.filter_map, Multiset.filter_filter]
            congr 1; apply Multiset.filter_congr; intro x _; simp [Function.comp, and_comm]
          rw [h3, hrec_l]; simp [v]
        rw [← h2, Multiset.map_map]
        conv_lhs => rw [← Multiset.map_id' (M.filter _)]
        apply Multiset.map_congr rfl; intro x hx
        exact (liftPlane_unliftPlane (Multiset.mem_filter.mp hx).2.1).symm
      rw [← hsub1]; exact Multiset.filter_le _ M
    have hu0_0 : u0 0 ≠ 0 := by
      simp only [u0, Pi.smul_apply, smul_eq_mul]
      have hs0 : stdDir2 l 0 ≠ 0 := by fin_cases l <;> first | exact absurd rfl hl0 | decide
      exact mul_ne_zero hg hs0
    have hv_proj : projXY v = u0 0 • stdDir2 k := by
      funext i; fin_cases i <;> rfl
    have hv_proj_ne0 : projXY v ≠ 0 := by
      rw [hv_proj]
      intro h0
      have hsk : stdDir2 k = 0 := (smul_eq_zero.mp h0).resolve_left hu0_0
      fin_cases k <;> exact absurd hsk (by decide)
    have hv_dirk : dir2Idx (projXY v) = k := by rw [hv_proj]; exact dir2Idx_smul k hu0_0
    have hv_unlift : unliftPlane v = u0 := by
      apply liftPlane_inj k
      rw [liftPlane_unliftPlane (Or.inr hv_dirk)]
    exact ⟨v, hv_proj_ne0, hv_dirk, by rw [hv_unlift]; exact dir2Idx_smul l hg, hM_sub⟩
  -- Define the Finset of all mult-4 vectors in M
  let AllM4 : Finset (Fin 3 → ZMod 5) := Finset.univ.filter fun v => Multiset.replicate 4 v ≤ M
  have hv0_in : v0 ∈ AllM4 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv0_rep⟩
  let Lk (k : Fin 6) : Finset (Fin 6) :=
    Finset.univ.filter fun l => l ≠ 0 ∧ ((Pk k).filter fun u => dir2Idx u = l).card = 4
  -- Count AllM4 ≥ 1 + ∑ k, (Lk k).card ≥ 1 + 2a + b ≥ 8
  have hAllM4_ge8 : 8 ≤ AllM4.card := by
    let pairs : Finset (Fin 6 × Fin 6) := Finset.univ.sigma Lk |>.map
      ⟨fun p => (p.1, p.2), fun a b h => Sigma.ext (congrArg Prod.fst h) (heq_of_eq (congrArg Prod.snd h))⟩
    have hpairs_card : pairs.card = ∑ k : Fin 6, (Lk k).card := by
      simp [pairs, Finset.card_sigma]
    have hsum_lk : 2 * Aset.card + Bset.card ≤ ∑ k : Fin 6, (Lk k).card := by
      have h1 : ∑ k : Fin 6, (if (Mk k).card = 8 then 2 else if (Mk k).card = 7 then 1 else 0) ≤
          ∑ k : Fin 6, (Lk k).card := by
        apply Finset.sum_le_sum; intro k _
        split_ifs with h8 h7
        · rw [(hstruct k).2.1 h8]
        · exact (hstruct k).2.2 h7
        · exact Nat.zero_le _
      have h2 : ∑ k : Fin 6, (if (Mk k).card = 8 then 2 else if (Mk k).card = 7 then 1 else 0) =
          2 * Aset.card + Bset.card := by
        have hrw : ∀ k : Fin 6,
            (if (Mk k).card = 8 then 2 else if (Mk k).card = 7 then 1 else 0) =
            (if (Mk k).card = 8 then 2 else 0) + (if (Mk k).card = 7 then 1 else 0) := by
          intro k; split_ifs <;> omega
        simp_rw [hrw, Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
        change Aset.card * 2 + Bset.card * 1 = _; omega
      omega
    -- Construct injective map Option pairs → AllM4
    have hex : ∀ p ∈ pairs, ∃ v ∈ AllM4, projXY v ≠ 0 ∧ dir2Idx (projXY v) = p.1 ∧
        dir2Idx (unliftPlane v) = p.2 := by
      intro p hp
      simp only [pairs, Finset.mem_map, Finset.mem_sigma, Finset.mem_univ, true_and] at hp
      rcases hp with ⟨⟨k, l⟩, hkl, rfl⟩
      rcases Finset.mem_filter.mp hkl with ⟨_, hl0, hcard4⟩
      obtain ⟨v, h1, h2, h3, h4⟩ := hkl_vec k l hl0 hcard4
      exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h4⟩, h1, h2, h3⟩
    let f : Option (Fin 6 × Fin 6) → (Fin 3 → ZMod 5) := fun o =>
      match o with
      | none => v0
      | some p => if hp : p ∈ pairs then (hex p hp).choose else 0
    have hf_maps : Set.MapsTo f (insert none (pairs.image some) : Finset _) (AllM4 : Set _) := by
      intro o ho
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_image] at ho
      rcases ho with rfl | ⟨p, hp, rfl⟩
      · exact hv0_in
      · simp only [f, hp, ↓reduceDIte]
        exact (hex p hp).choose_spec.1
    have hf_inj : Set.InjOn f (insert none (pairs.image some) : Finset _) := by
      intro o1 ho1 o2 ho2 heq
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_image] at ho1 ho2
      rcases ho1 with rfl | ⟨p1, hp1, rfl⟩ <;> rcases ho2 with rfl | ⟨p2, hp2, rfl⟩
      · rfl
      · exfalso
        simp only [f, hp2, ↓reduceDIte] at heq
        have hne := (hex p2 hp2).choose_spec.2.1
        rw [← heq] at hne
        exact hne (by funext i; fin_cases i <;> rfl)
      · exfalso
        simp only [f, hp1, ↓reduceDIte] at heq
        have hne := (hex p1 hp1).choose_spec.2.1
        rw [heq] at hne
        exact hne (by funext i; fin_cases i <;> rfl)
      · simp only [f, hp1, hp2, ↓reduceDIte] at heq
        have h1 := (hex p1 hp1).choose_spec.2
        have h2 := (hex p2 hp2).choose_spec.2
        have hk : p1.1 = p2.1 := by rw [← h1.2.1, heq, h2.2.1]
        have hl : p1.2 = p2.2 := by rw [← h1.2.2, heq, h2.2.2]
        exact congrArg some (Prod.ext hk hl)
    have hcard_dom : (insert none (pairs.image some) : Finset (Option (Fin 6 × Fin 6))).card =
        1 + pairs.card := by
      rw [Finset.card_insert_of_notMem (by simp),
        Finset.card_image_of_injective _ (Option.some_injective _)]
      omega
    have hle := Finset.card_le_card_of_injOn f hf_maps hf_inj
    rw [hcard_dom, hpairs_card] at hle
    omega
  -- Pick k1 ∈ Aset (giving two distinct mult-4 vectors v1, v2 in H_{k1} \ line)
  -- and k2 ≠ k1 in Aset ∪ Bset (giving a mult-4 vector v3 in H_{k2} \ line)
  obtain ⟨k1, hk1A⟩ := Finset.card_pos.mp (by omega : 0 < Aset.card)
  have hLk1_card : (Lk k1).card = 2 := (hstruct k1).2.1 (Finset.mem_filter.mp hk1A).2
  obtain ⟨l1, l2, hl12, hLk1_eq⟩ := Finset.card_eq_two.mp hLk1_card
  have hl1 : l1 ∈ Lk k1 := by rw [hLk1_eq]; simp
  have hl2 : l2 ∈ Lk k1 := by rw [hLk1_eq]; simp
  obtain ⟨v1, hv1_p, hv1_k, hv1_l, hv1_rep⟩ := hkl_vec k1 l1 (Finset.mem_filter.mp hl1).2.1 (Finset.mem_filter.mp hl1).2.2
  obtain ⟨v2, hv2_p, hv2_k, hv2_l, hv2_rep⟩ := hkl_vec k1 l2 (Finset.mem_filter.mp hl2).2.1 (Finset.mem_filter.mp hl2).2.2
  have hAB_card : (Aset ∪ Bset).card ≥ 4 := by
    have hdisj : Disjoint Aset Bset := Finset.disjoint_filter.mpr (fun _ _ h1 h2 => by omega)
    rw [Finset.card_union_of_disjoint hdisj]; exact hab_ge4
  have hAB_erase : ((Aset ∪ Bset).erase k1).Nonempty :=
    Finset.card_pos.mp (by
      have := Finset.card_erase_of_mem (Finset.mem_union_left Bset hk1A)
      omega)
  obtain ⟨k2, hk2_mem⟩ := hAB_erase
  have hk2_ne : k2 ≠ k1 := (Finset.mem_erase.mp hk2_mem).1
  have hLk2_pos : 1 ≤ (Lk k2).card := by
    rcases Finset.mem_union.mp (Finset.mem_erase.mp hk2_mem).2 with hA | hB
    · rw [(hstruct k2).2.1 (Finset.mem_filter.mp hA).2]; omega
    · exact (hstruct k2).2.2 (Finset.mem_filter.mp hB).2
  obtain ⟨l3, hl3⟩ := Finset.card_pos.mp hLk2_pos
  obtain ⟨v3, hv3_p, hv3_k, hv3_l, hv3_rep⟩ := hkl_vec k2 l3 (Finset.mem_filter.mp hl3).2.1 (Finset.mem_filter.mp hl3).2.2
  -- Show {v1, v3, v0} is linearly independent!
  have hli_130 : LinearIndependent (ZMod 5) ![v1, v3, v0] := by
    rw [Fintype.linearIndependent_iff]; intro g hg i
    have hproj0 : g 0 • projXY v1 + g 1 • projXY v3 = 0 := by
      have h0 := congrFun hg 0; have h1 := congrFun hg 1
      simp only [Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons, v0, mul_zero, add_zero, Pi.zero_apply] at h0 h1
      funext j; fin_cases j <;> simp [projXY, h0, h1]
    have hrec1 : projXY v1 = dir2Coord (projXY v1) • stdDir2 k1 := by
      rw [← hv1_k, dir2_recon]
    have hrec3 : projXY v3 = dir2Coord (projXY v3) • stdDir2 k2 := by
      rw [← hv3_k, dir2_recon]
    have hc1 : dir2Coord (projXY v1) ≠ 0 := fun h0 => hv1_p (by rw [hrec1, h0, zero_smul])
    have hc3 : dir2Coord (projXY v3) ≠ 0 := fun h0 => hv3_p (by rw [hrec3, h0, zero_smul])
    have hstd_li : ∀ a b : ZMod 5, a • stdDir2 k1 + b • stdDir2 k2 = 0 → a = 0 ∧ b = 0 := by
      intro a b hab
      have hdet : stdDir2 k1 0 * stdDir2 k2 1 - stdDir2 k1 1 * stdDir2 k2 0 ≠ 0 := by
        fin_cases k1 <;> fin_cases k2 <;> first | exact absurd rfl hk2_ne | decide
      have e0 := congrFun hab 0; have e1 := congrFun hab 1
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at e0 e1
      have ha : a * (stdDir2 k1 0 * stdDir2 k2 1 - stdDir2 k1 1 * stdDir2 k2 0) = 0 := by
        linear_combination stdDir2 k2 1 * e0 - stdDir2 k2 0 * e1
      have hb : b * (stdDir2 k1 0 * stdDir2 k2 1 - stdDir2 k1 1 * stdDir2 k2 0) = 0 := by
        linear_combination -(stdDir2 k1 1) * e0 + stdDir2 k1 0 * e1
      exact ⟨(mul_eq_zero.mp ha).resolve_right hdet, (mul_eq_zero.mp hb).resolve_right hdet⟩
    rw [hrec1, hrec3, smul_smul, smul_smul] at hproj0
    obtain ⟨h00, h11⟩ := hstd_li _ _ hproj0
    have hg0' : g 0 = 0 := (mul_eq_zero.mp h00).resolve_right hc1
    have hg1' : g 1 = 0 := (mul_eq_zero.mp h11).resolve_right hc3
    have h2 := congrFun hg 2
    simp only [Fin.sum_univ_three, hg0', hg1', zero_smul, zero_add, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, v0, Pi.zero_apply] at h2
    have hg2' : g 2 = 0 := (mul_eq_zero.mp h2).resolve_right hg0
    fin_cases i <;> assumption
  -- Pick an 8-element subset S8 ⊆ AllM4 containing {v1, v3, v0, v2}
  let fourSet : Finset (Fin 3 → ZMod 5) := {v1, v3, v0, v2}
  have hfour_sub : fourSet ⊆ AllM4 := by
    intro v hv
    simp only [fourSet, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl <;>
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by assumption⟩
  have hfour_card : fourSet.card = 4 := by
    have h13 : v1 ≠ v3 := fun h => hk2_ne (by rw [← hv3_k, ← h, hv1_k])
    have h10 : v1 ≠ v0 := fun h => hv1_p (by rw [h]; funext i; fin_cases i <;> rfl)
    have h12 : v1 ≠ v2 := fun h => hl12 (by rw [← hv1_l, h, hv2_l])
    have h30 : v3 ≠ v0 := fun h => hv3_p (by rw [h]; funext i; fin_cases i <;> rfl)
    have h32 : v3 ≠ v2 := fun h => hk2_ne (by rw [← hv3_k, h, hv2_k])
    have h02 : v0 ≠ v2 := fun h => hv2_p (by rw [← h]; funext i; fin_cases i <;> rfl)
    simp [fourSet, h13, h10, h12, h30, h32, h02]
  have hrem_ge4 : 4 ≤ (AllM4 \ fourSet).card := by
    have h := Finset.card_sdiff_add_card_eq_card hfour_sub; omega
  obtain ⟨extra4, hextra4_sub, hextra4_card⟩ := Finset.exists_subset_card_eq hrem_ge4
  let S8 : Finset (Fin 3 → ZMod 5) := fourSet ∪ extra4
  have hS8_card : S8.card = 8 := by
    rw [Finset.card_union_of_disjoint (Finset.disjoint_sdiff.mono_right hextra4_sub),
      hfour_card, hextra4_card]
  have hS8_sub : S8 ⊆ AllM4 := Finset.union_subset hfour_sub (hextra4_sub.trans Finset.sdiff_subset)
  -- Apply T1 ∈ GL_3(F_5) sending (v1, v3, v0) ↦ (e0, e1, e2)
  obtain ⟨T1, hT1_1, hT1_3, hT1_0⟩ := exists_linearEquiv_basis3 hli_130
  let M1 := M.map T1
  have hM1_szf : IsSZF M1 := isSZF_map_addEquiv T1.toAddEquiv hM_szf
  -- Show T1 v2 has y-coordinate 0, and x ≠ 0, z ≠ 0
  have hT1_2_y : (T1 v2) 1 = 0 := by
    -- v2 ∈ span {v1, v0} because projXY v2 and projXY v1 both have dir2Idx = k1
    have hrec1 : projXY v1 = dir2Coord (projXY v1) • stdDir2 k1 := by rw [← hv1_k, dir2_recon]
    have hrec2 : projXY v2 = dir2Coord (projXY v2) • stdDir2 k1 := by rw [← hv2_k, dir2_recon]
    have hc1 : dir2Coord (projXY v1) ≠ 0 := fun h0 => hv1_p (by rw [hrec1, h0, zero_smul])
    let α : ZMod 5 := dir2Coord (projXY v2) * (dir2Coord (projXY v1))⁻¹
    let β : ZMod 5 := (v2 2 - α * v1 2) * g0⁻¹
    have hv2_lin : v2 = α • v1 + β • v0 := by
      funext j; fin_cases j
      · change v2 0 = α * v1 0 + β * 0
        have h01 : v1 0 = dir2Coord (projXY v1) * stdDir2 k1 0 := congrFun hrec1 0
        have h02 : v2 0 = dir2Coord (projXY v2) * stdDir2 k1 0 := congrFun hrec2 0
        rw [h01, h02]; simp only [α]; field_simp [hc1]; ring
      · change v2 1 = α * v1 1 + β * 0
        have h11 : v1 1 = dir2Coord (projXY v1) * stdDir2 k1 1 := congrFun hrec1 1
        have h12 : v2 1 = dir2Coord (projXY v2) * stdDir2 k1 1 := congrFun hrec2 1
        rw [h11, h12]; simp only [α]; field_simp [hc1]; ring
      · change v2 2 = α * v1 2 + β * g0
        simp only [β]; field_simp [hg0]; ring
    rw [hv2_lin, map_add, map_smul, map_smul, hT1_1, hT1_0]
    simp
  set x2 : ZMod 5 := (T1 v2) 0
  set z2 : ZMod 5 := (T1 v2) 2
  have hT1_2_eq : T1 v2 = ![x2, 0, z2] := by
    funext j; fin_cases j <;> simp [x2, z2, hT1_2_y]
  have hx2_ne0 : x2 ≠ 0 := by
    intro hx0
    -- Then T1 v2 = z2 • e2, so v2 = z2 • v0, contradicting hv2_p
    have hv2_0 : v2 = z2 • v0 := T1.injective (by
      rw [hT1_2_eq, hx0, map_smul, hT1_0]; funext j; fin_cases j <;> simp)
    exact hv2_p (by rw [hv2_0]; funext j; fin_cases j <;> simp [projXY, v0])
  have hz2_ne0 : z2 ≠ 0 := by
    intro hz0
    -- Then T1 v2 = x2 • e0, so v2 = x2 • v1, contradicting hl12 (different lines in H_{k1})
    have hv2_1 : v2 = x2 • v1 := T1.injective (by
      rw [hT1_2_eq, hz0, map_smul, hT1_1]; funext j; fin_cases j <;> simp)
    have hrec_eq : unliftPlane v2 = x2 • unliftPlane v1 := by
      apply liftPlane_inj k1
      rw [map_smul, liftPlane_unliftPlane (Or.inr hv2_k), liftPlane_unliftPlane (Or.inr hv1_k), hv2_1]
    have h1 : dir2Idx (unliftPlane v2) = dir2Idx (unliftPlane v1) := by
      rw [hrec_eq, ← dir2_recon (unliftPlane v1), smul_smul]
      have hcu : dir2Coord (unliftPlane v1) ≠ 0 := by
        intro h0
        have := dir2_recon (unliftPlane v1); rw [h0, zero_smul] at this
        exact hv1_p (by
          have h1' := liftPlane_unliftPlane (Or.inr hv1_k)
          rw [← this, map_zero] at h1'
          rw [← h1']; funext j; fin_cases j <;> rfl)
      rw [dir2Idx_smul _ (mul_ne_zero hx2_ne0 hcu), dir2Idx_smul _ hcu]
    exact hl12 (by rw [← hv1_l, ← hv2_l, h1])
  -- Check (x2, z2) is one of the 9 orbit candidates
  have hxz_mem : (x2, z2) ∈ ([(1, 1), (1, 4), (4, 1), (1, 2), (1, 3), (2, 1), (3, 1), (2, 3), (3, 2)] :
      List (ZMod 5 × ZMod 5)) := by
    rcases nine_v2_candidates x2 z2 hx2_ne0 hz2_ne0 with ⟨a, b, c, h1, h5, ha, hb⟩ | hmem
    · exfalso
      have h3_le : Multiset.replicate 4 ![1, 0, 0] + Multiset.replicate 4 ![0, 0, 1] +
          Multiset.replicate 4 ![x2, 0, z2] ≤ M1 := by
        have hdisj3 : ({v1, v0, v2} : Finset (Fin 3 → ZMod 5)).card = 3 := by
          have h10 : v1 ≠ v0 := fun h => hv1_p (by rw [h]; funext i; fin_cases i <;> rfl)
          have h12 : v1 ≠ v2 := fun h => hl12 (by rw [← hv1_l, h, hv2_l])
          have h02 : v0 ≠ v2 := fun h => hv2_p (by rw [← h]; funext i; fin_cases i <;> rfl)
          simp [h10, h12, h02]
        have hle_M : Multiset.replicate 4 v1 + Multiset.replicate 4 v0 + Multiset.replicate 4 v2 ≤ M := by
          rw [Multiset.le_iff_count]; intro u
          have h10 : v1 ≠ v0 := fun h => hv1_p (by rw [h]; funext i; fin_cases i <;> rfl)
          have h12 : v1 ≠ v2 := fun h => hl12 (by rw [← hv1_l, h, hv2_l])
          have h02 : v0 ≠ v2 := fun h => hv2_p (by rw [← h]; funext i; fin_cases i <;> rfl)
          simp only [Multiset.count_add, Multiset.count_replicate]
          by_cases hu1 : v1 = u
          · subst hu1; simp [h10.symm, h12.symm]; exact by simpa using Multiset.le_iff_count.mp hv1_rep v1
          · by_cases hu0 : v0 = u
            · subst hu0; simp [hu1, h02.symm]; exact by simpa using Multiset.le_iff_count.mp hv0_rep v0
            · by_cases hu2 : v2 = u
              · subst hu2; simp [hu1, hu0]; exact by simpa using Multiset.le_iff_count.mp hv2_rep v2
              · simp [hu1, hu0, hu2]
        have hmap := Multiset.map_le_map (f := T1) hle_M
        simpa [M1, hT1_1, hT1_0, hT1_2_eq] using hmap
      let s : Multiset (Fin 3 → ZMod 5) :=
        Multiset.replicate a.val ![1, 0, 0] + Multiset.replicate b.val ![0, 0, 1] +
          Multiset.replicate c.val ![x2, 0, z2]
      have hs_le : s ≤ M1 := by
        refine (add_le_add (add_le_add ?_ ?_) ?_).trans h3_le
        · exact (Multiset.replicate_le_replicate _).mpr (by omega)
        · exact (Multiset.replicate_le_replicate _).mpr (by omega)
        · exact (Multiset.replicate_le_replicate _).mpr (by omega)
      have hs_sum : s.sum = 0 := by
        simp only [s, Multiset.sum_add, Multiset.sum_replicate]
        funext j; fin_cases j
        · simpa [nsmul_eq_mul] using ha
        · simp
        · simpa [nsmul_eq_mul] using hb
      exact hM1_szf s hs_le (by simp [s]; omega) (by simp [s]; omega) hs_sum
    · exact hmem
  -- Apply orbitEquiv x2 z2 to land in Orbit 1 or Orbit 2!
  obtain ⟨v1c, hv1c, hfour_img⟩ := orbitEquiv_maps_four x2 z2 hxz_mem
  let T := T1.trans (orbitEquiv x2 z2)
  let M2 := M.map T
  have hM2_szf : IsSZF M2 := isSZF_map_addEquiv T.toAddEquiv hM_szf
  let S8' : Finset (Fin 3 → ZMod 5) := S8.image T
  have hS8'_card : S8'.card = 8 := by
    rw [Finset.card_image_of_injective S8 T.injective, hS8_card]
  have hS8'_sub : ∀ v ∈ S8', Multiset.replicate 4 v ≤ M2 := by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨u, hu, rfl⟩
    have hle := (Finset.mem_filter.mp (hS8_sub hu)).2
    simpa [M2] using Multiset.map_le_map (f := T) hle
  have hfour_in_S8' : ({![1, 0, 0], ![0, 1, 0], ![0, 0, 1], v1c} : Finset (Fin 3 → ZMod 5)) ⊆ S8' := by
    rw [← hfour_img]
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact Finset.mem_image.mpr ⟨v1, Finset.mem_union_left _ (by simp [fourSet]), by simp [T, hT1_1]⟩
    · exact Finset.mem_image.mpr ⟨v3, Finset.mem_union_left _ (by simp [fourSet]), by simp [T, hT1_3]⟩
    · exact Finset.mem_image.mpr ⟨v0, Finset.mem_union_left _ (by simp [fourSet]), by simp [T, hT1_0]⟩
    · exact Finset.mem_image.mpr ⟨v2, Finset.mem_union_left _ (by simp [fourSet]), by simp [T, hT1_2_eq]⟩
  -- Since M2.card = 47 > 32 = 8 * 4, and every v ∈ S8' has count ≤ 4 in M2, ∃ x ∈ M2 with x ∉ S8'!
  have hex_x : ∃ x ∈ M2, x ∉ S8' := by
    by_contra hno_x
    push Not at hno_x
    have hle32 : M2.card ≤ ∑ v ∈ S8', 4 := by
      have hpart : M2.card = ∑ v ∈ S8', M2.count v := by
        have hsub_supp : M2.toFinset ⊆ S8' := fun v hv => hno_x v (Multiset.mem_toFinset.mp hv)
        rw [← Finset.sum_subset hsub_supp (fun v _ hv => Multiset.count_eq_zero.mpr (by simpa using hv))]
        exact Multiset.toFinset_sum_count_eq M2 |>.symm
      rw [hpart]
      apply Finset.sum_le_sum
      intro v _
      by_contra h5
      push Not at h5
      have hrep5 : Multiset.replicate 5 v ≤ M2 := by
        rw [Multiset.le_iff_count]; intro u
        by_cases huv : u = v
        · subst huv; simp only [Multiset.count_replicate_self]; omega
        · simp only [Multiset.count_replicate, Ne.symm huv, ↓reduceIte]; exact Nat.zero_le _
      have h5sum : (Multiset.replicate 5 v).sum = 0 := by
        rw [Multiset.sum_replicate]
        funext j; simp only [Pi.smul_apply, nsmul_eq_mul, Pi.zero_apply]
        have h5z : ((5 : ℕ) : ZMod 5) = 0 := by decide
        rw [h5z, zero_mul]
      exact hM2_szf (Multiset.replicate 5 v) hrep5 (by simp) (by simp) h5sum
    have hM2_card : M2.card = 47 := by simp [M2, hM_card]
    simp [hS8'_card, hM2_card] at hle32
  obtain ⟨x, hx_mem, hx_not⟩ := hex_x
  exact sat8_canon_contradiction v1c hv1c hM2_szf hS8'_card hS8'_sub
    (hfour_in_S8' (by simp)) (hfour_in_S8' (by simp))
    (hfour_in_S8' (by simp)) (hfour_in_S8' (by simp))
    hx_mem hx_not

/-- Unconditional bound `η(C_5^3) ≤ 47`. -/
theorem etaConstant_five_cube_le_47 :
    etaConstant 5 (Fin 3 → ZMod 5) ≤ 47 := by
  exact sLeConstant_le_of_forall hasBoundedZeroSum_five_cube_47

/-! ### Part 5: Exact Linear `k`-Davenport Bound `D_k(C_5^3) ≤ 5k + 16` (`A(5) = 16`, `c(5) = 8`) -/

/-- Unconditional `p = 5` multi-zero-sum bound: `D_k(C_5^3) ≤ 5 * k + 16` for all `k ≥ 1`
(`A(5) = 16`, `c(5) = 8`). -/
theorem kDavenport_five_linear_16 :
    ∀ k : ℕ, 1 ≤ k → kDavenport k (Fin 3 → ZMod 5) ≤ 5 * k + 16 := by
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have hD1 : kDavenport 1 (Fin 3 → ZMod 5) ≤ 13 := by
    rw [← davenportConstant_eq_kDavenport_one, davenportConstant_prime 5]
  have hD2 : kDavenport 2 (Fin 3 → ZMod 5) ≤ 20 := by
    have h := kDavenport_two_le 5 (by omega)
    norm_num at h; exact h
  have hD3 : kDavenport 3 (Fin 3 → ZMod 5) ≤ 27 := by
    have h := kDavenport_bsp_iter 5 (by omega) 1; norm_num at h; exact h
  have hD4 : kDavenport 4 (Fin 3 → ZMod 5) ≤ 34 := by
    have h := kDavenport_bsp_iter 5 (by omega) 2; norm_num at h; exact h
  have hD5 : kDavenport 5 (Fin 3 → ZMod 5) ≤ 41 := by
    have h := kDavenport_bsp_iter 5 (by omega) 3; norm_num at h; exact h
  have hge5 : ∀ k : ℕ, 5 ≤ k → kDavenport k (Fin 3 → ZMod 5) ≤ 5 * k + 16 :=
    kDavenport_linear_of_base (G := Fin 3 → ZMod 5) (k₀ := 5) (p := 5) (A := 16) (B := 47)
      (sLeConstant_set_nonempty_zmod_cube le_rfl) hD5 etaConstant_five_cube_le_47 (by omega)
  intro k hk
  by_cases h5 : 5 ≤ k
  · exact hge5 k h5
  · interval_cases k <;> omega

end DavenportC53
