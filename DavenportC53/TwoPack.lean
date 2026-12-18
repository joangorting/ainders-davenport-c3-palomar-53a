/-
Copyright (c) 2026 Lluís Eriksson, Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.
Formalizes Lemmas 3.1–3.2 and Theorem 3.3 of Eriksson (2026); no upstream code is reused.
-/
module

public import Mathlib
public import DavenportC53.Defs
public import DavenportC53.GroupRingOlson
public import DavenportC53.HanZhang

@[expose] public section

open scoped BigOperators

/-!
# Universal `Φ₂(0)`-Support Bound (`|U| ≥ 3`) and Two-Pack Bucket Assignment

Formalizes Lemmas 3.1 and 3.2 of Eriksson (2026) needed for the unconditional
`SteinitzTwoPack` bound:
1. `phi2_zero_support_ge_three`: any nonzero-element linear combination yielding `Φ₂(0)`
   over `𝔽_p^3` (`p ≥ 3` prime) has support of size at least `3`.
2. `two_pack_buckets`: given `k` pairwise disjoint supports `U_j` (`|U_j| ≥ 3`) inside a
   short-zero-free sequence over `𝔽_p^3 \ {0}` and `m₁ ≥ 1` buckets of capacity `2`,
   we can pick `x_j ∈ U_j` and pack `q ≥ min (2 * m₁) (k - ((p - 1) / 3 - m₁))`
   distinct elements into `m₁` buckets of linearly independent vectors.
-/

namespace DavenportC53

section SupportAndTwoPack

/-- Canonical projective direction of a vector `v : Fin 3 → ZMod p`: divides `v` by its first
nonzero coordinate so two nonzero vectors are scalar multiples iff they share the same `projDir`. -/
def projDir {p : ℕ} [Fact p.Prime] (v : Fin 3 → ZMod p) : Fin 3 → ZMod p :=
  if v 0 ≠ 0 then (v 0)⁻¹ • v
  else if v 1 ≠ 0 then (v 1)⁻¹ • v
  else if v 2 ≠ 0 then (v 2)⁻¹ • v
  else 0

lemma projDir_smul_eq {p : ℕ} [Fact p.Prime] {v : Fin 3 → ZMod p} {c : ZMod p} (hc : c ≠ 0) :
    projDir (c • v) = projDir v := by
  have hmul : ∀ a : ZMod p, (c * a)⁻¹ • (c • v) = a⁻¹ • v := fun a => by
    rw [mul_inv, smul_smul]
    congr 1
    calc c⁻¹ * a⁻¹ * c = (c⁻¹ * c) * a⁻¹ := by ring
      _ = 1 * a⁻¹ := by rw [inv_mul_cancel₀ hc]
      _ = a⁻¹ := one_mul _
  have hiff : ∀ i : Fin 3, (c • v) i ≠ 0 ↔ v i ≠ 0 := fun i => by
    simp only [Pi.smul_apply, smul_eq_mul, ne_eq, mul_eq_zero, hc, false_or]
  unfold projDir
  simp only [hiff]
  split_ifs
  · exact hmul (v 0)
  · exact hmul (v 1)
  · exact hmul (v 2)
  · rfl

lemma projDir_eq_iff_collinear {p : ℕ} [Fact p.Prime] {u v : Fin 3 → ZMod p}
    (hu : u ≠ 0) (hv : v ≠ 0) :
    projDir u = projDir v ↔ ∃ c : ZMod p, c ≠ 0 ∧ v = c • u := by
  constructor
  · intro hEq
    have hex : ∀ w : Fin 3 → ZMod p, w ≠ 0 → ∃ t : ZMod p, t ≠ 0 ∧ projDir w = t • w := by
      intro w hw
      unfold projDir
      by_cases h0 : w 0 ≠ 0
      · exact ⟨(w 0)⁻¹, inv_ne_zero h0, by simp [h0]⟩
      · by_cases h1 : w 1 ≠ 0
        · exact ⟨(w 1)⁻¹, inv_ne_zero h1, by simp [h0, h1]⟩
        · have h2 : w 2 ≠ 0 := by
            intro h2'; apply hw; ext i; fin_cases i <;> tauto
          exact ⟨(w 2)⁻¹, inv_ne_zero h2, by simp [h0, h1, h2]⟩
    obtain ⟨tu, htu, hpu⟩ := hex u hu
    obtain ⟨tv, htv, hpv⟩ := hex v hv
    rw [hpu, hpv] at hEq
    refine ⟨tv⁻¹ * tu, mul_ne_zero (inv_ne_zero htv) htu, ?_⟩
    calc v = (tv⁻¹ * tv) • v := by rw [inv_mul_cancel₀ htv, one_smul]
      _ = tv⁻¹ • (tv • v) := by rw [mul_smul]
      _ = tv⁻¹ • (tu • u) := by rw [← hEq]
      _ = (tv⁻¹ * tu) • u := by rw [smul_smul]
  · rintro ⟨c, hc, rfl⟩
    exact (projDir_smul_eq hc).symm

/-- Two nonzero vectors with distinct `projDir` are linearly independent over `ZMod p`. -/
lemma linearIndependent_pair_of_projDir_ne {p : ℕ} [Fact p.Prime] {u v : Fin 3 → ZMod p}
    (hu : u ≠ 0) (hv : v ≠ 0) (hne : projDir u ≠ projDir v) :
    ∀ a b : ZMod p, a • u + b • v = 0 → a = 0 ∧ b = 0 := by
  intro a b hab
  by_cases hb : b = 0
  · subst hb
    simp only [zero_smul, add_zero] at hab
    exact ⟨(smul_eq_zero.mp hab).resolve_right hu, rfl⟩
  · exfalso
    apply hne
    rw [projDir_eq_iff_collinear hu hv]
    have ha : a ≠ 0 := by
      intro ha0; subst ha0
      simp only [zero_smul, zero_add] at hab
      exact hb ((smul_eq_zero.mp hab).resolve_right hv)
    refine ⟨-(b⁻¹ * a), neg_ne_zero.mpr (mul_ne_zero (inv_ne_zero hb) ha), ?_⟩
    have hbv : b • v = -(a • u) := eq_neg_of_add_eq_zero_right hab
    calc v = (b⁻¹ * b) • v := by rw [inv_mul_cancel₀ hb, one_smul]
      _ = b⁻¹ • (b • v) := by rw [mul_smul]
      _ = b⁻¹ • (-(a • u)) := by rw [hbv]
      _ = (-(b⁻¹ * a)) • u := by rw [smul_neg, smul_smul, neg_smul]

/-- Basic evaluations of `coeff3` at degrees `0, 1, 2`. -/
lemma coeff3_zero_zero_zero {p : ℕ} [Fact p.Prime] (x : Fin 3 → ZMod p) :
    coeff3 p x (0, 0, 0) = 1 := by
  simp [coeff3]

lemma coeff3_unit_0 {p : ℕ} [Fact p.Prime] (x : Fin 3 → ZMod p) :
    coeff3 p x (1, 0, 0) = x 0 := by
  simp [coeff3]

lemma coeff3_unit_1 {p : ℕ} [Fact p.Prime] (x : Fin 3 → ZMod p) :
    coeff3 p x (0, 1, 0) = x 1 := by
  simp [coeff3]

lemma coeff3_unit_2 {p : ℕ} [Fact p.Prime] (x : Fin 3 → ZMod p) :
    coeff3 p x (0, 0, 1) = x 2 := by
  simp [coeff3]

lemma two_choose2_add_self (n : ℕ) : 2 * Nat.choose n 2 + n = n * n := by
  rw [Nat.choose_two_right]
  have hev : 2 ∣ n * (n - 1) := (Nat.even_mul_pred_self n).two_dvd
  rw [Nat.mul_div_cancel' hev]
  cases n with
  | zero => simp
  | succ m => simp [Nat.add_mul, Nat.mul_add]

lemma coeff3_sq_0 {p : ℕ} [Fact p.Prime] (x : Fin 3 → ZMod p) :
    coeff3 p x (1, 0, 0) + 2 * coeff3 p x (2, 0, 0) = x 0 * x 0 := by
  simp only [coeff3, Nat.choose_zero_right, Nat.choose_one_right, mul_one, ZMod.natCast_zmod_val]
  have h := congrArg (fun n : ℕ => (n : ZMod p)) (two_choose2_add_self (x 0).val)
  push_cast at h
  rw [ZMod.natCast_zmod_val] at h
  linear_combination h

lemma coeff3_sq_1 {p : ℕ} [Fact p.Prime] (x : Fin 3 → ZMod p) :
    coeff3 p x (0, 1, 0) + 2 * coeff3 p x (0, 2, 0) = x 1 * x 1 := by
  simp only [coeff3, Nat.choose_zero_right, Nat.choose_one_right, mul_one, one_mul, ZMod.natCast_zmod_val]
  have h := congrArg (fun n : ℕ => (n : ZMod p)) (two_choose2_add_self (x 1).val)
  push_cast at h
  rw [ZMod.natCast_zmod_val] at h
  linear_combination h

lemma coeff3_sq_2 {p : ℕ} [Fact p.Prime] (x : Fin 3 → ZMod p) :
    coeff3 p x (0, 0, 1) + 2 * coeff3 p x (0, 0, 2) = x 2 * x 2 := by
  simp only [coeff3, Nat.choose_zero_right, Nat.choose_one_right, mul_one, one_mul, ZMod.natCast_zmod_val]
  have h := congrArg (fun n : ℕ => (n : ZMod p)) (two_choose2_add_self (x 2).val)
  push_cast at h
  rw [ZMod.natCast_zmod_val] at h
  linear_combination h

/-- Any linear functional of `phi2 p x` respects `∑ lam x • phi2 p (S x) = phi2 p 0`. -/
lemma phi2_eval_poly {p : ℕ} [Fact p.Prime]
    {α : Type*} (B : Finset α) (lam : α → ZMod p) (S : α → Fin 3 → ZMod p)
    (hsum : ∑ x ∈ B, lam x • phi2 p (S x) = phi2 p 0)
    (w : Fin 10 → ZMod p) :
    ∑ x ∈ B, lam x * (∑ k : Fin 10, w k * phi2 p (S x) k) =
      ∑ k : Fin 10, w k * phi2 p 0 k := by
  calc ∑ x ∈ B, lam x * (∑ k : Fin 10, w k * phi2 p (S x) k)
      = ∑ x ∈ B, ∑ k : Fin 10, w k * (lam x * phi2 p (S x) k) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
    _ = ∑ k : Fin 10, w k * (∑ x ∈ B, lam x * phi2 p (S x) k) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => by rw [Finset.mul_sum]
    _ = ∑ k : Fin 10, w k * phi2 p 0 k := by
          refine Finset.sum_congr rfl fun k _ => ?_
          have hk := congrArg (fun v : Fin 10 → ZMod p => v k) hsum
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hk
          rw [hk]

/-- Evaluate an affine functional `c0 + c 0 * x 0 + c 1 * x 1 + c 2 * x 2` via `phi2`. -/
lemma eval_affine_via_phi2 {p : ℕ} [Fact p.Prime] (c0 : ZMod p) (c : Fin 3 → ZMod p) :
    ∃ w : Fin 10 → ZMod p, ∀ x : Fin 3 → ZMod p,
      ∑ k : Fin 10, w k * phi2 p x k = c0 + c 0 * x 0 + c 1 * x 1 + c 2 * x 2 := by
  refine ⟨![c0, c 0, c 1, c 2, 0, 0, 0, 0, 0, 0], fun x => ?_⟩
  simp only [Fin.sum_univ_succ, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_succ,
    Matrix.cons_val_fin_one, phi2, coeff3_zero_zero_zero, coeff3_unit_0, coeff3_unit_1,
    coeff3_unit_2, zero_mul, mul_one]
  ring

/-- Evaluate `(c * x idx - a) * (c * x idx - b)` as a linear functional of `phi2`. -/
lemma eval_quad_coord_via_phi2 {p : ℕ} [Fact p.Prime]
    (idx : Fin 3) (c a b : ZMod p) :
    ∃ w : Fin 10 → ZMod p, ∀ x : Fin 3 → ZMod p,
      ∑ k : Fin 10, w k * phi2 p x k = (c * x idx - a) * (c * x idx - b) := by
  have hphi_sq : ∀ i : Fin 3, ∃ w : Fin 10 → ZMod p, ∀ x : Fin 3 → ZMod p,
      ∑ k : Fin 10, w k * phi2 p x k = x i * x i := by
    intro i
    fin_cases i
    · refine ⟨![0, 1, 0, 0, 2, 0, 0, 0, 0, 0], fun x => ?_⟩
      simp only [Fin.sum_univ_succ, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_succ,
        Matrix.cons_val_fin_one, phi2, zero_mul, one_mul, zero_add, Finset.sum_const_zero, add_zero]
      exact coeff3_sq_0 x
    · refine ⟨![0, 0, 1, 0, 0, 2, 0, 0, 0, 0], fun x => ?_⟩
      simp only [Fin.sum_univ_succ, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_succ,
        Matrix.cons_val_fin_one, phi2, zero_mul, one_mul, zero_add, Finset.sum_const_zero, add_zero]
      exact coeff3_sq_1 x
    · refine ⟨![0, 0, 0, 1, 0, 0, 2, 0, 0, 0], fun x => ?_⟩
      simp only [Fin.sum_univ_succ, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_succ,
        Matrix.cons_val_fin_one, phi2, zero_mul, one_mul, zero_add, Finset.sum_const_zero, add_zero]
      exact coeff3_sq_2 x
  obtain ⟨wsq, hwsq⟩ := hphi_sq idx
  obtain ⟨wlin, hwlin⟩ := eval_affine_via_phi2 (a * b) (fun j => if j = idx then -(c * (a + b)) else 0)
  refine ⟨fun k => c * c * wsq k + wlin k, fun x => ?_⟩
  have h1 : ∑ k : Fin 10, (c * c * wsq k + wlin k) * phi2 p x k =
      c * c * (∑ k : Fin 10, wsq k * phi2 p x k) + ∑ k : Fin 10, wlin k * phi2 p x k := by
    simp only [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  rw [h1, hwsq x, hwlin x]
  fin_cases idx <;> simp <;> ring

/-- If `a, b : Fin 3 → ZMod p` are linearly independent (`projDir a ≠ projDir b`, `a ≠ 0`, `b ≠ 0`),
there exists `c : Fin 3 → ZMod p` with `∑ i, c i * a i = 1` and `∑ i, c i * b i = 1`. -/
lemma exists_linear_eq_one_pair {p : ℕ} [Fact p.Prime] {a b : Fin 3 → ZMod p}
    (ha : a ≠ 0) (hb : b ≠ 0) (hne : projDir a ≠ projDir b) :
    ∃ c : Fin 3 → ZMod p,
      (c 0 * a 0 + c 1 * a 1 + c 2 * a 2 = 1) ∧
      (c 0 * b 0 + c 1 * b 1 + c 2 * b 2 = 1) := by
  have hminor :
      (a 0 * b 1 - a 1 * b 0 ≠ 0) ∨
      (a 0 * b 2 - a 2 * b 0 ≠ 0) ∨
      (a 1 * b 2 - a 2 * b 1 ≠ 0) := by
    by_contra hall
    push Not at hall
    rcases hall with ⟨h01, h02, h12⟩
    have hlin := linearIndependent_pair_of_projDir_ne ha hb hne
    have hnz : ∃ k : Fin 3, a k ≠ 0 := by
      by_contra h0; push Not at h0; exact ha (funext h0)
    obtain ⟨k, hka⟩ := hnz
    have hdep : b k • a + (-a k) • b = 0 := by
      ext j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      fin_cases k <;> fin_cases j <;> dsimp
      · ring
      · linear_combination -h01
      · linear_combination -h02
      · linear_combination h01
      · ring
      · linear_combination -h12
      · linear_combination h02
      · linear_combination h12
      · ring
    have h0 := (hlin (b k) (-a k) hdep).2
    exact hka (neg_eq_zero.mp h0)
  rcases hminor with h01 | h02 | h12
  · refine ⟨fun i => if i = 0 then (b 1 - a 1) * (a 0 * b 1 - a 1 * b 0)⁻¹
      else if i = 1 then (a 0 - b 0) * (a 0 * b 1 - a 1 * b 0)⁻¹ else 0, ?_, ?_⟩
    · simp only [Fin.isValue, ↓reduceIte, zero_mul, add_zero, Fin.reduceEq]
      calc (b 1 - a 1) * (a 0 * b 1 - a 1 * b 0)⁻¹ * a 0 +
            (a 0 - b 0) * (a 0 * b 1 - a 1 * b 0)⁻¹ * a 1
          = (a 0 * b 1 - a 1 * b 0) * (a 0 * b 1 - a 1 * b 0)⁻¹ := by ring
        _ = 1 := mul_inv_cancel₀ h01
    · simp only [Fin.isValue, ↓reduceIte, zero_mul, add_zero, Fin.reduceEq]
      calc (b 1 - a 1) * (a 0 * b 1 - a 1 * b 0)⁻¹ * b 0 +
            (a 0 - b 0) * (a 0 * b 1 - a 1 * b 0)⁻¹ * b 1
          = (a 0 * b 1 - a 1 * b 0) * (a 0 * b 1 - a 1 * b 0)⁻¹ := by ring
        _ = 1 := mul_inv_cancel₀ h01
  · refine ⟨fun i => if i = 0 then (b 2 - a 2) * (a 0 * b 2 - a 2 * b 0)⁻¹
      else if i = 2 then (a 0 - b 0) * (a 0 * b 2 - a 2 * b 0)⁻¹ else 0, ?_, ?_⟩
    · simp only [Fin.isValue, ↓reduceIte, zero_mul, add_zero, Fin.reduceEq]
      calc (b 2 - a 2) * (a 0 * b 2 - a 2 * b 0)⁻¹ * a 0 +
            (a 0 - b 0) * (a 0 * b 2 - a 2 * b 0)⁻¹ * a 2
          = (a 0 * b 2 - a 2 * b 0) * (a 0 * b 2 - a 2 * b 0)⁻¹ := by ring
        _ = 1 := mul_inv_cancel₀ h02
    · simp only [Fin.isValue, ↓reduceIte, zero_mul, add_zero, Fin.reduceEq]
      calc (b 2 - a 2) * (a 0 * b 2 - a 2 * b 0)⁻¹ * b 0 +
            (a 0 - b 0) * (a 0 * b 2 - a 2 * b 0)⁻¹ * b 2
          = (a 0 * b 2 - a 2 * b 0) * (a 0 * b 2 - a 2 * b 0)⁻¹ := by ring
        _ = 1 := mul_inv_cancel₀ h02
  · refine ⟨fun i => if i = 1 then (b 2 - a 2) * (a 1 * b 2 - a 2 * b 1)⁻¹
      else if i = 2 then (a 1 - b 1) * (a 1 * b 2 - a 2 * b 1)⁻¹ else 0, ?_, ?_⟩
    · simp only [Fin.isValue, ↓reduceIte, zero_mul, zero_add, Fin.reduceEq]
      calc (b 2 - a 2) * (a 1 * b 2 - a 2 * b 1)⁻¹ * a 1 +
            (a 1 - b 1) * (a 1 * b 2 - a 2 * b 1)⁻¹ * a 2
          = (a 1 * b 2 - a 2 * b 1) * (a 1 * b 2 - a 2 * b 1)⁻¹ := by ring
        _ = 1 := mul_inv_cancel₀ h12
    · simp only [Fin.isValue, ↓reduceIte, zero_mul, zero_add, Fin.reduceEq]
      calc (b 2 - a 2) * (a 1 * b 2 - a 2 * b 1)⁻¹ * b 1 +
            (a 1 - b 1) * (a 1 * b 2 - a 2 * b 1)⁻¹ * b 2
          = (a 1 * b 2 - a 2 * b 1) * (a 1 * b 2 - a 2 * b 1)⁻¹ := by ring
        _ = 1 := mul_inv_cancel₀ h12

/-- **Universal `Φ₂(0)`-Support Lower Bound (`|U| ≥ 3`)**:
If `p ≥ 3` is prime and `∑_{x ∈ B} lam x • Φ₂(S x) = Φ₂(0)` with all `S x ≠ 0`,
then the support `U = {x ∈ B | lam x ≠ 0}` has cardinality at least `3`. -/
theorem phi2_zero_support_ge_three {α : Type*} [DecidableEq α]
    (p : ℕ) [Fact p.Prime]
    (B : Finset α) (lam : α → ZMod p) (S : α → Fin 3 → ZMod p)
    (hS0 : ∀ x ∈ B, S x ≠ 0)
    (hsum : ∑ x ∈ B, lam x • phi2 p (S x) = phi2 p 0) :
    3 ≤ (B.filter (fun x => lam x ≠ 0)).card := by
  set U := B.filter (fun x => lam x ≠ 0)
  have hsumU : ∑ x ∈ U, lam x • phi2 p (S x) = phi2 p 0 := by
    rw [← hsum]
    refine Finset.sum_subset (Finset.filter_subset _ B) fun x hxB hxU => ?_
    have h0 : lam x = 0 := by
      by_contra hne; exact hxU (Finset.mem_filter.mpr ⟨hxB, hne⟩)
    simp [h0]
  by_contra hlt
  have hle2 : U.card ≤ 2 := by omega
  interval_cases hc : U.card
  · rw [Finset.card_eq_zero.mp hc, Finset.sum_empty] at hsumU
    have h0 := congrArg (fun v : Fin 10 → ZMod p => v 0) hsumU
    simp [phi2, coeff3_zero_zero_zero] at h0
  · obtain ⟨u, hUeq⟩ := Finset.card_eq_one.mp hc
    rw [hUeq, Finset.sum_singleton] at hsumU
    have h0 := congrArg (fun v : Fin 10 → ZMod p => v 0) hsumU
    simp only [Pi.smul_apply, smul_eq_mul, phi2, Matrix.cons_val_zero, coeff3_zero_zero_zero,
      mul_one] at h0
    have hSu : S u = 0 := by
      ext i; fin_cases i
      · have h1 := congrArg (fun v : Fin 10 → ZMod p => v 1) hsumU
        simp only [Pi.smul_apply, smul_eq_mul, h0, one_mul, phi2, coeff3_unit_0] at h1; exact h1
      · have h2 := congrArg (fun v : Fin 10 → ZMod p => v 2) hsumU
        simp only [Pi.smul_apply, smul_eq_mul, h0, one_mul, phi2, coeff3_unit_1] at h2; exact h2
      · have h3 := congrArg (fun v : Fin 10 → ZMod p => v 3) hsumU
        simp only [Pi.smul_apply, smul_eq_mul, h0, one_mul, phi2, coeff3_unit_2] at h3; exact h3
    have huU : u ∈ U := hUeq ▸ Finset.mem_singleton_self u
    exact hS0 u (Finset.mem_filter.mp huU).1 hSu
  · obtain ⟨u, v, huv, hUeq⟩ := Finset.card_eq_two.mp hc
    have huU : u ∈ U := hUeq ▸ Finset.mem_insert_self u {v}
    have hvU : v ∈ U := hUeq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v)
    have hSu : S u ≠ 0 := hS0 u (Finset.mem_filter.mp huU).1
    have hSv : S v ≠ 0 := hS0 v (Finset.mem_filter.mp hvU).1
    rw [hUeq] at hsumU
    by_cases hdir : projDir (S u) = projDir (S v)
    · obtain ⟨t, ht0, hSv_eq⟩ := (projDir_eq_iff_collinear hSu hSv).mp hdir
      by_cases ht1 : t = 1
      · rw [ht1, one_smul] at hSv_eq
        rw [Finset.sum_pair huv, hSv_eq, ← add_smul] at hsumU
        have h0 := congrArg (fun x : Fin 10 → ZMod p => x 0) hsumU
        simp only [Pi.smul_apply, smul_eq_mul, phi2, Matrix.cons_val_zero, coeff3_zero_zero_zero,
          mul_one] at h0
        have hSu0 : S u = 0 := by
          ext i; fin_cases i
          · have h1 := congrArg (fun x : Fin 10 → ZMod p => x 1) hsumU
            simp only [Pi.smul_apply, smul_eq_mul, h0, one_mul, phi2, coeff3_unit_0] at h1; exact h1
          · have h2 := congrArg (fun x : Fin 10 → ZMod p => x 2) hsumU
            simp only [Pi.smul_apply, smul_eq_mul, h0, one_mul, phi2, coeff3_unit_1] at h2; exact h2
          · have h3 := congrArg (fun x : Fin 10 → ZMod p => x 3) hsumU
            simp only [Pi.smul_apply, smul_eq_mul, h0, one_mul, phi2, coeff3_unit_2] at h3; exact h3
        exact hSu hSu0
      · have hnz : ∃ k : Fin 3, S u k ≠ 0 := by
          by_contra hall; push Not at hall; exact hSu (funext hall)
        obtain ⟨k, hku⟩ := hnz
        obtain ⟨w, hw⟩ := eval_quad_coord_via_phi2 k (S u k)⁻¹ 1 t
        have hev := phi2_eval_poly {u, v} lam S hsumU w
        rw [Finset.sum_pair huv, hw (S u), hw (S v), hw 0] at hev
        have hval_u : (S u k)⁻¹ * S u k - 1 = 0 := by rw [inv_mul_cancel₀ hku, sub_self]
        have hval_v : (S u k)⁻¹ * S v k - t = 0 := by
          rw [hSv_eq, Pi.smul_apply, smul_eq_mul]
          calc (S u k)⁻¹ * (t * S u k) - t = t * ((S u k)⁻¹ * S u k) - t := by ring
            _ = t * 1 - t := by rw [inv_mul_cancel₀ hku]
            _ = 0 := by ring
        rw [hval_u, hval_v] at hev
        simp only [zero_mul, mul_zero, add_zero, Pi.zero_apply, zero_sub, neg_mul_neg, one_mul] at hev
        exact ht0 hev.symm
    · obtain ⟨c, hca, hcb⟩ := exists_linear_eq_one_pair hSu hSv hdir
      obtain ⟨w, hw⟩ := eval_affine_via_phi2 (1 : ZMod p) (fun i => -c i)
      have hev := phi2_eval_poly {u, v} lam S hsumU w
      rw [Finset.sum_pair huv, hw (S u), hw (S v), hw 0] at hev
      have h1 : (1 : ZMod p) + -c 0 * S u 0 + -c 1 * S u 1 + -c 2 * S u 2 = 0 := by
        linear_combination -hca
      have h2 : (1 : ZMod p) + -c 0 * S v 0 + -c 1 * S v 1 + -c 2 * S v 2 = 0 := by
        linear_combination -hcb
      rw [h1, h2] at hev
      simp only [mul_zero, add_zero, Pi.zero_apply] at hev
      exact one_ne_zero hev.symm

/-- On any single 1D line `L = 𝔽_p · d` in `C_p^3`, a sequence with no nonempty zero-sum of length `≤ p`
has at most `p - 1` terms. -/
lemma card_on_line_lt_prime {α : Type*} [DecidableEq α]
    (p : ℕ) [Fact p.Prime] (S : α → Fin 3 → ZMod p) (U : Finset α)
    (hno : ∀ I : Finset α, I ⊆ U → I.Nonempty → I.card ≤ p → ∑ x ∈ I, S x ≠ 0)
    (d : Fin 3 → ZMod p) (hd : d ≠ 0) :
    (U.filter (fun x => S x ≠ 0 ∧ projDir (S x) = d)).card ≤ p - 1 := by
  set W := U.filter (fun x => S x ≠ 0 ∧ projDir (S x) = d)
  by_contra hgt
  have hpW : p ≤ W.card := by omega
  obtain ⟨W₀, hW₀W, hW₀card⟩ := Finset.exists_subset_card_eq hpW
  have hnz : ∃ k : Fin 3, d k ≠ 0 := by
    by_contra hall; push Not at hall; exact hd (funext hall)
  obtain ⟨k, hkd⟩ := hnz
  let e : Fin p ≃ W₀ := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hW₀card])).symm
  let seq1 : Fin p → Fin 1 → ZMod p := fun i _ => S (e i).1 k
  have hhas : HasZeroSum seq1 := by
    by_contra hno
    have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
    have hol := olson_congruence_general p 1 p 1 p (pow_one p).symm (by omega) seq1
    have hfilt : Finset.univ.filter (fun I : Finset (Fin p) => ∑ i ∈ I, seq1 i = 0) = {∅} := by
      ext I; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hsum
        by_contra hne
        exact hno ⟨I, Finset.nonempty_iff_ne_empty.mpr hne, hsum⟩
      · rintro rfl; simp
    rw [hfilt, Finset.sum_singleton, Finset.card_empty, pow_zero] at hol
    exact one_ne_zero hol
  obtain ⟨I, hIne, hIsum⟩ := hhas
  let emb : Fin p ↪ α := ⟨fun i => (e i).1, fun i j h => e.injective (Subtype.ext h)⟩
  let I' : Finset α := I.map emb
  have hI'U : I' ⊆ U := by
    intro x hx
    rcases Finset.mem_map.mp hx with ⟨i, _, rfl⟩
    exact (Finset.mem_filter.mp (hW₀W (e i).2)).1
  have hI'card : I'.card ≤ p := by
    rw [Finset.card_map]
    exact (Finset.card_le_univ I).trans (by simp)
  have hI'sum : ∑ x ∈ I', S x = 0 := by
    rw [Finset.sum_map]
    have hcol : ∀ i : Fin p, S (e i).1 = (S (e i).1 k * (d k)⁻¹) • d := by
      intro i
      have hmem := (Finset.mem_filter.mp (hW₀W (e i).2)).2
      have hd_eq : projDir d = d := by
        rw [← hmem.2]
        have ⟨t, ht, hpt⟩ : ∃ t : ZMod p, t ≠ 0 ∧ projDir (S (e i).1) = t • S (e i).1 := by
          unfold projDir
          by_cases h0 : S (e i).1 0 ≠ 0
          · exact ⟨(S (e i).1 0)⁻¹, inv_ne_zero h0, by simp [h0]⟩
          · by_cases h1 : S (e i).1 1 ≠ 0
            · exact ⟨(S (e i).1 1)⁻¹, inv_ne_zero h1, by simp [h0, h1]⟩
            · have h2 : S (e i).1 2 ≠ 0 := by
                intro h2'; apply hmem.1; ext r; fin_cases r <;> tauto
              exact ⟨(S (e i).1 2)⁻¹, inv_ne_zero h2, by simp [h0, h1, h2]⟩
        rw [hpt, projDir_smul_eq ht, hpt]
      obtain ⟨c, _, hc⟩ := (projDir_eq_iff_collinear hd hmem.1).mp (hd_eq.trans hmem.2.symm)
      have hck : S (e i).1 k = c * d k := by
        simpa [Pi.smul_apply, smul_eq_mul] using congrArg (fun v => v k) hc
      rw [hck, hc, mul_assoc, mul_inv_cancel₀ hkd, mul_one]
    have hsumk : ∑ i ∈ I, S (e i).1 k = 0 := by
      simpa [seq1, Finset.sum_apply] using congrArg (fun v : Fin 1 → ZMod p => v 0) hIsum
    calc ∑ i ∈ I, S (emb i)
        = ∑ i ∈ I, (S (e i).1 k * (d k)⁻¹) • d := Finset.sum_congr rfl fun i _ => hcol i
      _ = (∑ i ∈ I, S (e i).1 k * (d k)⁻¹) • d := Finset.sum_smul.symm
      _ = ((∑ i ∈ I, S (e i).1 k) * (d k)⁻¹) • d := by rw [Finset.sum_mul]
      _ = 0 := by rw [hsumk, zero_mul, zero_smul]
  exact hno I' hI'U hIne.map hI'card hI'sum

/-- Step 1 of Two-Pack: pack a set `F` of forced indices (each assigned a direction `fdir j`
occurring at most `Lmax` times) into `m₁ ≥ 1` buckets of capacity `2` with distinct directions. -/
lemma two_pack_forced {β γ : Type*} [DecidableEq β] [DecidableEq γ]
    (m₁ Lmax : ℕ) (hm₁ : 1 ≤ m₁) (F : Finset β) (fdir : β → γ)
    (hmult_le : ∀ d : γ, (F.filter (fun j => fdir j = d)).card ≤ Lmax) :
    ∃ (PF : Fin m₁ → Finset β),
      (∀ t, PF t ⊆ F) ∧
      Pairwise (fun t₁ t₂ => Disjoint (PF t₁) (PF t₂)) ∧
      (∀ t, (PF t).card ≤ 2) ∧
      (∀ t, ∀ i ∈ PF t, ∀ j ∈ PF t, i ≠ j → fdir i ≠ fdir j) ∧
      min (2 * m₁) (F.card - (Lmax - m₁)) ≤ ∑ t : Fin m₁, (PF t).card := by
  classical
  let dirs : Finset (γ) := F.image fdir
  by_cases htwo : ∃ d₁ ∈ dirs, ∃ d₂ ∈ dirs, d₁ ≠ d₂ ∧
      m₁ ≤ (F.filter (fun j => fdir j = d₁)).card ∧
      m₁ ≤ (F.filter (fun j => fdir j = d₂)).card
  · rcases htwo with ⟨d₁, _, d₂, _, hd12, hc1, hc2⟩
    obtain ⟨A₁, hA₁sub, hA₁card⟩ := Finset.exists_subset_card_eq hc1
    obtain ⟨A₂, hA₂sub, hA₂card⟩ := Finset.exists_subset_card_eq hc2
    let e₁ : Fin m₁ ≃ A₁ := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hA₁card])).symm
    let e₂ : Fin m₁ ≃ A₂ := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hA₂card])).symm
    have hdisj12 : ∀ t₁ t₂ : Fin m₁, (e₁ t₁).1 ≠ (e₂ t₂).1 := by
      intro t₁ t₂ hEq
      have h1 := (Finset.mem_filter.mp (hA₁sub (e₁ t₁).2)).2
      have h2 := (Finset.mem_filter.mp (hA₂sub (e₂ t₂).2)).2
      rw [hEq] at h1; exact hd12 (h1.symm.trans h2)
    refine ⟨fun t => {(e₁ t).1, (e₂ t).1}, ?_, ?_, ?_, ?_, ?_⟩
    · intro t j hj
      rcases Finset.mem_insert.mp hj with rfl | hj2
      · exact (Finset.mem_filter.mp (hA₁sub (e₁ t).2)).1
      · rw [Finset.mem_singleton.mp hj2]
        exact (Finset.mem_filter.mp (hA₂sub (e₂ t).2)).1
    · intro t₁ t₂ hne
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      rcases Finset.mem_insert.mp hj1 with rfl | hj1'
      · rcases Finset.mem_insert.mp hj2 with hEq | hj2'
        · exact hne (e₁.injective (Subtype.ext hEq))
        · exact hdisj12 t₁ t₂ (Finset.mem_singleton.mp hj2')
      · rw [Finset.mem_singleton.mp hj1'] at hj2
        rcases Finset.mem_insert.mp hj2 with hEq | hj2'
        · exact hdisj12 t₂ t₁ hEq.symm
        · exact hne (e₂.injective (Subtype.ext (Finset.mem_singleton.mp hj2')))
    · intro t; exact (Finset.card_insert_le _ _).trans (by simp)
    · intro t i hi j hj hij
      rcases Finset.mem_insert.mp hi with rfl | hi' <;>
      rcases Finset.mem_insert.mp hj with rfl | hj'
      · exact absurd rfl hij
      · rw [Finset.mem_singleton.mp hj']
        rw [(Finset.mem_filter.mp (hA₁sub (e₁ t).2)).2, (Finset.mem_filter.mp (hA₂sub (e₂ t).2)).2]
        exact hd12
      · rw [Finset.mem_singleton.mp hi']
        rw [(Finset.mem_filter.mp (hA₁sub (e₁ t).2)).2, (Finset.mem_filter.mp (hA₂sub (e₂ t).2)).2]
        exact hd12.symm
      · rw [Finset.mem_singleton.mp hi', Finset.mem_singleton.mp hj'] at hij
        exact absurd rfl hij
    · have hsum : ∑ t : Fin m₁, ({(e₁ t).1, (e₂ t).1} : Finset (β)).card = 2 * m₁ := by
        have hpair : ∀ t : Fin m₁, ({(e₁ t).1, (e₂ t).1} : Finset (β)).card = 2 :=
          fun t => Finset.card_pair (hdisj12 t t)
        rw [Finset.sum_congr rfl fun t _ => hpair t, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, smul_eq_mul, mul_comm]
      rw [hsum]; exact min_le_left _ _
  · push Not at htwo
    let capGroup (d : γ) : Finset (β) :=
      let G := F.filter (fun j => fdir j = d)
      if h : m₁ ≤ G.card then (Finset.exists_subset_card_eq h).choose else G
    have hcap_sub : ∀ d, capGroup d ⊆ F.filter (fun j => fdir j = d) := by
      intro d; dsimp only [capGroup]; split_ifs with h
      · exact (Finset.exists_subset_card_eq h).choose_spec.1
      · exact Finset.Subset.rfl
    have hcap_le : ∀ d, (capGroup d).card ≤ m₁ := by
      intro d; dsimp only [capGroup]; split_ifs with h
      · exact le_of_eq (Finset.exists_subset_card_eq h).choose_spec.2
      · omega
    have hcap_card : ∀ d, (capGroup d).card = min m₁ (F.filter (fun j => fdir j = d)).card := by
      intro d; dsimp only [capGroup]; split_ifs with h
      · rw [(Finset.exists_subset_card_eq h).choose_spec.2, Nat.min_eq_left h]
      · rw [Nat.min_eq_right (by omega)]
    let F' : Finset (β) := dirs.biUnion capGroup
    have hF'_card_ge : F.card - (Lmax - m₁) ≤ F'.card := by
      have hdisj_g : Set.PairwiseDisjoint (dirs : Set (γ)) capGroup := by
        intro d₁ _ d₂ _ hd12
        rw [Function.onFun, Finset.disjoint_left]
        intro j hj1 hj2
        exact hd12 ((Finset.mem_filter.mp (hcap_sub d₁ hj1)).2.symm.trans
          (Finset.mem_filter.mp (hcap_sub d₂ hj2)).2)
      have hF_part : F.card = ∑ d ∈ dirs, (F.filter (fun j => fdir j = d)).card := by
        rw [← Finset.card_biUnion]
        · congr 1; ext j; simp [dirs, Finset.mem_biUnion, Finset.mem_image]; tauto
        · intro d₁ _ d₂ _ hd12
          rw [Function.onFun, Finset.disjoint_left]
          intro j hj1 hj2
          exact hd12 ((Finset.mem_filter.mp hj1).2.symm.trans (Finset.mem_filter.mp hj2).2)
      have hF'_sum : F'.card = ∑ d ∈ dirs, (capGroup d).card := Finset.card_biUnion hdisj_g
      by_cases hbig : ∃ d₀ ∈ dirs, m₁ < (F.filter (fun j => fdir j = d₀)).card
      · rcases hbig with ⟨d₀, hd₀, hgt₀⟩
        have hrest : ∀ d ∈ dirs, d ≠ d₀ → (capGroup d).card = (F.filter (fun j => fdir j = d)).card := by
          intro d hd hdne
          have hle : (F.filter (fun j => fdir j = d)).card < m₁ := htwo d₀ hd₀ d hd hdne.symm (by omega)
          rw [hcap_card d, Nat.min_eq_right (by omega)]
        have hF_split := Finset.add_sum_erase dirs (fun d => (F.filter (fun j => fdir j = d)).card) hd₀
        have hF'_split := Finset.add_sum_erase dirs (fun d => (capGroup d).card) hd₀
        have hsum_eq : ∑ d ∈ dirs.erase d₀, (capGroup d).card =
            ∑ d ∈ dirs.erase d₀, (F.filter (fun j => fdir j = d)).card :=
          Finset.sum_congr rfl fun d hd => hrest d (Finset.mem_of_mem_erase hd) (Finset.ne_of_mem_erase hd)
        have hcap0 : (capGroup d₀).card = m₁ := by rw [hcap_card d₀, Nat.min_eq_left (by omega)]
        have hmle := hmult_le d₀
        omega
      · push Not at hbig
        have hall_eq : F'.card = F.card := by
          rw [hF'_sum, hF_part]
          refine Finset.sum_congr rfl fun d hd => ?_
          rw [hcap_card d, Nat.min_eq_right (hbig d hd)]
        omega
    let L : List (β) := dirs.toList.flatMap (fun d => (capGroup d).toList)
    have hL_nodup : L.Nodup := by
      rw [List.nodup_flatMap]
      refine ⟨fun d _ => Finset.nodup_toList _, ?_⟩
      refine (Finset.nodup_toList dirs).imp_of_mem fun {d₁ d₂} _ _ hd12 => ?_
      intro a ha hb
      have ha' := (Finset.mem_filter.mp (hcap_sub d₁ (Finset.mem_toList.mp ha))).2
      have hb' := (Finset.mem_filter.mp (hcap_sub d₂ (Finset.mem_toList.mp hb))).2
      exact hd12 (ha'.symm.trans hb')
    have hL_len : L.length = F'.card := by
      have htoFinset : L.toFinset = F' := by
        ext j
        simp only [L, F', List.mem_toFinset, List.mem_flatMap, Finset.mem_toList, Finset.mem_biUnion]
      rw [← htoFinset, List.toFinset_card_of_nodup hL_nodup]
    have hL_contig : ∀ (i j : ℕ) (hi : i < L.length) (hj : j < L.length),
        i < j → fdir (L[i]'hi) = fdir (L[j]'hj) → j - i < m₁ := by
      have hgen : ∀ (ds : List (γ)), ds.Nodup →
          ∀ (i j : ℕ) (hi : i < (ds.flatMap (fun d => (capGroup d).toList)).length)
            (hj : j < (ds.flatMap (fun d => (capGroup d).toList)).length),
            i < j →
            fdir ((ds.flatMap (fun d => (capGroup d).toList))[i]'hi) =
            fdir ((ds.flatMap (fun d => (capGroup d).toList))[j]'hj) → j - i < m₁ := by
        intro ds
        induction ds with
        | nil => intro _ i _ hi; simp at hi
        | cons d ds ih =>
          intro hnd
          rw [List.nodup_cons] at hnd
          intro i j hi hj hij hfeq
          set B := (capGroup d).toList
          set R := ds.flatMap (fun d' => (capGroup d').toList)
          have hM : (d :: ds).flatMap (fun d' => (capGroup d').toList) = B ++ R := rfl
          have hBlen : B.length ≤ m₁ := by simp [B, hcap_le d]
          by_cases hjB : j < B.length
          · omega
          · by_cases hiB : i < B.length
            · exfalso
              have hBi : ((B ++ R)[i]'(by simpa [hM] using hi)) ∈ B := by
                rw [List.getElem_append_left hiB]; exact List.getElem_mem _
              have hRj : ((B ++ R)[j]'(by simpa [hM] using hj)) ∈ R := by
                rw [List.getElem_append_right (by omega)]; exact List.getElem_mem _
              have hfi : fdir ((B ++ R)[i]'(by simpa [hM] using hi)) = d :=
                (Finset.mem_filter.mp (hcap_sub d (Finset.mem_toList.mp hBi))).2
              rcases List.mem_flatMap.mp hRj with ⟨d', hd', hmem'⟩
              have hfj : fdir ((B ++ R)[j]'(by simpa [hM] using hj)) = d' :=
                (Finset.mem_filter.mp (hcap_sub d' (Finset.mem_toList.mp hmem'))).2
              have hdd' : d = d' := hfi.symm.trans (hfeq.trans hfj)
              exact hnd.1 (hdd' ▸ hd')
            · have hlen : ((d :: ds).flatMap (fun d' => (capGroup d').toList)).length =
                  B.length + R.length := List.length_append
              have hi' : i - B.length < R.length := by omega
              have hj' : j - B.length < R.length := by omega
              have hfeq' : fdir (R[i - B.length]'hi') = fdir (R[j - B.length]'hj') := by
                have h1 : (B ++ R)[i]'(by simpa [hM] using hi) = R[i - B.length]'hi' :=
                  List.getElem_append_right (by omega)
                have h2 : (B ++ R)[j]'(by simpa [hM] using hj) = R[j - B.length]'hj' :=
                  List.getElem_append_right (by omega)
                simpa [hM, h1, h2] using hfeq
              have hih := ih hnd.2 (i - B.length) (j - B.length) hi' hj' (by omega) hfeq'
              omega
      exact hgen dirs.toList (Finset.nodup_toList dirs)
    let qF := min (2 * m₁) L.length
    let PF : Fin m₁ → Finset (β) := fun t =>
      ((Finset.range qF).filter (fun idx => idx % m₁ = t.val)).attach.image
        (fun ⟨idx, hidx⟩ => L[idx]'(by
          have h1 := (Finset.mem_filter.mp hidx).1
          rw [Finset.mem_range] at h1; omega))
    refine ⟨PF, ?_, ?_, ?_, ?_, ?_⟩
    · intro t j hj
      rcases Finset.mem_image.mp hj with ⟨⟨idx, hidx⟩, _, rfl⟩
      have hidx_lt : idx < L.length := by
        have h1 := Finset.mem_range.mp (Finset.mem_filter.mp hidx).1
        exact lt_of_lt_of_le h1 (Nat.min_le_right _ _)
      have hmemL : L[idx]'hidx_lt ∈ L := List.getElem_mem _
      rcases List.mem_flatMap.mp hmemL with ⟨d, _, hdmem⟩
      exact (Finset.mem_filter.mp (hcap_sub d (Finset.mem_toList.mp hdmem))).1
    · intro t₁ t₂ hne
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      rcases Finset.mem_image.mp hj1 with ⟨⟨i₁, hi₁⟩, _, hEq1⟩
      rcases Finset.mem_image.mp hj2 with ⟨⟨i₂, hi₂⟩, _, hEq2⟩
      have hidx_eq : i₁ = i₂ := (List.Nodup.getElem_inj_iff hL_nodup).mp (hEq1.trans hEq2.symm)
      have hm1 := (Finset.mem_filter.mp hi₁).2
      have hm2 := (Finset.mem_filter.mp hi₂).2
      rw [hidx_eq] at hm1
      exact hne (Fin.ext (hm1.symm.trans hm2))
    · intro t
      refine (Finset.card_image_le).trans ?_
      rw [Finset.card_attach]
      have hsub : (Finset.range qF).filter (fun idx => idx % m₁ = t.val) ⊆ {t.val, t.val + m₁} := by
        intro idx hidx
        rw [Finset.mem_filter, Finset.mem_range] at hidx
        rw [Finset.mem_insert, Finset.mem_singleton]
        have hq : idx / m₁ < 2 := by
          have hqle : qF ≤ 2 * m₁ := Nat.min_le_left _ _
          have hlt2 : idx < m₁ * 2 := by linarith [hidx.1]
          exact Nat.div_lt_of_lt_mul hlt2
        have hdiv : m₁ * (idx / m₁) + idx % m₁ = idx := Nat.div_add_mod idx m₁
        have hcases : idx / m₁ = 0 ∨ idx / m₁ = 1 := by
          rcases Nat.lt_succ_iff_lt_or_eq.mp hq with h0 | h1
          · left; exact Nat.lt_one_iff.mp h0
          · right; exact h1
        rcases hcases with h0 | h1
        · rw [h0, mul_zero, zero_add] at hdiv; left; omega
        · rw [h1, mul_one] at hdiv; right; omega
      exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans (by simp))
    · intro t a ha b hb hab
      rcases Finset.mem_image.mp ha with ⟨⟨i₁, hi₁⟩, _, rfl⟩
      rcases Finset.mem_image.mp hb with ⟨⟨i₂, hi₂⟩, _, rfl⟩
      have hne12 : i₁ ≠ i₂ := fun h => hab (by subst h; rfl)
      have hmod1 := (Finset.mem_filter.mp hi₁).2
      have hmod2 := (Finset.mem_filter.mp hi₂).2
      intro hfeq
      have hmod_sub : ∀ x y : ℕ, x < y → x % m₁ = y % m₁ → m₁ ≤ y - x := by
        intro x y hxy hmeq
        have hdx := Nat.div_add_mod x m₁
        have hdy := Nat.div_add_mod y m₁
        have hqlt : x / m₁ < y / m₁ := by
          by_contra hge
          have hle : y / m₁ ≤ x / m₁ := by omega
          have := Nat.mul_le_mul_left m₁ hle
          omega
        have h1 : m₁ * (x / m₁ + 1) ≤ m₁ * (y / m₁) := Nat.mul_le_mul_left m₁ hqlt
        rw [Nat.mul_add, mul_one] at h1
        omega
      rcases Nat.lt_or_gt_of_ne hne12 with hlt | hgt
      · have hdiff := hL_contig i₁ i₂ _ _ hlt hfeq
        have hge := hmod_sub i₁ i₂ hlt (hmod1.trans hmod2.symm)
        omega
      · have hdiff := hL_contig i₂ i₁ _ _ hgt hfeq.symm
        have hge := hmod_sub i₂ i₁ hgt (hmod2.trans hmod1.symm)
        omega
    · have hcard_PF : ∀ t : Fin m₁, (PF t).card =
          ((Finset.range qF).filter (fun idx => idx % m₁ = t.val)).card := by
        intro t
        rw [Finset.card_image_of_injective]
        · exact Finset.card_attach
        · rintro ⟨i₁, _⟩ ⟨i₂, _⟩ hEq
          exact Subtype.ext ((List.Nodup.getElem_inj_iff hL_nodup).mp hEq)
      have hsum : ∑ t : Fin m₁, (PF t).card = qF := by
        simp_rw [hcard_PF]
        rw [← Finset.card_biUnion]
        · have hbi : (Finset.univ : Finset (Fin m₁)).biUnion
              (fun t => (Finset.range qF).filter (fun idx => idx % m₁ = t.val)) =
              Finset.range qF := by
            ext idx
            simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter,
              Finset.mem_range]
            constructor
            · rintro ⟨_, h1, _⟩; exact h1
            · intro h1
              exact ⟨⟨idx % m₁, Nat.mod_lt idx (by omega)⟩, h1, rfl⟩
          rw [hbi, Finset.card_range]
        · intro t₁ _ t₂ _ hne
          rw [Function.onFun, Finset.disjoint_left]
          intro idx h1 h2
          exact hne (Fin.ext ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))
      rw [hsum]
      dsimp only [qF]
      rw [hL_len]
      exact min_le_min_left (2 * m₁) hF'_card_ge

/-- **Combinatorial Two-Pack Lemma**:
Given `k` pairwise disjoint nonempty supports `U : Fin k → Finset α` with `|U j| ≥ 3` inside `W`
(where `S` is nonzero on `W` and has at most `p - 1` elements on any 1D line), and `m₁ ≥ 1` buckets,
there exist picks `x : Fin k → α` (`x j ∈ U j`) and pairwise disjoint subsets `P : Fin m₁ → Finset α`
of `Finset.univ.image x` such that:
- `∀ t, (P t).card ≤ 2`;
- if `u, v ∈ P t` with `u ≠ v`, then `projDir (S u) ≠ projDir (S v)` (hence linearly independent);
- `∑ t, (P t).card ≥ min (2 * m₁) (k - ((p - 1) / 3 - m₁))` (with `Nat` subtraction). -/
theorem two_pack_buckets {α : Type*} [DecidableEq α]
    (p k m₁ : ℕ) [Fact p.Prime] (hm₁ : 1 ≤ m₁)
    (S : α → Fin 3 → ZMod p) (W : Finset α)
    (hS0 : ∀ a ∈ W, S a ≠ 0)
    (hline : ∀ d : Fin 3 → ZMod p, d ≠ 0 → (W.filter (fun a => projDir (S a) = d)).card ≤ p - 1)
    (U : Fin k → Finset α)
    (hUW : ∀ j, U j ⊆ W)
    (hUdisj : Pairwise (fun i j => Disjoint (U i) (U j)))
    (hU3 : ∀ j, 3 ≤ (U j).card) :
    ∃ (x : Fin k → α) (P : Fin m₁ → Finset α),
      (∀ j, x j ∈ U j) ∧
      (∀ t, P t ⊆ Finset.univ.image x) ∧
      Pairwise (fun t₁ t₂ => Disjoint (P t₁) (P t₂)) ∧
      (∀ t, (P t).card ≤ 2) ∧
      (∀ t, ∀ u ∈ P t, ∀ v ∈ P t, u ≠ v → projDir (S u) ≠ projDir (S v)) ∧
      min (2 * m₁) (k - ((p - 1) / 3 - m₁)) ≤ ∑ t : Fin m₁, (P t).card := by
  classical
  let isForced : Fin k → Prop := fun j => ∃ d : Fin 3 → ZMod p, ∀ a ∈ U j, projDir (S a) = d
  let F : Finset (Fin k) := Finset.univ.filter isForced
  let N : Finset (Fin k) := Finset.univ.filter (fun j => ¬ isForced j)
  have hFN_card : F.card + N.card = k := by
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin k))) (p := isForced)
    simpa [F, N] using h
  have hUne : ∀ j, (U j).Nonempty := fun j => Finset.card_pos.mp (by have := hU3 j; omega)
  choose x₀ hx₀ using hUne
  let fdir : Fin k → (Fin 3 → ZMod p) := fun j => projDir (S (x₀ j))
  have hfdir_eq : ∀ j ∈ F, ∀ a ∈ U j, projDir (S a) = fdir j := by
    intro j hj a ha
    rcases (Finset.mem_filter.mp hj).2 with ⟨d, hd⟩
    rw [hd a ha, ← hd (x₀ j) (hx₀ j)]
  have hmult_le : ∀ d : Fin 3 → ZMod p, (F.filter (fun j => fdir j = d)).card ≤ (p - 1) / 3 := by
    intro d
    set Fd := F.filter (fun j => fdir j = d)
    by_cases hFd_empty : Fd = ∅
    · simp [hFd_empty]
    · obtain ⟨j₀, hj₀⟩ := Finset.nonempty_iff_ne_empty.mpr hFd_empty
      have hd_ne : d ≠ 0 := by
        have hmem := Finset.mem_filter.mp hj₀
        rw [← hmem.2]
        have hne0 := hS0 (x₀ j₀) (hUW j₀ (hx₀ j₀))
        unfold fdir projDir
        split_ifs with h0 h1 h2
        · intro hzero; have := congrArg (fun v => v 0) hzero
          simp [inv_mul_cancel₀ h0] at this
        · intro hzero; have := congrArg (fun v => v 1) hzero
          simp [inv_mul_cancel₀ h1] at this
        · intro hzero; have := congrArg (fun v => v 2) hzero
          simp [inv_mul_cancel₀ h2] at this
        · exfalso; apply hne0; ext r; fin_cases r <;> tauto
      have hbi_sub : Fd.biUnion U ⊆ W.filter (fun a => projDir (S a) = d) := by
        intro a ha
        rcases Finset.mem_biUnion.mp ha with ⟨j, hj, haU⟩
        rw [Finset.mem_filter] at hj ⊢
        exact ⟨hUW j haU, (hfdir_eq j hj.1 a haU).trans hj.2⟩
      have hcard_bi : 3 * Fd.card ≤ (Fd.biUnion U).card := by
        rw [Finset.card_biUnion (fun i _ j _ hij => hUdisj hij)]
        calc 3 * Fd.card = ∑ _j ∈ Fd, 3 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
          _ ≤ ∑ j ∈ Fd, (U j).card := Finset.sum_le_sum fun j _ => hU3 j
      have hle := (hcard_bi.trans (Finset.card_le_card hbi_sub)).trans (hline d hd_ne)
      omega
  have hpack_F := two_pack_forced m₁ ((p - 1) / 3) hm₁ F fdir hmult_le
  obtain ⟨PF, hPF_sub, hPF_disj, hPF_le2, hPF_dir, hPF_sum⟩ := hpack_F
  have hstepN : ∀ (M : Finset (Fin k)), M ⊆ N →
      ∃ (x : Fin k → α) (P : Fin m₁ → Finset (Fin k)),
        (∀ j, x j ∈ U j) ∧
        (∀ t, P t ⊆ F ∪ M) ∧
        Pairwise (fun t₁ t₂ => Disjoint (P t₁) (P t₂)) ∧
        (∀ t, (P t).card ≤ 2) ∧
        (∀ t, ∀ i ∈ P t, ∀ j ∈ P t, i ≠ j → projDir (S (x i)) ≠ projDir (S (x j))) ∧
        min (2 * m₁) ((∑ t : Fin m₁, (PF t).card) + M.card) ≤ ∑ t : Fin m₁, (P t).card := by
    intro M
    induction M using Finset.induction_on with
    | empty =>
      intro _
      refine ⟨x₀, PF, hx₀, fun t => (hPF_sub t).trans Finset.subset_union_left,
        hPF_disj, hPF_le2, fun t i hi j hj hij => hPF_dir t i hi j hj hij, ?_⟩
      simp
    | @insert a M' haM' ih =>
      intro hsub
      have haN : a ∈ N := hsub (Finset.mem_insert_self a M')
      have hM'N : M' ⊆ N := (Finset.subset_insert a M').trans hsub
      obtain ⟨x, P, hxU, hPsub, hPdisj, hPle2, hPdir, hPsum⟩ := ih hM'N
      have haNotP : ∀ t : Fin m₁, a ∉ P t := by
        intro t haP
        have hmem := hPsub t haP
        rcases Finset.mem_union.mp hmem with haF | haM
        · exact (Finset.mem_filter.mp haN).2 (Finset.mem_filter.mp haF).2
        · exact haM' haM
      by_cases hfull : ∑ t : Fin m₁, (P t).card = 2 * m₁
      · refine ⟨x, P, hxU, fun t => (hPsub t).trans (Finset.union_subset_union_right (Finset.subset_insert a M')),
          hPdisj, hPle2, hPdir, ?_⟩
        rw [hfull]; exact min_le_left _ _
      · have hex : ∃ t₀ : Fin m₁, (P t₀).card < 2 := by
          by_contra hall; push Not at hall
          have hge : 2 * m₁ ≤ ∑ t : Fin m₁, (P t).card := by
            calc 2 * m₁ = ∑ _t : Fin m₁, 2 := by
                  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
              _ ≤ ∑ t : Fin m₁, (P t).card := Finset.sum_le_sum fun t _ => hall t
          have hle : ∑ t : Fin m₁, (P t).card ≤ 2 * m₁ := by
            calc ∑ t : Fin m₁, (P t).card ≤ ∑ _t : Fin m₁, 2 := Finset.sum_le_sum fun t _ => hPle2 t
              _ = 2 * m₁ := by
                  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
          exact hfull (le_antisymm hle hge)
        obtain ⟨t₀, ht₀⟩ := hex
        have hex_ua : ∃ ua ∈ U a, ∀ j ∈ P t₀, projDir (S ua) ≠ projDir (S (x j)) := by
          by_cases hemp : (P t₀).card = 0
          · rw [Finset.card_eq_zero.mp hemp]
            exact ⟨x₀ a, hx₀ a, fun _ hj => absurd hj (Finset.notMem_empty _)⟩
          · have hc1 : (P t₀).card = 1 := by omega
            obtain ⟨j₀, hj₀⟩ := Finset.card_eq_one.mp hc1
            have hnotF : ¬ isForced a := (Finset.mem_filter.mp haN).2
            have hex2 : ∃ ua ∈ U a, projDir (S ua) ≠ projDir (S (x j₀)) := by
              by_contra hall; push Not at hall
              exact hnotF ⟨projDir (S (x j₀)), hall⟩
            obtain ⟨ua, hua, hne⟩ := hex2
            exact ⟨ua, hua, fun j hj => by rw [hj₀] at hj; rw [Finset.mem_singleton.mp hj]; exact hne⟩
        obtain ⟨ua, hua, hua_dir⟩ := hex_ua
        let x' : Fin k → α := Function.update x a ua
        let P' : Fin m₁ → Finset (Fin k) := Function.update P t₀ (insert a (P t₀))
        refine ⟨x', P', ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro j; by_cases hj : j = a
          · subst hj; simpa [x'] using hua
          · simpa [x', hj] using hxU j
        · intro t
          by_cases ht : t = t₀
          · subst ht
            simp only [P', Function.update_self]
            exact Finset.insert_subset (Finset.mem_union_right F (Finset.mem_insert_self a M'))
              ((hPsub t).trans (Finset.union_subset_union_right (Finset.subset_insert a M')))
          · simp only [P', Function.update_of_ne ht]
            exact (hPsub t).trans (Finset.union_subset_union_right (Finset.subset_insert a M'))
        · intro t₁ t₂ hne
          by_cases h1 : t₁ = t₀
          · subst h1
            simp only [P', Function.update_self, Function.update_of_ne hne.symm]
            exact Finset.disjoint_insert_left.mpr ⟨haNotP t₂, hPdisj hne⟩
          · by_cases h2 : t₂ = t₀
            · subst h2
              simp only [P', Function.update_self, Function.update_of_ne h1]
              exact Finset.disjoint_insert_right.mpr ⟨haNotP t₁, hPdisj hne⟩
            · simp only [P', Function.update_of_ne h1, Function.update_of_ne h2]
              exact hPdisj hne
        · intro t
          by_cases ht : t = t₀
          · subst ht
            simp only [P', Function.update_self, Finset.card_insert_of_notMem (haNotP t)]
            omega
          · simp only [P', Function.update_of_ne ht]; exact hPle2 t
        · intro t i hi j hj hij
          have hx'_ne : ∀ r, r ≠ a → x' r = x r := fun r hr => Function.update_of_ne hr _ _
          by_cases ht : t = t₀
          · subst ht
            simp only [P', Function.update_self] at hi hj
            rcases Finset.mem_insert.mp hi with hi_eq | hi' <;>
            rcases Finset.mem_insert.mp hj with hj_eq | hj'
            · exact absurd (hi_eq.trans hj_eq.symm) hij
            · rw [hi_eq]
              have hja : j ≠ a := fun h => haNotP t (h ▸ hj')
              rw [show x' a = ua from Function.update_self a ua x, hx'_ne j hja]
              exact hua_dir j hj'
            · rw [hj_eq]
              have hia : i ≠ a := fun h => haNotP t (h ▸ hi')
              rw [show x' a = ua from Function.update_self a ua x, hx'_ne i hia]
              exact (hua_dir i hi').symm
            · have hia : i ≠ a := fun h => haNotP t (h ▸ hi')
              have hja : j ≠ a := fun h => haNotP t (h ▸ hj')
              rw [hx'_ne i hia, hx'_ne j hja]
              exact hPdir t i hi' j hj' hij
          · simp only [P', Function.update_of_ne ht] at hi hj
            have hia : i ≠ a := fun h => haNotP t (h ▸ hi)
            have hja : j ≠ a := fun h => haNotP t (h ▸ hj)
            rw [hx'_ne i hia, hx'_ne j hja]
            exact hPdir t i hi j hj hij
        · have hsum_eq : ∑ t : Fin m₁, (P' t).card = (∑ t : Fin m₁, (P t).card) + 1 := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t₀),
                ← Finset.add_sum_erase _ (fun t => (P t).card) (Finset.mem_univ t₀)]
            have hrest : ∑ t ∈ Finset.univ.erase t₀, (P' t).card =
                ∑ t ∈ Finset.univ.erase t₀, (P t).card :=
              Finset.sum_congr rfl fun t ht => by
                simp [P', Function.update_of_ne (Finset.ne_of_mem_erase ht)]
            rw [hrest]
            simp only [P', Function.update_self, Finset.card_insert_of_notMem (haNotP t₀)]
            ring
          rw [hsum_eq, Finset.card_insert_of_notMem haM']
          have hle2m : ∑ t : Fin m₁, (P t).card ≤ 2 * m₁ := by
            calc ∑ t : Fin m₁, (P t).card ≤ ∑ _t : Fin m₁, 2 := Finset.sum_le_sum fun t _ => hPle2 t
              _ = 2 * m₁ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
          omega
  obtain ⟨x, Pidx, hxU, _, hPdisj, hPle2, hPdir, hPsum⟩ := hstepN N Finset.Subset.rfl
  have hx_inj : Function.Injective x := by
    intro i j hEq
    by_contra hij
    exact Finset.disjoint_left.mp (hUdisj hij) (hxU i) (hEq ▸ hxU j)
  refine ⟨x, fun t => (Pidx t).image x, hxU, ?_, ?_, ?_, ?_, ?_⟩
  · intro t; exact Finset.image_subset_image (Finset.subset_univ _)
  · intro t₁ t₂ hne
    rw [Finset.disjoint_left]
    intro a ha1 ha2
    rcases Finset.mem_image.mp ha1 with ⟨i₁, hi₁, rfl⟩
    rcases Finset.mem_image.mp ha2 with ⟨i₂, hi₂, hEq⟩
    exact Finset.disjoint_left.mp (hPdisj hne) hi₁ (hx_inj hEq ▸ hi₂)
  · intro t; rw [Finset.card_image_of_injective _ hx_inj]; exact hPle2 t
  · intro t u hu v hv huv
    rcases Finset.mem_image.mp hu with ⟨i, hi, rfl⟩
    rcases Finset.mem_image.mp hv with ⟨j, hj, rfl⟩
    exact hPdir t i hi j hj (fun h => huv (congrArg x h))
  · simp_rw [Finset.card_image_of_injective _ hx_inj]
    have hcomb : min (2 * m₁) (k - ((p - 1) / 3 - m₁)) ≤
        min (2 * m₁) ((∑ t : Fin m₁, (PF t).card) + N.card) := by
      have hmin := hPF_sum
      have hfn := hFN_card
      generalize (∑ t : Fin m₁, (PF t).card) = sPF at hmin ⊢
      generalize F.card = cF at hmin hfn
      generalize N.card = cN at hfn ⊢
      generalize (p - 1) / 3 = Lmax at hmin ⊢
      omega
    exact hcomb.trans hPsum

end SupportAndTwoPack

end DavenportC53
