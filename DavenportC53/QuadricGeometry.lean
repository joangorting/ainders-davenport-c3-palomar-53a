/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.
General odd-prime affine quadric geometry in `𝔽_p^3`:
  1. Symmetric quadratic forms, `phi2` correspondence, and `n×n` diagonalization over `ZMod p`.
  2. Geometric reducibility elimination (`homogRank ≤ 2 → |R| ≤ 2(4p - 4)`).
  3. Smooth point existence & at most 2 affine lines on `Q` through any smooth point.
  4. Dickson's affine quadric point-count dichotomy (`homogRank ≥ 3 → |Z(Q)| ≤ p^2 + p`).
  5. `Reserve143` smooth-point cubic bound (`|supp(Y)| ≤ 6p` for two independent quadrics, `p ≥ 5`).
  6. `Reserve143` `z = 3` radial `(p + 1)`-plane bound (`|supp(Y)| ≤ 3p - 2`).
-/
module

public import DavenportC53.MatroidUnion

@[expose] public section

namespace DavenportC53

/-! ### Part 1: Quadratic Forms, `phi2` Correspondence & Symmetric Diagonalization -/

section QuadBasics

variable {p : ℕ} [Fact p.Prime]

lemma two_ne_zero_zmod (hp3 : 3 ≤ p) : (2 : ZMod p) ≠ 0 := by
  intro h
  have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h
  have := Nat.le_of_dvd (by omega) hdvd
  omega

/-- A degree-`≤ 2` polynomial `Q(x) = q0 + b · x + xᵀ A x` over `ZMod p` with symmetric `A`. -/
structure QuadForm (p : ℕ) where
  q0 : ZMod p
  b : Fin 3 → ZMod p
  A : Fin 3 → Fin 3 → ZMod p
  symm : ∀ i j, A i j = A j i

/-- Evaluate `Q` at `x ∈ 𝔽_p^3`. -/
def QuadForm.eval (Q : QuadForm p) (x : Fin 3 → ZMod p) : ZMod p :=
  Q.q0 + (∑ i : Fin 3, Q.b i * x i) + ∑ i : Fin 3, ∑ j : Fin 3, Q.A i j * x i * x j

/-- Gradient of `Q` at `x`: `∇Q(x)_i = b_i + 2 ∑_j A_{ij} x_j`. -/
def QuadForm.grad (Q : QuadForm p) (x : Fin 3 → ZMod p) : Fin 3 → ZMod p :=
  fun i => Q.b i + 2 * ∑ j : Fin 3, Q.A i j * x j

/-- Homogeneous quadratic part `F(y) = yᵀ A y`. -/
def QuadForm.quadPart (Q : QuadForm p) (y : Fin 3 → ZMod p) : ZMod p :=
  ∑ i : Fin 3, ∑ j : Fin 3, Q.A i j * y i * y j

/-- Taylor expansion around `x₀`: `Q(x₀ + y) = Q(x₀) + ∇Q(x₀) · y + yᵀ A y`. -/
lemma QuadForm.eval_add (Q : QuadForm p) (x₀ y : Fin 3 → ZMod p) :
    Q.eval (x₀ + y) = Q.eval x₀ + (∑ i : Fin 3, Q.grad x₀ i * y i) + Q.quadPart y := by
  unfold QuadForm.eval QuadForm.grad QuadForm.quadPart
  simp only [Fin.sum_univ_three, Pi.add_apply]
  have h01 := Q.symm 0 1; have h02 := Q.symm 0 2; have h12 := Q.symm 1 2
  rw [← h01, ← h02, ← h12]
  ring

/-- `4×4` symmetric homogenized matrix `M_Q` of `Q` over `ZMod p` (`p` odd). -/
def QuadForm.homogMat (Q : QuadForm p) : Fin 4 → Fin 4 → ZMod p :=
  Fin.cases (Fin.cases Q.q0 (fun j => (2 : ZMod p)⁻¹ * Q.b j))
    (fun i => Fin.cases ((2 : ZMod p)⁻¹ * Q.b i) (fun j => Q.A i j))

lemma QuadForm.homogMat_symm (Q : QuadForm p) (r s : Fin 4) :
    Q.homogMat r s = Q.homogMat s r := by
  rcases r.eq_zero_or_eq_succ with rfl | ⟨i, rfl⟩ <;> rcases s.eq_zero_or_eq_succ with rfl | ⟨j, rfl⟩ <;> simp [QuadForm.homogMat, Q.symm]

/-- Homogenized linear map `X ↦ M_Q X` on `𝔽_p^4`. -/
def QuadForm.homogMap (Q : QuadForm p) : (Fin 4 → ZMod p) →ₗ[ZMod p] (Fin 4 → ZMod p) where
  toFun X r := ∑ s : Fin 4, Q.homogMat r s * X s
  map_add' X Y := by funext r; simp [mul_add, Finset.sum_add_distrib]
  map_smul' c X := by funext r; simp [Finset.mul_sum, mul_left_comm]

/-- Rank of the `4×4` homogenized symmetric matrix `M_Q`. -/
noncomputable def QuadForm.homogRank (Q : QuadForm p) : ℕ :=
  Module.finrank (ZMod p) (LinearMap.range Q.homogMap)

lemma QuadForm.homog_eval (hp3 : 3 ≤ p) (Q : QuadForm p) (x : Fin 3 → ZMod p) :
    let X : Fin 4 → ZMod p := ![1, x 0, x 1, x 2]
    ∑ r : Fin 4, ∑ s : Fin 4, Q.homogMat r s * X r * X s = Q.eval x := by
  have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod hp3
  dsimp only
  simp only [QuadForm.eval, Fin.sum_univ_succ, Fin.sum_univ_zero, QuadForm.homogMat,
    Fin.cases_zero, Fin.cases_succ, Matrix.cons_val_zero, Matrix.cons_val_succ, add_zero]
  simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  field_simp [h2]
  ring

lemma QuadForm.homogMap_eq_zero_iff (hp3 : 3 ≤ p) (Q : QuadForm p) (x : Fin 3 → ZMod p) :
    Q.homogMap ![1, x 0, x 1, x 2] = 0 ↔ Q.eval x = 0 ∧ Q.grad x = 0 := by
  have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod hp3
  constructor
  · intro h0
    have e1 := congrFun h0 (Fin.succ 0)
    have e2 := congrFun h0 (Fin.succ 1)
    have e3 := congrFun h0 (Fin.succ 2)
    simp only [QuadForm.homogMap, LinearMap.coe_mk, AddHom.coe_mk, Fin.sum_univ_succ,
      Fin.sum_univ_zero, QuadForm.homogMat, Fin.cases_zero, Fin.cases_succ,
      Matrix.cons_val_zero, Matrix.cons_val_succ, add_zero, Pi.zero_apply] at e1 e2 e3
    simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two] at e1 e2 e3
    have hgrad : Q.grad x = 0 := by
      funext i
      match i with
      | 0 =>
        simp only [QuadForm.grad, Fin.sum_univ_three, Pi.zero_apply]
        have : 2 * ((2 : ZMod p)⁻¹ * Q.b 0 * 1 + (Q.A 0 0 * x 0 + (Q.A 0 1 * x 1 + Q.A 0 2 * x 2))) = 0 := by
          rw [e1, mul_zero]
        field_simp [h2] at this; linear_combination this
      | 1 =>
        simp only [QuadForm.grad, Fin.sum_univ_three, Pi.zero_apply]
        have : 2 * ((2 : ZMod p)⁻¹ * Q.b 1 * 1 + (Q.A 1 0 * x 0 + (Q.A 1 1 * x 1 + Q.A 1 2 * x 2))) = 0 := by
          rw [e2, mul_zero]
        field_simp [h2] at this; linear_combination this
      | 2 =>
        simp only [QuadForm.grad, Fin.sum_univ_three, Pi.zero_apply]
        have : 2 * ((2 : ZMod p)⁻¹ * Q.b 2 * 1 + (Q.A 2 0 * x 0 + (Q.A 2 1 * x 1 + Q.A 2 2 * x 2))) = 0 := by
          rw [e3, mul_zero]
        field_simp [h2] at this; linear_combination this
    refine ⟨?_, hgrad⟩
    have hq := Q.homog_eval hp3 x
    rw [← hq]
    have hlin : ∑ r : Fin 4, ∑ s : Fin 4,
        Q.homogMat r s * (![1, x 0, x 1, x 2] : Fin 4 → ZMod p) r * ![1, x 0, x 1, x 2] s =
        ∑ r : Fin 4, (![1, x 0, x 1, x 2] : Fin 4 → ZMod p) r * Q.homogMap ![1, x 0, x 1, x 2] r := by
      apply Finset.sum_congr rfl; intro r _
      simp only [QuadForm.homogMap, LinearMap.coe_mk, AddHom.coe_mk, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro s _; ring
    rw [hlin, h0]; simp
  · rintro ⟨heval, hgrad⟩
    have g0 : Q.b 0 + 2 * (Q.A 0 0 * x 0 + Q.A 0 1 * x 1 + Q.A 0 2 * x 2) = 0 := by
      simpa [QuadForm.grad, Fin.sum_univ_three] using congrFun hgrad 0
    have g1 : Q.b 1 + 2 * (Q.A 1 0 * x 0 + Q.A 1 1 * x 1 + Q.A 1 2 * x 2) = 0 := by
      simpa [QuadForm.grad, Fin.sum_univ_three] using congrFun hgrad 1
    have g2 : Q.b 2 + 2 * (Q.A 2 0 * x 0 + Q.A 2 1 * x 1 + Q.A 2 2 * x 2) = 0 := by
      simpa [QuadForm.grad, Fin.sum_univ_three] using congrFun hgrad 2
    simp only [QuadForm.eval, Fin.sum_univ_three] at heval
    funext r
    rcases r.eq_zero_or_eq_succ with rfl | ⟨i, rfl⟩
    · simp only [QuadForm.homogMap, LinearMap.coe_mk, AddHom.coe_mk, Fin.sum_univ_succ,
        Fin.sum_univ_zero, QuadForm.homogMat, Fin.cases_zero, Fin.cases_succ,
        Matrix.cons_val_zero, Matrix.cons_val_succ, add_zero, Pi.zero_apply]
      simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
      field_simp [h2]
      linear_combination 2 * heval - x 0 * g0 - x 1 * g1 - x 2 * g2
    · simp only [QuadForm.homogMap, LinearMap.coe_mk, AddHom.coe_mk, Fin.sum_univ_succ,
        Fin.sum_univ_zero, QuadForm.homogMat, Fin.cases_zero, Fin.cases_succ,
        Matrix.cons_val_zero, Matrix.cons_val_succ, add_zero, Pi.zero_apply]
      simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
      match i with
      | 0 => field_simp [h2]; linear_combination g0
      | 1 => field_simp [h2]; linear_combination g1
      | 2 => field_simp [h2]; linear_combination g2

/-- Convert a dual vector `w : Fin 10 → ZMod p` for `phi2 p` into a `QuadForm p`. -/
def quadFormOfDual (p : ℕ) (w : Fin 10 → ZMod p) : QuadForm p where
  q0 := w 0
  b := ![w 1 - (2 : ZMod p)⁻¹ * w 4, w 2 - (2 : ZMod p)⁻¹ * w 5, w 3 - (2 : ZMod p)⁻¹ * w 6]
  A := fun i j =>
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => (2 : ZMod p)⁻¹ * w 4
    | ⟨1, _⟩, ⟨1, _⟩ => (2 : ZMod p)⁻¹ * w 5
    | ⟨2, _⟩, ⟨2, _⟩ => (2 : ZMod p)⁻¹ * w 6
    | ⟨0, _⟩, ⟨1, _⟩ => (2 : ZMod p)⁻¹ * w 7
    | ⟨1, _⟩, ⟨0, _⟩ => (2 : ZMod p)⁻¹ * w 7
    | ⟨0, _⟩, ⟨2, _⟩ => (2 : ZMod p)⁻¹ * w 8
    | ⟨2, _⟩, ⟨0, _⟩ => (2 : ZMod p)⁻¹ * w 8
    | ⟨1, _⟩, ⟨2, _⟩ => (2 : ZMod p)⁻¹ * w 9
    | ⟨2, _⟩, ⟨1, _⟩ => (2 : ZMod p)⁻¹ * w 9
  symm := fun i j => by fin_cases i <;> fin_cases j <;> rfl

lemma quadFormOfDual_eval (hp3 : 3 ≤ p) (w : Fin 10 → ZMod p) (x : Fin 3 → ZMod p) :
    (quadFormOfDual p w).eval x = quadEval p w x := by
  have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod hp3
  have h0 : coeff3 p x (0, 0, 0) = 1 := coeff3_zero_zero_zero x
  have h1 : coeff3 p x (1, 0, 0) = x 0 := coeff3_unit_0 x
  have h2c : coeff3 p x (0, 1, 0) = x 1 := coeff3_unit_1 x
  have h3 : coeff3 p x (0, 0, 1) = x 2 := coeff3_unit_2 x
  have h4 : x 0 + 2 * coeff3 p x (2, 0, 0) = x 0 * x 0 := by have h := coeff3_sq_0 x; rwa [h1] at h
  have h5 : x 1 + 2 * coeff3 p x (0, 2, 0) = x 1 * x 1 := by have h := coeff3_sq_1 x; rwa [h2c] at h
  have h6 : x 2 + 2 * coeff3 p x (0, 0, 2) = x 2 * x 2 := by have h := coeff3_sq_2 x; rwa [h3] at h
  have h7 : coeff3 p x (1, 1, 0) = x 0 * x 1 := by simp [coeff3]
  have h8 : coeff3 p x (1, 0, 1) = x 0 * x 2 := by simp [coeff3]
  have h9 : coeff3 p x (0, 1, 1) = x 1 * x 2 := by simp [coeff3]
  have hp0 : phi2 p x 0 = 1 := h0
  have hp1 : phi2 p x 1 = x 0 := h1
  have hp2 : phi2 p x 2 = x 1 := h2c
  have hp3 : phi2 p x 3 = x 2 := h3
  have hp4 : phi2 p x 4 = coeff3 p x (2, 0, 0) := rfl
  have hp5 : phi2 p x 5 = coeff3 p x (0, 2, 0) := rfl
  have hp6 : phi2 p x 6 = coeff3 p x (0, 0, 2) := rfl
  have hp7 : phi2 p x 7 = x 0 * x 1 := h7
  have hp8 : phi2 p x 8 = x 0 * x 2 := h8
  have hp9 : phi2 p x 9 = x 1 * x 2 := h9
  have hqe : quadEval p w x =
      w 0 * phi2 p x 0 + w 1 * phi2 p x 1 + w 2 * phi2 p x 2 + w 3 * phi2 p x 3 +
      w 4 * phi2 p x 4 + w 5 * phi2 p x 5 + w 6 * phi2 p x 6 + w 7 * phi2 p x 7 +
      w 8 * phi2 p x 8 + w 9 * phi2 p x 9 := by
    unfold quadEval
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc,
      Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc,
      Fin.sum_univ_castSucc, Fin.sum_univ_one]
    rfl
  rw [hqe, hp0, hp1, hp2, hp3, hp4, hp5, hp6, hp7, hp8, hp9]
  unfold QuadForm.eval quadFormOfDual
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  field_simp [h2]
  linear_combination -(w 4) * h4 - (w 5) * h5 - (w 6) * h6

lemma quadFormOfDual_injective (hp3 : 3 ≤ p) {w₁ w₂ : Fin 10 → ZMod p}
    (h : quadFormOfDual p w₁ = quadFormOfDual p w₂) : w₁ = w₂ := by
  have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod hp3
  have hq0 : w₁ 0 = w₂ 0 := congrArg QuadForm.q0 h
  have hA : (quadFormOfDual p w₁).A = (quadFormOfDual p w₂).A := congrArg QuadForm.A h
  have hb : (quadFormOfDual p w₁).b = (quadFormOfDual p w₂).b := congrArg QuadForm.b h
  have h4 : w₁ 4 = w₂ 4 := mul_left_cancel₀ (inv_ne_zero h2) (congrFun (congrFun hA 0) 0)
  have h5 : w₁ 5 = w₂ 5 := mul_left_cancel₀ (inv_ne_zero h2) (congrFun (congrFun hA 1) 1)
  have h6 : w₁ 6 = w₂ 6 := mul_left_cancel₀ (inv_ne_zero h2) (congrFun (congrFun hA 2) 2)
  have h7 : w₁ 7 = w₂ 7 := mul_left_cancel₀ (inv_ne_zero h2) (congrFun (congrFun hA 0) 1)
  have h8 : w₁ 8 = w₂ 8 := mul_left_cancel₀ (inv_ne_zero h2) (congrFun (congrFun hA 0) 2)
  have h9 : w₁ 9 = w₂ 9 := mul_left_cancel₀ (inv_ne_zero h2) (congrFun (congrFun hA 1) 2)
  have h1 : w₁ 1 = w₂ 1 := by
    have := congrFun hb 0; simp only [quadFormOfDual, Matrix.cons_val_zero] at this
    rw [h4] at this; exact sub_left_inj.mp this
  have h2' : w₁ 2 = w₂ 2 := by
    have := congrFun hb 1; simp only [quadFormOfDual, Matrix.cons_val_one] at this
    rw [h5] at this; exact sub_left_inj.mp this
  have h3 : w₁ 3 = w₂ 3 := by
    have := congrFun hb 2; simp only [quadFormOfDual, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at this
    rw [h6] at this; exact sub_left_inj.mp this
  funext i; fin_cases i <;> assumption

/-- Every symmetric bilinear form `B` on `𝔽_p^n` (`p` odd) admits a basis in which `B` is diagonal. -/
theorem exists_diag_basis_symm (hp3 : 3 ≤ p) :
    ∀ (n : ℕ) (B : Fin n → Fin n → ZMod p), (∀ i j, B i j = B j i) →
      ∃ (T : (Fin n → ZMod p) ≃ₗ[ZMod p] (Fin n → ZMod p)) (d : Fin n → ZMod p),
        ∀ u v : Fin n → ZMod p,
          ∑ i : Fin n, ∑ j : Fin n, B i j * (T u) i * (T v) j = ∑ i : Fin n, d i * u i * v i := by
  have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod hp3
  intro n
  induction n with
  | zero =>
    intro B _
    exact ⟨LinearEquiv.refl _ _, fun i => i.elim0, fun _ _ => by simp⟩
  | succ n ih =>
    intro B hsymm
    let evalB (x y : Fin (n + 1) → ZMod p) : ZMod p :=
      ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), B i j * x i * y j
    have hevalB_symm : ∀ x y, evalB x y = evalB y x := by
      intro x y; unfold evalB; rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _
      rw [hsymm]; ring
    have hevalB_add_left : ∀ x₁ x₂ y, evalB (x₁ + x₂) y = evalB x₁ y + evalB x₂ y := by
      intro x₁ x₂ y; unfold evalB
      simp only [Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
    have hevalB_smul_left : ∀ c x y, evalB (c • x) y = c * evalB x y := by
      intro c x y; unfold evalB
      simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _; ring
    have hevalB_add_right : ∀ x y₁ y₂, evalB x (y₁ + y₂) = evalB x y₁ + evalB x y₂ := by
      intro x y₁ y₂; rw [hevalB_symm, hevalB_add_left, hevalB_symm y₁, hevalB_symm y₂]
    have hevalB_smul_right : ∀ c x y, evalB x (c • y) = c * evalB x y := by
      intro c x y; rw [hevalB_symm, hevalB_smul_left, hevalB_symm]
    -- Case 1: B = 0 identically
    by_cases hB0 : ∀ i j, B i j = 0
    · refine ⟨LinearEquiv.refl _ _, fun _ => 0, fun u v => ?_⟩
      simp [hB0]
    -- Case 2: ∃ v₀ ≠ 0 with evalB v₀ v₀ ≠ 0!
    push Not at hB0
    have hex_aniso : ∃ v₀ : Fin (n + 1) → ZMod p, evalB v₀ v₀ ≠ 0 := by
      obtain ⟨i, j, hij⟩ := hB0
      by_cases hii : B i i ≠ 0
      · refine ⟨Pi.single i 1, ?_⟩
        have : evalB (Pi.single i 1) (Pi.single i 1) = B i i := by
          unfold evalB; rw [Finset.sum_eq_single i]
          · rw [Finset.sum_eq_single i]
            · simp
            · intro k _ hki; simp [Pi.single_eq_of_ne hki]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro k _ hki; apply Finset.sum_eq_zero; intro l _; simp [Pi.single_eq_of_ne hki]
          · intro h; exact absurd (Finset.mem_univ _) h
        rwa [this]
      · push Not at hii
        by_cases hjj : B j j ≠ 0
        · refine ⟨Pi.single j 1, ?_⟩
          have : evalB (Pi.single j 1) (Pi.single j 1) = B j j := by
            unfold evalB; rw [Finset.sum_eq_single j]
            · rw [Finset.sum_eq_single j]
              · simp
              · intro k _ hkj; simp [Pi.single_eq_of_ne hkj]
              · intro h; exact absurd (Finset.mem_univ _) h
            · intro k _ hkj; apply Finset.sum_eq_zero; intro l _; simp [Pi.single_eq_of_ne hkj]
            · intro h; exact absurd (Finset.mem_univ _) h
          rwa [this]
        · push Not at hjj
          refine ⟨Pi.single i 1 + Pi.single j 1, ?_⟩
          have hpair : ∀ a b : Fin (n + 1), evalB (Pi.single a 1) (Pi.single b 1) = B a b := by
            intro a b; unfold evalB; rw [Finset.sum_eq_single a]
            · rw [Finset.sum_eq_single b]
              · simp
              · intro k _ hkb; simp [Pi.single_eq_of_ne hkb]
              · intro h; exact absurd (Finset.mem_univ _) h
            · intro k _ hka; apply Finset.sum_eq_zero; intro l _; simp [Pi.single_eq_of_ne hka]
            · intro h; exact absurd (Finset.mem_univ _) h
          rw [hevalB_add_left, hevalB_add_right, hevalB_add_right, hpair, hpair, hpair, hpair,
            hii, hjj, hsymm j i]
          have hsum : (0 : ZMod p) + B i j + (B i j + 0) = 2 * B i j := by ring
          rw [hsum]; exact mul_ne_zero h2 hij
    obtain ⟨v₀, hv₀⟩ := hex_aniso
    have hv₀_ne0 : v₀ ≠ 0 := fun h0 => hv₀ (by simp [evalB, h0])
    -- Build orthogonal complement W = ker (fun y => evalB v₀ y) and basis of W!
    let φ : (Fin (n + 1) → ZMod p) →ₗ[ZMod p] ZMod p :=
      { toFun := fun y => evalB v₀ y
        map_add' := hevalB_add_right v₀
        map_smul' := fun c y => by simpa using hevalB_smul_right c v₀ y }
    have hφ_surj : LinearMap.range φ = ⊤ := by
      rw [Submodule.eq_top_iff']
      intro c
      exact ⟨(c * (evalB v₀ v₀)⁻¹) • v₀, by simp [φ, inv_mul_cancel_right₀ hv₀]⟩
    have hker_dim : Module.finrank (ZMod p) (LinearMap.ker φ) = n := by
      have h := LinearMap.finrank_range_add_finrank_ker φ
      rw [hφ_surj, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at h
      omega
    let bW : Module.Basis (Fin n) (ZMod p) (LinearMap.ker φ) :=
      (Module.finBasis (ZMod p) (LinearMap.ker φ)).reindex (finCongr hker_dim)
    -- Apply IH to B restricted to bW!
    let B' : Fin n → Fin n → ZMod p := fun i j => evalB (bW i).val (bW j).val
    have hB'_symm : ∀ i j, B' i j = B' j i := fun i j => hevalB_symm _ _
    obtain ⟨T', d', hT'⟩ := ih B' hB'_symm
    -- Combine v₀ with bW ∘ T' to get a basis / LinearEquiv T on Fin (n + 1) → ZMod p!
    let mapT : (Fin (n + 1) → ZMod p) →ₗ[ZMod p] (Fin (n + 1) → ZMod p) :=
      { toFun := fun u => u 0 • v₀ + ∑ k : Fin n, (T' (fun j => u j.succ)) k • (bW k).val
        map_add' := fun u v => by
          have htail : (fun j : Fin n => (u + v) j.succ) = (fun j => u j.succ) + (fun j => v j.succ) := rfl
          rw [htail, map_add]
          simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
          abel
        map_smul' := fun c u => by
          have htail : (fun j : Fin n => (c • u) j.succ) = c • (fun j => u j.succ) := rfl
          rw [htail, map_smul]
          simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, smul_add, Finset.smul_sum, smul_smul] }
    have hmapT_inj : Function.Injective mapT := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro u hu
      have h0 : mapT u = 0 := LinearMap.mem_ker.mp hu
      have hφ0 : φ (mapT u) = 0 := by rw [h0, map_zero]
      have hker_sum : φ (∑ k : Fin n, (T' (fun j => u j.succ)) k • (bW k).val) = 0 := by
        rw [map_sum]; apply Finset.sum_eq_zero; intro k _
        rw [map_smul, LinearMap.mem_ker.mp (bW k).property, smul_zero]
      have hu0 : u 0 = 0 := by
        simp only [mapT, LinearMap.coe_mk, AddHom.coe_mk, map_add, map_smul, hker_sum, add_zero,
          smul_eq_mul] at hφ0
        exact (mul_eq_zero.mp hφ0).resolve_right hv₀
      have hsumW : ∑ k : Fin n, (T' (fun j => u j.succ)) k • bW k = 0 := by
        apply Subtype.ext
        have hval : (∑ k : Fin n, (T' (fun j => u j.succ)) k • bW k).val =
            ∑ k : Fin n, (T' (fun j => u j.succ)) k • (bW k).val := by
          simp
        rw [hval, Submodule.coe_zero]
        simpa [mapT, hu0] using h0
      have hT'0 : T' (fun j => u j.succ) = 0 := by
        funext k
        exact (Fintype.linearIndependent_iff.mp bW.linearIndependent) _ hsumW k
      have hutail : (fun j : Fin n => u j.succ) = 0 := T'.injective (by rwa [map_zero])
      funext i
      rcases i.eq_zero_or_eq_succ with rfl | ⟨j, rfl⟩
      · exact hu0
      · exact congrFun hutail j
    let T : (Fin (n + 1) → ZMod p) ≃ₗ[ZMod p] (Fin (n + 1) → ZMod p) :=
      LinearEquiv.ofInjectiveEndo mapT hmapT_inj
    let d : Fin (n + 1) → ZMod p := Fin.cons (evalB v₀ v₀) d'
    refine ⟨T, d, fun u v => ?_⟩
    -- Compute evalB (mapT u) (mapT v) using bilinearity and orthogonality of v₀ and bW!
    have heval_sum_l : ∀ (s : Finset (Fin n)) (c : Fin n → ZMod p) (w : Fin (n + 1) → ZMod p),
        evalB (∑ k ∈ s, c k • (bW k).val) w = ∑ k ∈ s, c k * evalB (bW k).val w := by
      intro s c w
      induction s using Finset.induction_on with
      | empty => simp [evalB]
      | insert a s ha ihs =>
        rw [Finset.sum_insert ha, hevalB_add_left, hevalB_smul_left, ihs, Finset.sum_insert ha]
    have heval_sum_r : ∀ (s : Finset (Fin n)) (c : Fin n → ZMod p) (w : Fin (n + 1) → ZMod p),
        evalB w (∑ k ∈ s, c k • (bW k).val) = ∑ k ∈ s, c k * evalB w (bW k).val := by
      intro s c w
      rw [hevalB_symm, heval_sum_l]; apply Finset.sum_congr rfl; intro k _; rw [hevalB_symm]
    change evalB (mapT u) (mapT v) = ∑ i : Fin (n + 1), d i * u i * v i
    dsimp only [mapT, LinearMap.coe_mk, AddHom.coe_mk]
    rw [hevalB_add_left, hevalB_add_right, hevalB_add_right,
      hevalB_smul_left, hevalB_smul_right, hevalB_smul_left, heval_sum_r,
      heval_sum_l, heval_sum_l]
    have horth1 : ∀ k : Fin n, evalB v₀ (bW k).val = 0 := fun k => LinearMap.mem_ker.mp (bW k).property
    have horth2 : ∀ k : Fin n, evalB (bW k).val v₀ = 0 := fun k => by rw [hevalB_symm]; exact horth1 k
    simp only [hevalB_smul_right, horth1, horth2, mul_zero, Finset.sum_const_zero, add_zero, zero_add]
    have htail_eval : ∑ k : Fin n, T' (fun j => u j.succ) k *
        evalB (bW k).val (∑ l : Fin n, T' (fun j => v j.succ) l • (bW l).val) =
        ∑ j : Fin n, d' j * u j.succ * v j.succ := by
      simp_rw [heval_sum_r, Finset.mul_sum]
      have := hT' (fun j => u j.succ) (fun j => v j.succ)
      rw [← this]
      apply Finset.sum_congr rfl; intro k _; apply Finset.sum_congr rfl; intro l _
      simp only [B']; ring
    rw [htail_eval, Fin.sum_univ_succ]
    simp only [d, Fin.cons_zero, Fin.cons_succ]
    ring

/-! ### Part 2: Geometric Reducibility Elimination (`homogRank ≤ 2 → |R| ≤ 2(4p - 4)`) -/

/-- If `Q(0) = 1` and `Q.homogRank ≤ 2`, then `Z(Q)` is covered by at most two affine planes
(so any sequence in `Z(Q)` with no `p`-term zero-sum has length `≤ 2 * (4 * p - 4)`). -/
theorem card_le_two_affine_planes_of_homogRank_le_two {α : Type*} [DecidableEq α]
    (hp3 : 3 ≤ p) (Q : QuadForm p) (hQ0 : Q.q0 = 1) (hrk : Q.homogRank ≤ 2)
    (S : α → (Fin 3 → ZMod p)) (R : Finset α)
    (hRQ : ∀ x ∈ R, Q.eval (S x) = 0)
    (haff : ∀ (φ : (Fin 3 → ZMod p) →ₗ[ZMod p] ZMod p) (c : ZMod p),
      φ ≠ 0 → (R.filter fun x => φ (S x) = c).card ≤ 4 * p - 4) :
    R.card ≤ 2 * (4 * p - 4) := by
  obtain ⟨T, d, hT⟩ := exists_diag_basis_symm hp3 4 Q.homogMat Q.homogMat_symm
  -- Count nonzero diagonal entries = homogRank Q ≤ 2!
  let nz : Finset (Fin 4) := Finset.univ.filter fun i => d i ≠ 0
  have hnz_le2 : nz.card ≤ 2 := by
    -- Show every i ∈ nz gives a linearly independent vector in range Q.homogMap via T (Pi.single i 1)
    let f : Fin 4 → (Fin 4 → ZMod p) := fun i => Q.homogMap (T (Pi.single i 1))
    have hli : LinearIndependent (ZMod p) (fun i : nz => f i.val) := by
      rw [Fintype.linearIndependent_iff]; intro g hg i
      have hdot : ∑ r : Fin 4, (T (Pi.single i.val 1)) r * (∑ j : nz, g j • f j.val) r = 0 := by
        rw [hg]; simp
      have hstep : ∀ j : nz, ∑ r : Fin 4, (T (Pi.single i.val 1)) r * f j.val r =
          if i.val = j.val then d i.val else 0 := by
        intro j
        have h1 : ∑ r : Fin 4, (T (Pi.single i.val 1)) r * f j.val r =
            ∑ r : Fin 4, ∑ s : Fin 4, Q.homogMat r s * (T (Pi.single i.val 1)) r * (T (Pi.single j.val 1)) s := by
          apply Finset.sum_congr rfl; intro r _
          simp only [f, QuadForm.homogMap, LinearMap.coe_mk, AddHom.coe_mk, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro s _; ring
        rw [h1, hT]
        rw [Finset.sum_eq_single i.val]
        · simp [Pi.single_apply]
        · intro k _ hki; simp [Pi.single_eq_of_ne hki]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum] at hdot
      rw [Finset.sum_comm] at hdot
      have hdot2 : ∑ j : nz, g j * (if i.val = j.val then d i.val else 0) = 0 := by
        refine Eq.trans ?_ hdot
        apply Finset.sum_congr rfl; intro j _
        rw [← hstep j, Finset.mul_sum]; apply Finset.sum_congr rfl; intro r _; ring
      rw [Finset.sum_eq_single i] at hdot2
      · simp only [↓reduceIte] at hdot2
        exact (mul_eq_zero.mp hdot2).resolve_right (Finset.mem_filter.mp i.property).2
      · intro j _ hji
        have : i.val ≠ j.val := fun h => hji (Subtype.ext h.symm)
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hsub : Submodule.span (ZMod p) (Set.range (fun i : nz => f i.val)) ≤ LinearMap.range Q.homogMap := by
      rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact ⟨T (Pi.single i.val 1), rfl⟩
    have hle := Submodule.finrank_mono hsub
    rw [finrank_span_eq_card hli, Fintype.card_coe] at hle
    unfold QuadForm.homogRank at hrk
    omega
  -- Express Q.eval x as ∑ i ∈ nz, d i * (Y i x)^2 where Y i x = (T.symm ![1, x 0, x 1, x 2]) i!
  let Y (i : Fin 4) (x : Fin 3 → ZMod p) : ZMod p := T.symm ![1, x 0, x 1, x 2] i
  have hQ_diag : ∀ x : Fin 3 → ZMod p, Q.eval x = ∑ i ∈ nz, d i * Y i x * Y i x := by
    intro x
    rw [← Q.homog_eval hp3 x]
    have h1 := hT (T.symm ![1, x 0, x 1, x 2]) (T.symm ![1, x 0, x 1, x 2])
    simp only [LinearEquiv.apply_symm_apply] at h1
    rw [h1]
    symm
    apply Finset.sum_subset (Finset.subset_univ nz)
    intro i _ hni
    have hdi : d i = 0 := by
      by_contra h; exact hni (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    simp [hdi]
  -- Helper: any affine form L(x) = Y i x + c * Y j x (or just Y i x) that is nonzero at 0 covers ≤ 4p - 4 points of R!
  have haff_form : ∀ (w : Fin 4 → ZMod p),
      (∑ k : Fin 4, w k * Y k 0 ≠ 0) →
      (R.filter fun x => ∑ k : Fin 4, w k * Y k (S x) = 0).card ≤ 4 * p - 4 := by
    intro w hw0
    -- Write ∑ k, w k * Y k x = c₀ + φ(x) where c₀ = ∑ k, w k * Y k 0 ≠ 0!
    let c₀ : ZMod p := ∑ k : Fin 4, w k * Y k 0
    let φ : (Fin 3 → ZMod p) →ₗ[ZMod p] ZMod p :=
      { toFun := fun x => (∑ k : Fin 4, w k * Y k x) - c₀
        map_add' := fun u v => by
          have hv : (![1, (u + v) 0, (u + v) 1, (u + v) 2] : Fin 4 → ZMod p) + ![1, 0, 0, 0] =
              ![1, u 0, u 1, u 2] + ![1, v 0, v 1, v 2] := by
            funext r; fin_cases r <;> simp
          have hY : ∀ k, Y k (u + v) + Y k 0 = Y k u + Y k v := fun k => by
            have h1 := congrArg T.symm hv
            rw [map_add, map_add] at h1
            simpa [Y] using congrFun h1 k
          have hsum : (∑ k : Fin 4, w k * Y k (u + v)) + c₀ =
              (∑ k : Fin 4, w k * Y k u) + (∑ k : Fin 4, w k * Y k v) := by
            simp only [c₀, ← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl; intro k _; rw [← mul_add, hY k, mul_add]
          linear_combination hsum
        map_smul' := fun c u => by
          have hv : (![1, (c • u) 0, (c • u) 1, (c • u) 2] : Fin 4 → ZMod p) =
              c • ![1, u 0, u 1, u 2] + (1 - c) • ![1, 0, 0, 0] := by
            funext r; fin_cases r <;> simp
          have hY : ∀ k, Y k (c • u) = c * Y k u + (1 - c) * Y k 0 := fun k => by
            have := congrFun (congrArg T.symm hv) k
            rw [map_add, map_smul, map_smul] at this
            simpa [Y] using this
          simp only [RingHom.id_apply, smul_eq_mul, c₀]
          have hsum : ∑ k : Fin 4, w k * Y k (c • u) =
              c * (∑ k : Fin 4, w k * Y k u) + (1 - c) * (∑ k : Fin 4, w k * Y k 0) := by
            simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl; intro k _; rw [hY k]; ring
          linear_combination hsum }
    by_cases hφ0 : φ = 0
    · have hempty : R.filter (fun x => ∑ k : Fin 4, w k * Y k (S x) = 0) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro x _ hzero
        have h1 : φ (S x) = 0 := by rw [hφ0]; rfl
        simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, hzero, zero_sub, neg_eq_zero] at h1
        exact hw0 h1
      rw [hempty, Finset.card_empty]; exact Nat.zero_le _
    · have hfilt : (R.filter fun x => ∑ k : Fin 4, w k * Y k (S x) = 0) =
          R.filter fun x => φ (S x) = -c₀ := by
        apply Finset.filter_congr; intro x _
        simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, sub_eq_iff_eq_add]
        constructor <;> intro h <;> linear_combination h
      rw [hfilt]; exact haff φ (-c₀) hφ0
  -- Split on nz.card ∈ {0, 1, 2}!
  have hQ0_eval : Q.eval 0 = 1 := by simp [QuadForm.eval, hQ0]
  rcases hnz_card : nz.card with _ | _ | _ | k
  · -- nz = ∅ contradicts Q.eval 0 = 1!
    have h0 := hQ_diag 0
    rw [Finset.card_eq_zero.mp hnz_card, Finset.sum_empty, hQ0_eval] at h0
    exact absurd h0 one_ne_zero
  · -- nz = {i}: d i * (Y i x)^2 = 0 ↔ Y i x = 0!
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hnz_card
    have hdi : d i ≠ 0 := (Finset.mem_filter.mp (show i ∈ nz by rw [hi]; exact Finset.mem_singleton_self i)).2
    have hYi0 : Y i 0 ≠ 0 := by
      have h0 := hQ_diag 0; rw [hi, Finset.sum_singleton, hQ0_eval] at h0
      intro h; rw [h, mul_zero] at h0; exact one_ne_zero h0
    have hfilt : R.filter (fun x => ∑ k : Fin 4, (Pi.single i (1 : ZMod p) : Fin 4 → ZMod p) k * Y k (S x) = 0) = R := by
      apply Finset.filter_true_of_mem; intro x hx
      rw [Finset.sum_eq_single i]
      · simp only [Pi.single_eq_same, one_mul]
        have hqx := hQ_diag (S x); rw [hRQ x hx, hi, Finset.sum_singleton] at hqx
        rcases mul_eq_zero.mp hqx.symm with h1 | h2
        · exact (mul_eq_zero.mp h1).resolve_left hdi
        · exact h2
      · intro k _ hki; simp [Pi.single_eq_of_ne hki]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hle := haff_form (Pi.single i 1) (by
      rw [Finset.sum_eq_single i]; · simpa using hYi0
      · intro k _ hki; simp [Pi.single_eq_of_ne hki]
      · intro h; exact absurd (Finset.mem_univ _) h)
    rw [hfilt] at hle; omega
  · -- nz = {i, j}: d i * (Y i)^2 + d j * (Y j)^2 = 0!
    obtain ⟨i, j, hij, hnz_eq⟩ := Finset.card_eq_two.mp hnz_card
    have hdi : d i ≠ 0 := (Finset.mem_filter.mp (show i ∈ nz by rw [hnz_eq]; exact Finset.mem_insert_self i _)).2
    have hdj : d j ≠ 0 := (Finset.mem_filter.mp (show j ∈ nz by rw [hnz_eq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self j))).2
    have hQij : ∀ x, Q.eval x = d i * Y i x * Y i x + d j * Y j x * Y j x := fun x => by
      rw [hQ_diag x, hnz_eq, Finset.sum_pair hij]
    by_cases hsq : ∃ s : ZMod p, s * s = -(d j * (d i)⁻¹)
    · -- Splits into TWO linear forms: (Y i + s Y j) * (Y i - s Y j) = 0!
      obtain ⟨s, hs⟩ := hsq
      let w₁ : Fin 4 → ZMod p := fun k => (if k = i then 1 else 0) + (if k = j then s else 0)
      let w₂ : Fin 4 → ZMod p := fun k => (if k = i then 1 else 0) + (if k = j then -s else 0)
      have hw₁_eval : ∀ x, ∑ k : Fin 4, w₁ k * Y k x = Y i x + s * Y j x := fun x => by
        simp only [w₁, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, one_mul,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hw₂_eval : ∀ x, ∑ k : Fin 4, w₂ k * Y k x = Y i x - s * Y j x := fun x => by
        simp only [w₂, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, one_mul,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
      have hfact : ∀ x, Q.eval x = d i * ((Y i x + s * Y j x) * (Y i x - s * Y j x)) := fun x => by
        rw [hQij x]
        have h1 : d i * (s * s) = -d j := by rw [hs]; field_simp [hdi]
        linear_combination (Y j x * Y j x) * h1
      have hw1_0 : ∑ k : Fin 4, w₁ k * Y k 0 ≠ 0 := by
        rw [hw₁_eval]; intro h0; have := hfact 0; rw [h0, zero_mul, mul_zero, hQ0_eval] at this
        exact one_ne_zero this
      have hw2_0 : ∑ k : Fin 4, w₂ k * Y k 0 ≠ 0 := by
        rw [hw₂_eval]; intro h0; have := hfact 0; rw [h0, mul_zero, mul_zero, hQ0_eval] at this
        exact one_ne_zero this
      have hsub : R ⊆ (R.filter fun x => ∑ k : Fin 4, w₁ k * Y k (S x) = 0) ∪
          (R.filter fun x => ∑ k : Fin 4, w₂ k * Y k (S x) = 0) := by
        intro x hx
        have hqx := hfact (S x); rw [hRQ x hx] at hqx
        rcases mul_eq_zero.mp ((mul_eq_zero.mp hqx.symm).resolve_left hdi) with h1 | h2
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, by rw [hw₁_eval]; exact h1⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, by rw [hw₂_eval]; exact h2⟩)
      have hle1 := haff_form w₁ hw1_0
      have hle2 := haff_form w₂ hw2_0
      have hcu := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      omega
    · -- Non-square: Q.eval x = 0 ↔ Y i x = 0 ∧ Y j x = 0!
      push Not at hsq
      have hboth0 : ∀ x ∈ R, Y i (S x) = 0 ∧ Y j (S x) = 0 := by
        intro x hx
        have hqx := hQij (S x); rw [hRQ x hx] at hqx
        by_cases hj0 : Y j (S x) = 0
        · rw [hj0, mul_zero, add_zero] at hqx
          have hi0 : Y i (S x) = 0 := by
            rcases mul_eq_zero.mp hqx.symm with h1 | h2
            · exact (mul_eq_zero.mp h1).resolve_left hdi
            · exact h2
          exact ⟨hi0, hj0⟩
        · exfalso
          apply hsq (Y i (S x) * (Y j (S x))⁻¹)
          field_simp [hdi, hj0]
          linear_combination hqx.symm
      -- Since Q.eval 0 = 1, either Y i 0 ≠ 0 or Y j 0 ≠ 0!
      have hor0 : Y i 0 ≠ 0 ∨ Y j 0 ≠ 0 := by
        by_contra h; push Not at h
        have h0 := hQij 0; rw [h.1, h.2, hQ0_eval] at h0; simp at h0
      rcases hor0 with hYi0 | hYj0
      · have hfilt : R.filter (fun x => ∑ k : Fin 4, (Pi.single i (1 : ZMod p) : Fin 4 → ZMod p) k * Y k (S x) = 0) = R := by
          apply Finset.filter_true_of_mem; intro x hx
          rw [Finset.sum_eq_single i]
          · simp [(hboth0 x hx).1]
          · intro k _ hki; simp [Pi.single_eq_of_ne hki]
          · intro h; exact absurd (Finset.mem_univ _) h
        have hle := haff_form (Pi.single i 1) (by
          rw [Finset.sum_eq_single i]; · simpa using hYi0
          · intro k _ hki; simp [Pi.single_eq_of_ne hki]
          · intro h; exact absurd (Finset.mem_univ _) h)
        rw [hfilt] at hle; omega
      · have hfilt : R.filter (fun x => ∑ k : Fin 4, (Pi.single j (1 : ZMod p) : Fin 4 → ZMod p) k * Y k (S x) = 0) = R := by
          apply Finset.filter_true_of_mem; intro x hx
          rw [Finset.sum_eq_single j]
          · simp [(hboth0 x hx).2]
          · intro k _ hkj; simp [Pi.single_eq_of_ne hkj]
          · intro h; exact absurd (Finset.mem_univ _) h
        have hle := haff_form (Pi.single j 1) (by
          rw [Finset.sum_eq_single j]; · simpa using hYj0
          · intro k _ hkj; simp [Pi.single_eq_of_ne hkj]
          · intro h; exact absurd (Finset.mem_univ _) h)
        rw [hfilt] at hle; omega
  · omega

end QuadBasics


section SmoothPointAndBounds

variable {p : ℕ} [Fact (Nat.Prime p)]

/-! ### Part 3: Canonical projective directions, uniqueness of singular point, and tangent line bound -/

/-- Canonical representatives of `ℙ^1(𝔽_p)` (`p + 1` elements): `(1, u)` and `(0, 1)`. -/
def projDirs2 (p : ℕ) [Fact (Nat.Prime p)] : Finset (ZMod p × ZMod p) :=
  (Finset.univ.image fun u : ZMod p => ((1 : ZMod p), u)) ∪ {((0 : ZMod p), (1 : ZMod p))}

lemma card_projDirs2 : (projDirs2 p).card = p + 1 := by
  unfold projDirs2
  rw [Finset.card_union_of_disjoint]
  · rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
      Finset.card_univ, ZMod.card, Finset.card_singleton]
  · rw [Finset.disjoint_singleton_right, Finset.mem_image]
    rintro ⟨u, _, h⟩
    exact one_ne_zero (Prod.mk.inj h).1

/-- Normalize a nonzero pair `(a, b) ∈ 𝔽_p^2` to its canonical representative in `projDirs2 p`. -/
noncomputable def normDir2 (v : ZMod p × ZMod p) : ZMod p × ZMod p :=
  if v.1 ≠ 0 then (1, v.1⁻¹ * v.2) else (0, 1)

lemma normDir2_mem {v : ZMod p × ZMod p} (_hv : v ≠ 0) : normDir2 v ∈ projDirs2 p := by
  unfold normDir2 projDirs2
  split_ifs with h1
  · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨v.1⁻¹ * v.2, Finset.mem_univ _, rfl⟩)
  · exact Finset.mem_union_right _ (Finset.mem_singleton_self _)

lemma normDir2_scale {v : ZMod p × ZMod p} (hv : v ≠ 0) :
    ∃ t : ZMod p, t ≠ 0 ∧ v = (t * (normDir2 v).1, t * (normDir2 v).2) := by
  unfold normDir2
  split_ifs with h1
  · refine ⟨v.1, h1, ?_⟩
    ext
    · simp
    · simp [mul_inv_cancel_left₀ h1]
  · push Not at h1
    have h2 : v.2 ≠ 0 := by intro h; exact hv (Prod.ext h1 h)
    refine ⟨v.2, h2, ?_⟩
    ext <;> simp [h1]

lemma normDir2_smul {c : ZMod p} (hc : c ≠ 0) {v : ZMod p × ZMod p} (_hv : v ≠ 0) :
    normDir2 (c * v.1, c * v.2) = normDir2 v := by
  unfold normDir2
  by_cases h1 : v.1 = 0
  · simp [h1]
  · have hc1 : c * v.1 ≠ 0 := mul_ne_zero hc h1
    simp only [h1, hc1, ne_eq, not_false_eq_true, ↓reduceIte, Prod.mk.injEq, true_and]
    field_simp [hc, h1]

/-- Canonical representatives of `ℙ^2(𝔽_p)` (`p^2 + p + 1` elements):
`(1, u, v)`, `(0, 1, v)`, and `(0, 0, 1)`. -/
def projDirs (p : ℕ) [Fact (Nat.Prime p)] : Finset (Fin 3 → ZMod p) :=
  ((Finset.univ : Finset (ZMod p × ZMod p)).image fun uv => ![1, uv.1, uv.2]) ∪
  ((Finset.univ : Finset (ZMod p)).image fun v => ![0, 1, v]) ∪
  {![0, 0, 1]}

/-- Normalize a nonzero vector `y ∈ 𝔽_p^3` to its canonical representative in `projDirs p`. -/
noncomputable def normDir (y : Fin 3 → ZMod p) : Fin 3 → ZMod p :=
  if y 0 ≠ 0 then (y 0)⁻¹ • y
  else if y 1 ≠ 0 then (y 1)⁻¹ • y
  else (y 2)⁻¹ • y

lemma normDir_mem {y : Fin 3 → ZMod p} (hy : y ≠ 0) : normDir y ∈ projDirs p := by
  unfold normDir projDirs
  split_ifs with h0 h1
  · refine Finset.mem_union_left _ (Finset.mem_union_left _ ?_)
    refine Finset.mem_image.mpr ⟨((y 0)⁻¹ * y 1, (y 0)⁻¹ * y 2), Finset.mem_univ _, ?_⟩
    funext i; match i with
    | 0 => simp [inv_mul_cancel₀ h0]
    | 1 => simp
    | 2 => simp
  · push Not at h0
    refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
    refine Finset.mem_image.mpr ⟨(y 1)⁻¹ * y 2, Finset.mem_univ _, ?_⟩
    funext i; match i with
    | 0 => simp [h0]
    | 1 => simp [inv_mul_cancel₀ h1]
    | 2 => simp
  · push Not at h0 h1
    have h2 : y 2 ≠ 0 := by
      intro h; apply hy; funext i; match i with | 0 => exact h0 | 1 => exact h1 | 2 => exact h
    refine Finset.mem_union_right _ (Finset.mem_singleton.mpr ?_)
    funext i; match i with
    | 0 => simp [h0]
    | 1 => simp [h1]
    | 2 => simp [inv_mul_cancel₀ h2]

lemma normDir_scale {y : Fin 3 → ZMod p} (hy : y ≠ 0) :
    ∃ t : ZMod p, t ≠ 0 ∧ y = t • normDir y := by
  unfold normDir
  split_ifs with h0 h1
  · exact ⟨y 0, h0, by rw [smul_smul, mul_inv_cancel₀ h0, one_smul]⟩
  · exact ⟨y 1, h1, by rw [smul_smul, mul_inv_cancel₀ h1, one_smul]⟩
  · push Not at h0 h1
    have h2 : y 2 ≠ 0 := by
      intro h; apply hy; funext i; match i with | 0 => exact h0 | 1 => exact h1 | 2 => exact h
    exact ⟨y 2, h2, by rw [smul_smul, mul_inv_cancel₀ h2, one_smul]⟩

lemma normDir_smul {c : ZMod p} (hc : c ≠ 0) {y : Fin 3 → ZMod p} (hy : y ≠ 0) :
    normDir (c • y) = normDir y := by
  unfold normDir
  by_cases h0 : y 0 = 0
  · by_cases h1 : y 1 = 0
    · have h2 : y 2 ≠ 0 := by
        intro h; apply hy; funext i; match i with | 0 => exact h0 | 1 => exact h1 | 2 => exact h
      simp only [Pi.smul_apply, smul_eq_mul, h0, h1, mul_zero, ne_eq, not_true_eq_false, ↓reduceIte]
      funext i; simp only [Pi.smul_apply, smul_eq_mul]; field_simp [hc, h2]
    · have hc1 : c * y 1 ≠ 0 := mul_ne_zero hc h1
      simp only [Pi.smul_apply, smul_eq_mul, h0, mul_zero, ne_eq, not_true_eq_false, ↓reduceIte,
        h1, hc1, not_false_eq_true]
      funext i; simp only [Pi.smul_apply, smul_eq_mul]; field_simp [hc, h1]
  · have hc0 : c * y 0 ≠ 0 := mul_ne_zero hc h0
    simp only [Pi.smul_apply, smul_eq_mul, h0, hc0, ne_eq, not_false_eq_true, ↓reduceIte]
    funext i; simp only [Pi.smul_apply, smul_eq_mul]; field_simp [hc, h0]

lemma normDir_of_mem {d : Fin 3 → ZMod p} (hd : d ∈ projDirs p) : normDir d = d := by
  unfold projDirs at hd
  rcases Finset.mem_union.mp hd with h12 | h3
  · rcases Finset.mem_union.mp h12 with h1 | h2
    · rcases Finset.mem_image.mp h1 with ⟨uv, _, rfl⟩
      unfold normDir; simp
    · rcases Finset.mem_image.mp h2 with ⟨v, _, rfl⟩
      unfold normDir; simp
  · rcases Finset.mem_singleton.mp h3 with rfl
    unfold normDir; simp

lemma projDirs_ne_zero {d : Fin 3 → ZMod p} (hd : d ∈ projDirs p) : d ≠ 0 := by
  unfold projDirs at hd
  rcases Finset.mem_union.mp hd with h12 | h3
  · rcases Finset.mem_union.mp h12 with h1 | h2
    · rcases Finset.mem_image.mp h1 with ⟨uv, _, rfl⟩
      intro h; exact one_ne_zero (congrFun h 0)
    · rcases Finset.mem_image.mp h2 with ⟨v, _, rfl⟩
      intro h; exact one_ne_zero (congrFun h 1)
  · rcases Finset.mem_singleton.mp h3 with rfl
    intro h; exact one_ne_zero (congrFun h 2)

/-- If `homogRank Q ≥ 3`, then `Q` has at most one affine singular point. -/
theorem singular_point_unique_of_homogRank_ge_three (hp3 : 3 ≤ p) (Q : QuadForm p)
    (hrk : 3 ≤ Q.homogRank) {x₁ x₂ : Fin 3 → ZMod p}
    (h1 : Q.eval x₁ = 0 ∧ Q.grad x₁ = 0) (h2 : Q.eval x₂ = 0 ∧ Q.grad x₂ = 0) :
    x₁ = x₂ := by
  have hker1 : (![1, x₁ 0, x₁ 1, x₁ 2] : Fin 4 → ZMod p) ∈ LinearMap.ker Q.homogMap :=
    LinearMap.mem_ker.mpr ((Q.homogMap_eq_zero_iff hp3 x₁).mpr h1)
  have hker2 : (![1, x₂ 0, x₂ 1, x₂ 2] : Fin 4 → ZMod p) ∈ LinearMap.ker Q.homogMap :=
    LinearMap.mem_ker.mpr ((Q.homogMap_eq_zero_iff hp3 x₂).mpr h2)
  have hrn := LinearMap.finrank_range_add_finrank_ker Q.homogMap
  rw [Module.finrank_fin_fun] at hrn
  unfold QuadForm.homogRank at hrk
  have hker_le1 : Module.finrank (ZMod p) (LinearMap.ker Q.homogMap) ≤ 1 := by omega
  have hdep : ¬ LinearIndependent (ZMod p)
      (![(![1, x₁ 0, x₁ 1, x₁ 2] : Fin 4 → ZMod p), ![1, x₂ 0, x₂ 1, x₂ 2]]) := by
    intro hli
    have hsub : Submodule.span (ZMod p)
        (Set.range ![(![1, x₁ 0, x₁ 1, x₁ 2] : Fin 4 → ZMod p), ![1, x₂ 0, x₂ 1, x₂ 2]]) ≤
        LinearMap.ker Q.homogMap := by
      rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact hker1
      · exact hker2
    have hle := Submodule.finrank_mono hsub
    rw [finrank_span_eq_card hli, Fintype.card_fin] at hle
    exact absurd (hle.trans hker_le1) (by decide)
  rw [Fintype.linearIndependent_iff] at hdep
  push Not at hdep
  obtain ⟨g, hsum, i, hgi⟩ := hdep
  rw [Fin.sum_univ_two] at hsum
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hsum
  have hg0 : g 0 + g 1 = 0 := by
    have := congrFun hsum 0
    simpa using this
  have hg0_ne : g 0 ≠ 0 := by
    intro h; rw [h, zero_add] at hg0
    fin_cases i
    · exact hgi h
    · exact hgi hg0
  have hg1_eq : g 1 = -g 0 := by linear_combination hg0
  funext k
  have hk := congrFun hsum k.succ
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, hg1_eq] at hk
  have hdiff : g 0 * (x₁ k - x₂ k) = 0 := by
    match k with
    | 0 => simp only [Fin.succ_zero_eq_one, Matrix.cons_val_one, Matrix.cons_val_zero] at hk; linear_combination hk
    | 1 => simp only [Fin.succ_one_eq_two, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hk; linear_combination hk
    | 2 =>
      change g 0 * x₁ 2 + -g 0 * x₂ 2 = 0 at hk
      linear_combination hk
  exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hg0_ne)

/-- Any set of size `≥ 2` on a quadric of `homogRank ≥ 3` contains a smooth point. -/
theorem exists_smooth_point_of_card_ge_two (hp3 : 3 ≤ p) (Q : QuadForm p)
    (hrk : 3 ≤ Q.homogRank) {S_set : Finset (Fin 3 → ZMod p)}
    (hQ : ∀ x ∈ S_set, Q.eval x = 0) (hcard : 2 ≤ S_set.card) :
    ∃ x₀ ∈ S_set, Q.grad x₀ ≠ 0 := by
  obtain ⟨x₁, hx₁, x₂, hx₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < S_set.card)
  by_cases h1 : Q.grad x₁ = 0
  · refine ⟨x₂, hx₂, fun h2 => hne ?_⟩
    exact singular_point_unique_of_homogRank_ge_three hp3 Q hrk ⟨hQ x₁ hx₁, h1⟩ ⟨hQ x₂ hx₂, h2⟩
  · exact ⟨x₁, hx₁, h1⟩

/-- Bilinear form associated to the quadratic part `Q.quadPart`. -/
def QuadForm.quadBilin (Q : QuadForm p) (u v : Fin 3 → ZMod p) : ZMod p :=
  ∑ i : Fin 3, ∑ j : Fin 3, Q.A i j * u i * v j

lemma QuadForm.quadPart_add (Q : QuadForm p) (u v : Fin 3 → ZMod p) :
    Q.quadPart (u + v) = Q.quadPart u + 2 * Q.quadBilin u v + Q.quadPart v := by
  unfold QuadForm.quadPart QuadForm.quadBilin
  simp only [Fin.sum_univ_three, Pi.add_apply]
  have h01 := Q.symm 0 1; have h02 := Q.symm 0 2; have h12 := Q.symm 1 2
  rw [← h01, ← h02, ← h12]; ring

lemma QuadForm.quadPart_smul (Q : QuadForm p) (c : ZMod p) (u : Fin 3 → ZMod p) :
    Q.quadPart (c • u) = c * c * Q.quadPart u := by
  unfold QuadForm.quadPart
  simp only [Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul]; ring

lemma QuadForm.quadBilin_symm (Q : QuadForm p) (u v : Fin 3 → ZMod p) :
    Q.quadBilin u v = Q.quadBilin v u := by
  unfold QuadForm.quadBilin
  simp only [Fin.sum_univ_three]
  have h01 := Q.symm 0 1; have h02 := Q.symm 0 2; have h12 := Q.symm 1 2
  rw [← h01, ← h02, ← h12]; ring

lemma QuadForm.quadBilin_add_right (Q : QuadForm p) (u v w : Fin 3 → ZMod p) :
    Q.quadBilin u (v + w) = Q.quadBilin u v + Q.quadBilin u w := by
  unfold QuadForm.quadBilin; simp only [Fin.sum_univ_three, Pi.add_apply]; ring

lemma QuadForm.quadBilin_smul_right (Q : QuadForm p) (u : Fin 3 → ZMod p) (c : ZMod p) (v : Fin 3 → ZMod p) :
    Q.quadBilin u (c • v) = c * Q.quadBilin u v := by
  unfold QuadForm.quadBilin; simp only [Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul]; ring

/-- Linear functional `y ↦ ∇Q(x₀) · y`. -/
def QuadForm.gradLin (Q : QuadForm p) (x₀ : Fin 3 → ZMod p) : (Fin 3 → ZMod p) →ₗ[ZMod p] ZMod p where
  toFun y := ∑ i : Fin 3, Q.grad x₀ i * y i
  map_add' u v := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' c u := by simp [Finset.mul_sum, mul_left_comm]

/-- At a smooth point `x₀` of a quadric `Q` with `homogRank ≥ 3`, `Q.quadPart` does NOT
vanish identically on `ker (Q.gradLin x₀)` (equivalently `L ∤ F`). -/
theorem exists_ker_gradLin_quadPart_ne_zero (hp3 : 3 ≤ p) (Q : QuadForm p)
    (hrk : 3 ≤ Q.homogRank) {x₀ : Fin 3 → ZMod p}
    (hQ0 : Q.eval x₀ = 0) (hg0 : Q.grad x₀ ≠ 0) :
    ∃ w : Fin 3 → ZMod p, Q.gradLin x₀ w = 0 ∧ Q.quadPart w ≠ 0 := by
  by_contra hall
  push Not at hall
  have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod hp3
  have ⟨k₀, hk₀⟩ : ∃ k : Fin 3, Q.grad x₀ k ≠ 0 := by
    by_contra h; push Not at h; exact hg0 (funext h)
  let e₀ : Fin 3 → ZMod p := (Q.grad x₀ k₀)⁻¹ • Pi.single k₀ 1
  have hLe₀ : Q.gradLin x₀ e₀ = 1 := by
    simp only [QuadForm.gradLin, LinearMap.coe_mk, AddHom.coe_mk, e₀, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single k₀]
    · simp [mul_inv_cancel₀ hk₀]
    · intro j _ hjk; simp [Pi.single_eq_of_ne hjk]
    · intro h; exact absurd (Finset.mem_univ _) h
  let M (y : Fin 3 → ZMod p) : ZMod p := 2 * Q.quadBilin e₀ y - Q.quadPart e₀ * Q.gradLin x₀ y
  have hF_fact : ∀ y : Fin 3 → ZMod p, Q.quadPart y = Q.gradLin x₀ y * M y := by
    intro y
    let t := Q.gradLin x₀ y
    let w := y - t • e₀
    have hw : Q.gradLin x₀ w = 0 := by
      simp [w, t, map_sub, map_smul, hLe₀]
    have hy : y = t • e₀ + w := by simp [w]
    have h1 : Q.quadPart y = t * t * Q.quadPart e₀ + 2 * t * Q.quadBilin e₀ w := by
      conv_lhs => rw [hy]
      rw [Q.quadPart_add, Q.quadPart_smul, hall w hw, add_zero]
      have hB : Q.quadBilin (t • e₀) w = t * Q.quadBilin e₀ w := by
        rw [Q.quadBilin_symm, Q.quadBilin_smul_right, Q.quadBilin_symm]
      rw [hB]; ring
    have hB_y : Q.quadBilin e₀ y = t * Q.quadPart e₀ + Q.quadBilin e₀ w := by
      conv_lhs => rw [hy]
      rw [Q.quadBilin_add_right, Q.quadBilin_smul_right]
      rfl
    have : M y = 2 * Q.quadBilin e₀ w + t * Q.quadPart e₀ := by
      simp only [M, t, hB_y]; ring
    rw [h1, this]; ring
  have hM_add : ∀ u v, M (u + v) = M u + M v := fun u v => by
    simp only [M, Q.quadBilin_add_right, map_add]; ring
  have hM_smul : ∀ c u, M (c • u) = c * M u := fun c u => by
    simp only [M, Q.quadBilin_smul_right, map_smul, smul_eq_mul]; ring
  let a : Fin 4 → ZMod p := Fin.cases (-(Q.gradLin x₀ x₀)) (fun i => Q.grad x₀ i)
  let b : Fin 4 → ZMod p := Fin.cases (1 - M x₀) (fun i => M (Pi.single i 1))
  have hα : ∀ (t : ZMod p) (x : Fin 3 → ZMod p),
      (∑ r : Fin 4, a r * (Fin.cons t x : Fin 4 → ZMod p) r) = Q.gradLin x₀ (x - t • x₀) := by
    intro t x
    rw [Fin.sum_univ_succ]
    simp only [a, Fin.cases_zero, Fin.cases_succ, Fin.cons_zero, Fin.cons_succ,
      map_sub, map_smul, smul_eq_mul, QuadForm.gradLin, LinearMap.coe_mk, AddHom.coe_mk]
    ring
  have hβ : ∀ (t : ZMod p) (x : Fin 3 → ZMod p),
      (∑ r : Fin 4, b r * (Fin.cons t x : Fin 4 → ZMod p) r) = t + M (x - t • x₀) := by
    intro t x
    have hx_decomp : x = x 0 • Pi.single 0 1 + x 1 • Pi.single 1 1 + x 2 • Pi.single 2 1 := by
      funext i; match i with | 0 => simp | 1 => simp | 2 => simp
    have hMx : M x = x 0 * M (Pi.single 0 1) + x 1 * M (Pi.single 1 1) + x 2 * M (Pi.single 2 1) := by
      conv_lhs => rw [hx_decomp]
      rw [hM_add, hM_add, hM_smul, hM_smul, hM_smul]
    have hMsub : M (x - t • x₀) = M x - t * M x₀ := by
      have : x - t • x₀ = x + (-t) • x₀ := by ext i; simp [sub_eq_add_neg]
      rw [this, hM_add, hM_smul]; ring
    rw [Fin.sum_univ_succ, Fin.sum_univ_three]
    simp only [b, Fin.cases_zero, Fin.cases_succ, Fin.cons_zero, Fin.cons_succ, hMsub, hMx]
    ring
  have hhom_fact : ∀ X : Fin 4 → ZMod p,
      ∑ r : Fin 4, ∑ s : Fin 4, Q.homogMat r s * X r * X s =
      (∑ r : Fin 4, a r * X r) * (∑ r : Fin 4, b r * X r) := by
    intro X
    let t := X 0
    let x : Fin 3 → ZMod p := fun i => X i.succ
    have hX : X = Fin.cons t x := by
      funext r; rcases r.eq_zero_or_eq_succ with rfl | ⟨i, rfl⟩ <;> simp [t, x]
    rw [hX, hα t x, hβ t x]
    by_cases ht : t = 0
    · rw [ht]
      have hlhs : ∑ r : Fin 4, ∑ s : Fin 4,
          Q.homogMat r s * (Fin.cons (0 : ZMod p) x : Fin 4 → ZMod p) r * (Fin.cons (0 : ZMod p) x : Fin 4 → ZMod p) s = Q.quadPart x := by
        rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, mul_zero, zero_mul, Finset.sum_const_zero, zero_add]
        apply Finset.sum_congr rfl; intro i _
        rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ, mul_zero, zero_add, QuadForm.homogMat, Fin.cases_succ]
      rw [hlhs, zero_smul, sub_zero, zero_add]
      exact hF_fact x
    · let u : Fin 3 → ZMod p := t⁻¹ • x
      have hu_vec : (Fin.cons t x : Fin 4 → ZMod p) = t • (![1, u 0, u 1, u 2] : Fin 4 → ZMod p) := by
        funext r; rcases r.eq_zero_or_eq_succ with rfl | ⟨i, rfl⟩
        · simp
        · rw [Fin.cons_succ]
          match i with
          | 0 => simp [u, mul_inv_cancel_left₀ ht]
          | 1 => simp [u, mul_inv_cancel_left₀ ht]
          | 2 => simp [u, mul_inv_cancel_left₀ ht]
      have hlhs : ∑ r : Fin 4, ∑ s : Fin 4,
          Q.homogMat r s * (Fin.cons t x : Fin 4 → ZMod p) r * (Fin.cons t x : Fin 4 → ZMod p) s = t * t * Q.eval u := by
        rw [hu_vec, ← Q.homog_eval hp3 u, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro r _
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro s _
        simp only [Pi.smul_apply, smul_eq_mul]; ring
      rw [hlhs]
      have hQu : Q.eval u = Q.gradLin x₀ (u - x₀) * (1 + M (u - x₀)) := by
        have h1 := Q.eval_add x₀ (u - x₀)
        have h2' : x₀ + (u - x₀) = u := by abel
        rw [h2', hQ0, zero_add] at h1
        rw [h1, hF_fact (u - x₀)]
        change Q.gradLin x₀ (u - x₀) + Q.gradLin x₀ (u - x₀) * M (u - x₀) = _
        ring
      have hsub : x - t • x₀ = t • (u - x₀) := by
        funext i; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, u]
        field_simp [ht]
      rw [hQu, hsub, map_smul, smul_eq_mul, hM_smul]
      ring
  have hrange_sub : LinearMap.range Q.homogMap ≤ Submodule.span (ZMod p) ({a, b} : Set (Fin 4 → ZMod p)) := by
    rintro _ ⟨Y, rfl⟩
    have hcoeff : Q.homogMap Y =
        ((2 : ZMod p)⁻¹ * ∑ s : Fin 4, b s * Y s) • a +
        ((2 : ZMod p)⁻¹ * ∑ s : Fin 4, a s * Y s) • b := by
      funext r
      let e : Fin 4 → ZMod p := Pi.single r 1
      have hpol := hhom_fact (e + Y)
      have he := hhom_fact e
      have hY := hhom_fact Y
      have hdiff : 2 * Q.homogMap Y r =
          (∑ i : Fin 4, ∑ j : Fin 4, Q.homogMat i j * (e + Y) i * (e + Y) j) -
          (∑ i : Fin 4, ∑ j : Fin 4, Q.homogMat i j * e i * e j) -
          (∑ i : Fin 4, ∑ j : Fin 4, Q.homogMat i j * Y i * Y j) := by
        have hexp : ∑ i : Fin 4, ∑ j : Fin 4, Q.homogMat i j * (e + Y) i * (e + Y) j =
            (∑ i : Fin 4, ∑ j : Fin 4, Q.homogMat i j * e i * e j) +
            (∑ i : Fin 4, ∑ j : Fin 4, Q.homogMat i j * Y i * Y j) +
            (∑ i : Fin 4, ∑ j : Fin 4, Q.homogMat i j * e i * Y j) +
            (∑ i : Fin 4, ∑ j : Fin 4, Q.homogMat i j * Y i * e j) := by
          simp only [Pi.add_apply, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl; intro i _
          apply Finset.sum_congr rfl; intro j _; ring
        have hcross1 : ∑ i : Fin 4, ∑ j : Fin 4, Q.homogMat i j * e i * Y j = Q.homogMap Y r := by
          rw [Finset.sum_eq_single r]
          · simp [e, QuadForm.homogMap]
          · intro i _ hir; simp [e, Pi.single_eq_of_ne hir]
          · intro h; exact absurd (Finset.mem_univ _) h
        have hcross2 : ∑ i : Fin 4, ∑ j : Fin 4, Q.homogMat i j * Y i * e j = Q.homogMap Y r := by
          rw [Finset.sum_comm, Finset.sum_eq_single r]
          · simp only [e, Pi.single_eq_same, mul_one, QuadForm.homogMap, LinearMap.coe_mk, AddHom.coe_mk]
            apply Finset.sum_congr rfl; intro j _; rw [Q.homogMat_symm]
          · intro j _ hjr; simp [e, Pi.single_eq_of_ne hjr]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hexp, hcross1, hcross2]; ring
      rw [hpol, he, hY] at hdiff
      have hae : ∑ s : Fin 4, a s * e s = a r := by
        rw [Finset.sum_eq_single r]; · simp [e]
        · intro s _ hsr; simp [e, Pi.single_eq_of_ne hsr]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hbe : ∑ s : Fin 4, b s * e s = b r := by
        rw [Finset.sum_eq_single r]; · simp [e]
        · intro s _ hsr; simp [e, Pi.single_eq_of_ne hsr]
        · intro h; exact absurd (Finset.mem_univ _) h
      have haeY : ∑ s : Fin 4, a s * (e + Y) s = a r + ∑ s : Fin 4, a s * Y s := by
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, hae]
      have hbeY : ∑ s : Fin 4, b s * (e + Y) s = b r + ∑ s : Fin 4, b s * Y s := by
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, hbe]
      rw [haeY, hbeY, hae, hbe] at hdiff
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      field_simp [h2]
      linear_combination hdiff
    rw [hcoeff]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert a _)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem a (Set.mem_singleton b))))
  have hle := Submodule.finrank_mono hrange_sub
  have hspan_le2 : Module.finrank (ZMod p) (Submodule.span (ZMod p) ({a, b} : Set (Fin 4 → ZMod p))) ≤ 2 := by
    have h1 := finrank_span_le_card (R := ZMod p) ({a, b} : Set (Fin 4 → ZMod p))
    have h2' : ({a, b} : Set (Fin 4 → ZMod p)).toFinset.card ≤ 2 := by
      simpa using Finset.card_le_two (a := a) (b := b)
    omega
  unfold QuadForm.homogRank at hrk
  omega

/-- Tangent directions on `Q` at a smooth point `x₀`: directions `d ∈ projDirs p` where
both `∇Q(x₀) · d = 0` and `F(d) = 0`. -/
def QuadForm.tangentDirs (Q : QuadForm p) (x₀ : Fin 3 → ZMod p) : Finset (Fin 3 → ZMod p) :=
  (projDirs p).filter fun d => Q.gradLin x₀ d = 0 ∧ Q.quadPart d = 0

/-- Elementary 10-line proof: a nonzero quadratic equation over `ZMod p` has at most `2` roots. -/
lemma card_quadratic_roots_le_two (a b c : ZMod p) (h : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) :
    ((Finset.univ : Finset (ZMod p)).filter fun t => a * t * t + b * t + c = 0).card ≤ 2 := by
  set S := (Finset.univ : Finset (ZMod p)).filter fun t => a * t * t + b * t + c = 0
  by_contra hgt; push Not at hgt
  obtain ⟨r₁, hr₁⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  obtain ⟨r₂, hr₂⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hr₁]; omega : 0 < (S.erase r₁).card)
  obtain ⟨r₃, hr₃⟩ := Finset.card_pos.mp (by
    rw [Finset.card_erase_of_mem hr₂, Finset.card_erase_of_mem hr₁]; omega : 0 < ((S.erase r₁).erase r₂).card)
  have hne21 : r₂ ≠ r₁ := (Finset.mem_erase.mp hr₂).1
  have hne32 : r₃ ≠ r₂ := (Finset.mem_erase.mp hr₃).1
  have hne31 : r₃ ≠ r₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp hr₃).2).1
  have e1 : a * r₁ * r₁ + b * r₁ + c = 0 := (Finset.mem_filter.mp hr₁).2
  have e2 : a * r₂ * r₂ + b * r₂ + c = 0 := (Finset.mem_filter.mp (Finset.mem_erase.mp hr₂).2).2
  have e3 : a * r₃ * r₃ + b * r₃ + c = 0 :=
    (Finset.mem_filter.mp (Finset.mem_erase.mp (Finset.mem_erase.mp hr₃).2).2).2
  have d21 : a * (r₂ + r₁) + b = 0 :=
    (mul_eq_zero.mp (show (r₂ - r₁) * (a * (r₂ + r₁) + b) = 0 by linear_combination e2 - e1)).resolve_left
      (sub_ne_zero.mpr hne21)
  have d31 : a * (r₃ + r₁) + b = 0 :=
    (mul_eq_zero.mp (show (r₃ - r₁) * (a * (r₃ + r₁) + b) = 0 by linear_combination e3 - e1)).resolve_left
      (sub_ne_zero.mpr hne31)
  have ha0 : a = 0 :=
    (mul_eq_zero.mp (show a * (r₃ - r₂) = 0 by linear_combination d31 - d21)).resolve_right
      (sub_ne_zero.mpr hne32)
  have hb0 : b = 0 := by rw [ha0, zero_mul, zero_add] at d21; exact d21
  have hc0 : c = 0 := by rw [ha0, hb0] at e1; simpa using e1
  rcases h with ha | hb | hc
  · exact ha ha0
  · exact hb hb0
  · exact hc hc0

/-- Elementary 10-line proof: a cubic with nonzero leading coeff over `ZMod p` has at most `3` roots. -/
lemma card_cubic_roots_le_three (a b c d : ZMod p) (ha : a ≠ 0) :
    ((Finset.univ : Finset (ZMod p)).filter fun t => a * t ^ 3 + b * t ^ 2 + c * t + d = 0).card ≤ 3 := by
  set S := (Finset.univ : Finset (ZMod p)).filter fun t => a * t ^ 3 + b * t ^ 2 + c * t + d = 0
  by_cases hempty : S.card = 0
  · omega
  obtain ⟨r₁, hr₁⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  have e1 : a * r₁ ^ 3 + b * r₁ ^ 2 + c * r₁ + d = 0 := (Finset.mem_filter.mp hr₁).2
  have hsub : S.erase r₁ ⊆
      (Finset.univ : Finset (ZMod p)).filter fun t =>
        a * t * t + (a * r₁ + b) * t + (a * r₁ ^ 2 + b * r₁ + c) = 0 := by
    intro t ht
    have hne : t ≠ r₁ := (Finset.mem_erase.mp ht).1
    have et : a * t ^ 3 + b * t ^ 2 + c * t + d = 0 := (Finset.mem_filter.mp (Finset.mem_erase.mp ht).2).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    exact (mul_eq_zero.mp (show (t - r₁) * (a * t * t + (a * r₁ + b) * t + (a * r₁ ^ 2 + b * r₁ + c)) = 0 by
      linear_combination et - e1)).resolve_left (sub_ne_zero.mpr hne)
  have hle2 := (Finset.card_le_card hsub).trans (card_quadratic_roots_le_two a (a * r₁ + b)
    (a * r₁ ^ 2 + b * r₁ + c) (Or.inl ha))
  rw [Finset.card_erase_of_mem hr₁] at hle2
  omega

/-- At a smooth point `x₀` of a quadric `Q` with `homogRank ≥ 3`, at most `2` affine lines
through `x₀` lie on `Q` (`(Q.tangentDirs x₀).card ≤ 2`). -/
theorem card_tangentDirs_le_two (hp3 : 3 ≤ p) (Q : QuadForm p)
    (hrk : 3 ≤ Q.homogRank) {x₀ : Fin 3 → ZMod p}
    (hQ0 : Q.eval x₀ = 0) (hg0 : Q.grad x₀ ≠ 0) :
    (Q.tangentDirs x₀).card ≤ 2 := by
  obtain ⟨u₁, hu₁L, hu₁F⟩ := exists_ker_gradLin_quadPart_ne_zero hp3 Q hrk hQ0 hg0
  have hu₁_ne : u₁ ≠ 0 := by intro h; rw [h] at hu₁F; simp [QuadForm.quadPart] at hu₁F
  have hker_dim : Module.finrank (ZMod p) (LinearMap.ker (Q.gradLin x₀)) = 2 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker (Q.gradLin x₀)
    rw [Module.finrank_fin_fun] at hrn
    have hsurj : LinearMap.range (Q.gradLin x₀) = ⊤ := by
      rw [Submodule.eq_top_iff']
      intro c
      have ⟨k₀, hk₀⟩ : ∃ k : Fin 3, Q.grad x₀ k ≠ 0 := by
        by_contra h; push Not at h; exact hg0 (funext h)
      refine ⟨(c * (Q.grad x₀ k₀)⁻¹) • Pi.single k₀ 1, ?_⟩
      simp only [QuadForm.gradLin, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single k₀]
      · rw [Pi.single_eq_same, mul_one, mul_comm, mul_assoc, inv_mul_cancel₀ hk₀, mul_one]
      · intro j _ hjk; simp [Pi.single_eq_of_ne hjk]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsurj, finrank_top, Module.finrank_self] at hrn
    omega
  have ⟨u₂_sub, hu₂_not⟩ : ∃ w : LinearMap.ker (Q.gradLin x₀),
      w ∉ Submodule.span (ZMod p) ({⟨u₁, LinearMap.mem_ker.mpr hu₁L⟩} : Set (LinearMap.ker (Q.gradLin x₀))) := by
    by_contra h; push Not at h
    have htop : Submodule.span (ZMod p) ({⟨u₁, LinearMap.mem_ker.mpr hu₁L⟩} : Set (LinearMap.ker (Q.gradLin x₀))) = ⊤ :=
      Submodule.eq_top_iff'.mpr h
    have hle := finrank_span_singleton (K := ZMod p) (show (⟨u₁, LinearMap.mem_ker.mpr hu₁L⟩ : LinearMap.ker (Q.gradLin x₀)) ≠ 0 by intro h; exact hu₁_ne (congrArg Subtype.val h))
    rw [htop, finrank_top, hker_dim] at hle
    omega
  let u₂ : Fin 3 → ZMod p := u₂_sub.val
  have hu₂L : Q.gradLin x₀ u₂ = 0 := LinearMap.mem_ker.mp u₂_sub.property
  have hli : LinearIndependent (ZMod p) (![u₁, u₂] : Fin 2 → Fin 3 → ZMod p) := by
    rw [Fintype.linearIndependent_iff]
    intro g hsum
    rw [Fin.sum_univ_two] at hsum
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hsum
    have hg1 : g 1 = 0 := by
      by_contra h1
      apply hu₂_not
      have heq : u₂_sub = (-(g 1)⁻¹ * g 0) • (⟨u₁, LinearMap.mem_ker.mpr hu₁L⟩ : LinearMap.ker (Q.gradLin x₀)) := by
        apply Subtype.ext
        change u₂ = (-(g 1)⁻¹ * g 0) • u₁
        funext i
        have hi := congrFun hsum i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
        field_simp [h1]; linear_combination hi
      rw [heq]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
    rw [hg1, zero_smul, add_zero] at hsum
    have hg0' : g 0 = 0 := (smul_eq_zero.mp hsum).resolve_right hu₁_ne
    intro i; fin_cases i
    · exact hg0'
    · exact hg1
  have hspan_ker : ∀ v : Fin 3 → ZMod p, Q.gradLin x₀ v = 0 →
      ∃ s t : ZMod p, v = s • u₁ + t • u₂ := by
    intro v hv
    have hsub_le : Submodule.span (ZMod p) (Set.range (![u₁, u₂] : Fin 2 → Fin 3 → ZMod p)) ≤
        LinearMap.ker (Q.gradLin x₀) := by
      rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact LinearMap.mem_ker.mpr hu₁L
      · exact LinearMap.mem_ker.mpr hu₂L
    have heq : Submodule.span (ZMod p) (Set.range (![u₁, u₂] : Fin 2 → Fin 3 → ZMod p)) =
        LinearMap.ker (Q.gradLin x₀) :=
      Submodule.eq_of_le_of_finrank_eq hsub_le (by rw [finrank_span_eq_card hli, Fintype.card_fin, hker_dim])
    have hv_mem : v ∈ Submodule.span (ZMod p) (Set.range (![u₁, u₂] : Fin 2 → Fin 3 → ZMod p)) := by
      rw [heq]; exact LinearMap.mem_ker.mpr hv
    rw [Submodule.mem_span_range_iff_exists_fun] at hv_mem
    obtain ⟨c, hc⟩ := hv_mem
    rw [Fin.sum_univ_two] at hc
    exact ⟨c 0, c 1, hc.symm⟩
  let R : Finset (ZMod p) := (Finset.univ : Finset (ZMod p)).filter fun t =>
    Q.quadPart u₁ * t * t + (2 * Q.quadBilin u₁ u₂) * t + Q.quadPart u₂ = 0
  have hR_le : R.card ≤ 2 := card_quadratic_roots_le_two _ _ _ (Or.inl hu₁F)
  have hmap_ex : ∀ d ∈ Q.tangentDirs x₀, ∃ t ∈ R, d = normDir (t • u₁ + u₂) := by
    intro d hd
    have hmem := Finset.mem_filter.mp hd
    obtain ⟨s, r, hsr⟩ := hspan_ker d hmem.2.1
    have hr : r ≠ 0 := by
      intro hr0
      rw [hr0, zero_smul, add_zero] at hsr
      have hFd := hmem.2.2
      rw [hsr, Q.quadPart_smul] at hFd
      have hs0 : s = 0 := by
        rcases mul_eq_zero.mp hFd with hss | hF0
        · exact mul_self_eq_zero.mp hss
        · exact absurd hF0 hu₁F
      rw [hs0, zero_smul] at hsr
      exact projDirs_ne_zero hmem.1 hsr
    refine ⟨r⁻¹ * s, ?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have h1 : r⁻¹ • d = (r⁻¹ * s) • u₁ + u₂ := by
        rw [hsr, smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hr, one_smul]
      have hF0 : Q.quadPart ((r⁻¹ * s) • u₁ + u₂) = 0 := by
        rw [← h1, Q.quadPart_smul, hmem.2.2, mul_zero]
      rw [Q.quadPart_add, Q.quadPart_smul] at hF0
      have hB : Q.quadBilin ((r⁻¹ * s) • u₁) u₂ = (r⁻¹ * s) * Q.quadBilin u₁ u₂ := by
        rw [Q.quadBilin_symm, Q.quadBilin_smul_right, Q.quadBilin_symm]
      rw [hB] at hF0
      linear_combination hF0
    · have h1 : r⁻¹ • d = (r⁻¹ * s) • u₁ + u₂ := by
        rw [hsr, smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hr, one_smul]
      rw [← h1, normDir_smul (inv_ne_zero hr) (projDirs_ne_zero hmem.1), normDir_of_mem hmem.1]
  have hsub_img : Q.tangentDirs x₀ ⊆ R.image (fun t => normDir (t • u₁ + u₂)) := by
    intro d hd
    obtain ⟨t, htR, hdt⟩ := hmap_ex d hd
    exact Finset.mem_image.mpr ⟨t, htR, hdt.symm⟩
  exact (Finset.card_le_card hsub_img).trans (Finset.card_image_le.trans hR_le)

/-- Fiber bound along a single projective direction `d ∈ projDirs p` from a smooth point `x₀`:
at most `p - 1` points of `S_set \ {x₀}` if `d ∈ tangentDirs`, at most `1` if `d ∉ tangentDirs`. -/
lemma card_dir_fiber_le (Q : QuadForm p) (x₀ : Fin 3 → ZMod p) (hQx₀ : Q.eval x₀ = 0)
    (S_set : Finset (Fin 3 → ZMod p)) (hQ : ∀ x ∈ S_set, Q.eval x = 0)
    (d : Fin 3 → ZMod p) (hd : d ∈ projDirs p) :
    ((S_set.erase x₀).filter fun x => normDir (x - x₀) = d).card ≤
      if d ∈ Q.tangentDirs x₀ then p - 1 else 1 := by
  have hline : ∀ x ∈ (S_set.erase x₀).filter (fun x => normDir (x - x₀) = d),
      ∃ t : ZMod p, t ≠ 0 ∧ x = x₀ + t • d ∧ Q.gradLin x₀ d + t * Q.quadPart d = 0 := by
    intro x hx
    have hmem := Finset.mem_filter.mp hx
    have hne : x - x₀ ≠ 0 := sub_ne_zero.mpr (Finset.mem_erase.mp hmem.1).1
    obtain ⟨t, ht0, htx⟩ := normDir_scale hne
    rw [hmem.2] at htx
    have hx_eq : x = x₀ + t • d := eq_add_of_sub_eq' htx
    have hQx : Q.eval (x₀ + t • d) = 0 := hx_eq ▸ hQ x (Finset.mem_erase.mp hmem.1).2
    rw [Q.eval_add, hQx₀, zero_add, Q.quadPart_smul] at hQx
    have hL : ∑ i : Fin 3, Q.grad x₀ i * (t • d) i = t * Q.gradLin x₀ d := by
      simp only [QuadForm.gradLin, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul,
        Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _; ring
    rw [hL] at hQx
    have hfac : t * (Q.gradLin x₀ d + t * Q.quadPart d) = 0 := by linear_combination hQx
    exact ⟨t, ht0, hx_eq, (mul_eq_zero.mp hfac).resolve_left ht0⟩
  split_ifs with htan
  · have hsub : ((S_set.erase x₀).filter fun x => normDir (x - x₀) = d) ⊆
        ((Finset.univ : Finset (ZMod p)).erase 0).image (fun t => x₀ + t • d) := by
      intro x hx
      obtain ⟨t, ht0, hx_eq, _⟩ := hline x hx
      exact Finset.mem_image.mpr ⟨t, Finset.mem_erase.mpr ⟨ht0, Finset.mem_univ _⟩, hx_eq.symm⟩
    calc ((S_set.erase x₀).filter fun x => normDir (x - x₀) = d).card
        ≤ (((Finset.univ : Finset (ZMod p)).erase 0).image (fun t => x₀ + t • d)).card :=
          Finset.card_le_card hsub
      _ ≤ ((Finset.univ : Finset (ZMod p)).erase 0).card := Finset.card_image_le
      _ = p - 1 := by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
  · rw [Finset.card_le_one]
    intro x₁ hx₁ x₂ hx₂
    obtain ⟨t₁, _, hx1, heq1⟩ := hline x₁ hx₁
    obtain ⟨t₂, _, hx2, heq2⟩ := hline x₂ hx₂
    have hFd : Q.quadPart d ≠ 0 := by
      intro hF0
      rw [hF0, mul_zero, add_zero] at heq1
      exact htan (Finset.mem_filter.mpr ⟨hd, heq1, hF0⟩)
    have ht_eq : t₁ = t₂ := by
      have : (t₁ - t₂) * Q.quadPart d = 0 := by linear_combination heq1 - heq2
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hFd)
    rw [hx1, hx2, ht_eq]

/-! ### Part 4: Dickson's Affine Quadric Bound `|Z_aff(Q)| ≤ p^2 + p` (ALL odd primes `p`) -/

/-- **Dickson's Affine Quadric Bound:** For every odd prime `p` and every quadric `Q` on `𝔽_p^3`
with homogenized rank `homogRank Q ≥ 3`, the affine zero set has at most `p^2 + p` points. -/
theorem card_quadric_zeros_le_sq_add (hp3 : 3 ≤ p) (Q : QuadForm p) (hrk : 3 ≤ Q.homogRank) :
    ((Finset.univ : Finset (Fin 3 → ZMod p)).filter fun x => Q.eval x = 0).card ≤ p ^ 2 + p := by
  classical
  set Z : Finset (Fin 3 → ZMod p) := Finset.univ.filter fun x => Q.eval x = 0
  by_cases hZ2 : Z.card < 2
  · have : 2 ≤ p ^ 2 + p := by nlinarith
    omega
  push Not at hZ2
  have hQ : ∀ x ∈ Z, Q.eval x = 0 := fun x hx => (Finset.mem_filter.mp hx).2
  obtain ⟨x₀, hx₀, hg0⟩ := exists_smooth_point_of_card_ge_two hp3 Q hrk hQ hZ2
  have hQx₀ : Q.eval x₀ = 0 := hQ x₀ hx₀
  let Lnz : Finset (Fin 3 → ZMod p) := (projDirs p).filter fun d => Q.gradLin x₀ d ≠ 0
  let LnzF0 : Finset (Fin 3 → ZMod p) := Lnz.filter fun d => Q.quadPart d = 0
  let T : Finset (Fin 3 → ZMod p) := Q.tangentDirs x₀
  have ⟨k₀, hk₀⟩ : ∃ k : Fin 3, Q.grad x₀ k ≠ 0 := by
    by_contra h; push Not at h; exact hg0 (funext h)
  let e₀ : Fin 3 → ZMod p := (Q.grad x₀ k₀)⁻¹ • Pi.single k₀ 1
  have hLe₀ : Q.gradLin x₀ e₀ = 1 := by
    simp only [QuadForm.gradLin, LinearMap.coe_mk, AddHom.coe_mk, e₀, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single k₀]
    · simp [mul_inv_cancel₀ hk₀]
    · intro j _ hjk; simp [Pi.single_eq_of_ne hjk]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hLnz_card : Lnz.card = p ^ 2 := by
    have hker_dim : Module.finrank (ZMod p) (LinearMap.ker (Q.gradLin x₀)) = 2 := by
      have hrn := LinearMap.finrank_range_add_finrank_ker (Q.gradLin x₀)
      rw [Module.finrank_fin_fun] at hrn
      have hsurj : LinearMap.range (Q.gradLin x₀) = ⊤ := by
        rw [Submodule.eq_top_iff']; intro c
        exact ⟨c • e₀, by rw [map_smul, hLe₀, smul_eq_mul, mul_one]⟩
      rw [hsurj, finrank_top, Module.finrank_self] at hrn; omega
    have hker_card : Fintype.card (LinearMap.ker (Q.gradLin x₀)) = p ^ 2 := by
      have := Module.card_eq_pow_finrank (K := ZMod p) (V := LinearMap.ker (Q.gradLin x₀))
      rw [ZMod.card, hker_dim] at this; exact this
    have hbij : Lnz = Finset.univ.image (fun w : LinearMap.ker (Q.gradLin x₀) => normDir (e₀ + w.val)) := by
      ext d; constructor
      · intro hd
        have hmem := Finset.mem_filter.mp hd
        have hwL : Q.gradLin x₀ ((Q.gradLin x₀ d)⁻¹ • d - e₀) = 0 := by
          rw [map_sub, map_smul, smul_eq_mul, inv_mul_cancel₀ hmem.2, hLe₀, sub_self]
        refine Finset.mem_image.mpr ⟨⟨(Q.gradLin x₀ d)⁻¹ • d - e₀, LinearMap.mem_ker.mpr hwL⟩, Finset.mem_univ _, ?_⟩
        have hsum : e₀ + ((Q.gradLin x₀ d)⁻¹ • d - e₀) = (Q.gradLin x₀ d)⁻¹ • d := by abel
        rw [hsum, normDir_smul (inv_ne_zero hmem.2) (projDirs_ne_zero hmem.1), normDir_of_mem hmem.1]
      · intro hd
        rcases Finset.mem_image.mp hd with ⟨w, _, rfl⟩
        have hLw : Q.gradLin x₀ (e₀ + w.val) = 1 := by
          rw [map_add, hLe₀, LinearMap.mem_ker.mp w.property, add_zero]
        have hne : e₀ + w.val ≠ 0 := by intro h; rw [h, map_zero] at hLw; exact zero_ne_one hLw
        refine Finset.mem_filter.mpr ⟨normDir_mem hne, ?_⟩
        obtain ⟨t, _, hteq⟩ := normDir_scale hne
        intro h0; rw [hteq, map_smul, h0, smul_zero] at hLw; exact zero_ne_one hLw
    rw [hbij, Finset.card_image_of_injective]
    · rw [Finset.card_univ, hker_card]
    · intro w₁ w₂ heq
      have hLw1 : Q.gradLin x₀ (e₀ + w₁.val) = 1 := by
        rw [map_add, hLe₀, LinearMap.mem_ker.mp w₁.property, add_zero]
      have hLw2 : Q.gradLin x₀ (e₀ + w₂.val) = 1 := by
        rw [map_add, hLe₀, LinearMap.mem_ker.mp w₂.property, add_zero]
      have hne1 : e₀ + w₁.val ≠ 0 := by intro h; rw [h, map_zero] at hLw1; exact zero_ne_one hLw1
      have hne2 : e₀ + w₂.val ≠ 0 := by intro h; rw [h, map_zero] at hLw2; exact zero_ne_one hLw2
      obtain ⟨t₁, _, ht1⟩ := normDir_scale hne1
      obtain ⟨t₂, _, ht2⟩ := normDir_scale hne2
      dsimp only at heq
      rw [heq] at ht1
      have hLnorm : Q.gradLin x₀ (normDir (e₀ + w₂.val)) ≠ 0 := by
        intro h0; rw [ht2, map_smul, h0, smul_zero] at hLw2; exact zero_ne_one hLw2
      have ht_eq : t₁ = t₂ := by
        have h1 : t₁ * Q.gradLin x₀ (normDir (e₀ + w₂.val)) = 1 := by
          rw [ht1, map_smul, smul_eq_mul] at hLw1; exact hLw1
        have h2 : t₂ * Q.gradLin x₀ (normDir (e₀ + w₂.val)) = 1 := by
          rw [ht2, map_smul, smul_eq_mul] at hLw2; exact hLw2
        exact mul_right_cancel₀ hLnorm (h1.trans h2.symm)
      apply Subtype.ext
      have : e₀ + w₁.val = e₀ + w₂.val := ht1.trans (by rw [ht_eq, ← ht2])
      exact add_left_cancel this
  have hmaps_in : ∀ x ∈ Z.erase x₀, normDir (x - x₀) ∈ (Lnz \ LnzF0) ∪ T := by
    intro x hx
    have hne : x - x₀ ≠ 0 := sub_ne_zero.mpr (Finset.mem_erase.mp hx).1
    have hd_mem : normDir (x - x₀) ∈ projDirs p := normDir_mem hne
    obtain ⟨t, ht0, htx⟩ := normDir_scale hne
    have hx_eq : x = x₀ + t • normDir (x - x₀) := eq_add_of_sub_eq' htx
    have hQx : Q.eval (x₀ + t • normDir (x - x₀)) = 0 := hx_eq ▸ hQ x (Finset.mem_erase.mp hx).2
    rw [Q.eval_add, hQx₀, zero_add, Q.quadPart_smul] at hQx
    have hL : ∑ i : Fin 3, Q.grad x₀ i * (t • normDir (x - x₀)) i = t * Q.gradLin x₀ (normDir (x - x₀)) := by
      simp only [QuadForm.gradLin, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul,
        Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _; ring
    rw [hL] at hQx
    have heq : Q.gradLin x₀ (normDir (x - x₀)) + t * Q.quadPart (normDir (x - x₀)) = 0 :=
      (mul_eq_zero.mp (show t * _ = 0 by linear_combination hQx)).resolve_left ht0
    by_cases hLd : Q.gradLin x₀ (normDir (x - x₀)) = 0
    · rw [hLd, zero_add] at heq
      have hFd : Q.quadPart (normDir (x - x₀)) = 0 := (mul_eq_zero.mp heq).resolve_left ht0
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hd_mem, hLd, hFd⟩)
    · have hFd : Q.quadPart (normDir (x - x₀)) ≠ 0 := by
        intro h0; rw [h0, mul_zero, add_zero] at heq; exact hLd heq
      refine Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨hd_mem, hLd⟩, ?_⟩)
      simp [LnzF0, hFd]
  have hpart : (Z.erase x₀).card =
      ∑ d ∈ (Lnz \ LnzF0) ∪ T, ((Z.erase x₀).filter fun x => normDir (x - x₀) = d).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext x; simp only [Finset.mem_biUnion, Finset.mem_filter]
      constructor
      · intro hx; exact ⟨normDir (x - x₀), hmaps_in x hx, hx, rfl⟩
      · rintro ⟨_, _, hx, _⟩; exact hx
    · intro d₁ _ d₂ _ hne
      dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro x h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hdisj_LT : Disjoint (Lnz \ LnzF0) T := by
    rw [Finset.disjoint_left]; intro d hd1 hd2
    exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp hd1).1).2 (Finset.mem_filter.mp hd2).2.1
  have hZ_bound : Z.card ≤ 1 + (Lnz \ LnzF0).card + T.card * (p - 1) := by
    have hsum_le : ∑ d ∈ (Lnz \ LnzF0) ∪ T, ((Z.erase x₀).filter fun x => normDir (x - x₀) = d).card ≤
        (Lnz \ LnzF0).card + T.card * (p - 1) := by
      rw [Finset.sum_union hdisj_LT]
      have h1 : ∑ d ∈ Lnz \ LnzF0, ((Z.erase x₀).filter fun x => normDir (x - x₀) = d).card ≤
          (Lnz \ LnzF0).card := by
        calc _ ≤ ∑ _d ∈ Lnz \ LnzF0, 1 := by
              apply Finset.sum_le_sum; intro d hd
              have hnotT : d ∉ T := Finset.disjoint_left.mp hdisj_LT hd
              have hdP : d ∈ projDirs p := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hd).1).1
              simpa [T, hnotT] using card_dir_fiber_le Q x₀ hQx₀ Z hQ d hdP
          _ = (Lnz \ LnzF0).card := by simp
      have h2 : ∑ d ∈ T, ((Z.erase x₀).filter fun x => normDir (x - x₀) = d).card ≤
          T.card * (p - 1) := by
        calc _ ≤ ∑ _d ∈ T, (p - 1) := by
              apply Finset.sum_le_sum; intro d hd
              have hdP : d ∈ projDirs p := (Finset.mem_filter.mp hd).1
              simpa [T, hd] using card_dir_fiber_le Q x₀ hQx₀ Z hQ d hdP
          _ = T.card * (p - 1) := by simp
      omega
    have hcard_er : (Z.erase x₀).card + 1 = Z.card := by
      rw [Finset.card_erase_of_mem hx₀]; omega
    omega
  have hT_le2 : T.card ≤ 2 := card_tangentDirs_le_two hp3 Q hrk hQx₀ hg0
  have hsdiff_eq : (Lnz \ LnzF0).card + LnzF0.card = p ^ 2 := by
    rw [Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _), hLnz_card]
  by_cases hT2 : T.card < 2
  · have hT1 : T.card * (p - 1) ≤ 1 * (p - 1) := Nat.mul_le_mul_right _ (by omega)
    omega
  have hT_eq2 : T.card = 2 := by omega
  obtain ⟨d₁, d₂, hd12, hT_eq⟩ := Finset.card_eq_two.mp hT_eq2
  have hd1T : d₁ ∈ T := by rw [hT_eq]; exact Finset.mem_insert_self _ _
  have hd2T : d₂ ∈ T := by rw [hT_eq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hd1P : d₁ ∈ projDirs p := (Finset.mem_filter.mp hd1T).1
  have hd2P : d₂ ∈ projDirs p := (Finset.mem_filter.mp hd2T).1
  have hd1L : Q.gradLin x₀ d₁ = 0 := (Finset.mem_filter.mp hd1T).2.1
  have hd2L : Q.gradLin x₀ d₂ = 0 := (Finset.mem_filter.mp hd2T).2.1
  have hd1F : Q.quadPart d₁ = 0 := (Finset.mem_filter.mp hd1T).2.2
  have hd2F : Q.quadPart d₂ = 0 := (Finset.mem_filter.mp hd2T).2.2
  have hli12 : LinearIndependent (ZMod p) (![d₁, d₂] : Fin 2 → Fin 3 → ZMod p) := by
    rw [Fintype.linearIndependent_iff]; intro g hsum
    rw [Fin.sum_univ_two] at hsum; simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hsum
    have hg1 : g 1 = 0 := by
      by_contra h1
      have hd_eq : d₂ = (-(g 1)⁻¹ * g 0) • d₁ := by
        funext i; have hi := congrFun hsum i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
        field_simp [h1]; linear_combination hi
      have hc0 : -(g 1)⁻¹ * g 0 ≠ 0 := by
        intro hc; rw [hc, zero_smul] at hd_eq; exact projDirs_ne_zero hd2P hd_eq
      have : d₂ = d₁ := by
        rw [← normDir_of_mem hd2P, hd_eq, normDir_smul hc0 (projDirs_ne_zero hd1P), normDir_of_mem hd1P]
      exact hd12 this.symm
    rw [hg1, zero_smul, add_zero] at hsum
    have hg0' : g 0 = 0 := (smul_eq_zero.mp hsum).resolve_right (projDirs_ne_zero hd1P)
    intro i; fin_cases i
    · exact hg0'
    · exact hg1
  let lam : ZMod p := 2 * Q.quadBilin d₁ d₂
  have hlam : lam ≠ 0 := by
    intro hlam0
    obtain ⟨w, hwL, hwF⟩ := exists_ker_gradLin_quadPart_ne_zero hp3 Q hrk hQx₀ hg0
    have hker_dim : Module.finrank (ZMod p) (LinearMap.ker (Q.gradLin x₀)) = 2 := by
      have hrn := LinearMap.finrank_range_add_finrank_ker (Q.gradLin x₀)
      rw [Module.finrank_fin_fun] at hrn
      have hsurj : LinearMap.range (Q.gradLin x₀) = ⊤ := by
        rw [Submodule.eq_top_iff']; intro c
        exact ⟨c • e₀, by rw [map_smul, hLe₀, smul_eq_mul, mul_one]⟩
      rw [hsurj, finrank_top, Module.finrank_self] at hrn; omega
    have hsub_le : Submodule.span (ZMod p) (Set.range (![d₁, d₂] : Fin 2 → Fin 3 → ZMod p)) ≤
        LinearMap.ker (Q.gradLin x₀) := by
      rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact LinearMap.mem_ker.mpr hd1L
      · exact LinearMap.mem_ker.mpr hd2L
    have heq := Submodule.eq_of_le_of_finrank_eq hsub_le
      (by rw [finrank_span_eq_card hli12, Fintype.card_fin, hker_dim])
    have hw_mem : w ∈ Submodule.span (ZMod p) (Set.range (![d₁, d₂] : Fin 2 → Fin 3 → ZMod p)) := by
      rw [heq]; exact LinearMap.mem_ker.mpr hwL
    rw [Submodule.mem_span_range_iff_exists_fun] at hw_mem
    obtain ⟨c, hc⟩ := hw_mem
    rw [Fin.sum_univ_two] at hc
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hc
    rw [← hc, Q.quadPart_add, Q.quadPart_smul, Q.quadPart_smul, hd1F, hd2F, mul_zero, mul_zero,
      zero_add, add_zero] at hwF
    have hB : Q.quadBilin (c 0 • d₁) (c 1 • d₂) = c 0 * c 1 * Q.quadBilin d₁ d₂ := by
      rw [Q.quadBilin_smul_right, Q.quadBilin_symm, Q.quadBilin_smul_right, Q.quadBilin_symm]; ring
    rw [hB] at hwF
    have : 2 * (c 0 * c 1 * Q.quadBilin d₁ d₂) = c 0 * c 1 * lam := by simp only [lam]; ring
    rw [this, hlam0, mul_zero] at hwF
    exact hwF rfl
  let a₀ : ZMod p := Q.quadPart e₀
  let b₁ : ZMod p := 2 * Q.quadBilin e₀ d₁
  let b₂ : ZMod p := 2 * Q.quadBilin e₀ d₂
  have hF_form : ∀ t₁ t₂ : ZMod p,
      Q.quadPart (e₀ + t₁ • d₁ + t₂ • d₂) = a₀ + b₁ * t₁ + b₂ * t₂ + lam * t₁ * t₂ := by
    intro t₁ t₂
    have h1 := Q.quadPart_add (e₀ + t₁ • d₁) (t₂ • d₂)
    have h2 := Q.quadPart_add e₀ (t₁ • d₁)
    have h3 : Q.quadPart (t₁ • d₁) = 0 := by rw [Q.quadPart_smul, hd1F, mul_zero]
    have h4 : Q.quadPart (t₂ • d₂) = 0 := by rw [Q.quadPart_smul, hd2F, mul_zero]
    have h5 : Q.quadBilin e₀ (t₁ • d₁) = t₁ * Q.quadBilin e₀ d₁ := Q.quadBilin_smul_right e₀ t₁ d₁
    have h6 : Q.quadBilin (e₀ + t₁ • d₁) (t₂ • d₂) = t₂ * Q.quadBilin e₀ d₂ + t₁ * t₂ * Q.quadBilin d₁ d₂ := by
      rw [Q.quadBilin_smul_right, Q.quadBilin_symm, Q.quadBilin_add_right, Q.quadBilin_symm d₂ e₀,
        Q.quadBilin_smul_right, Q.quadBilin_symm d₂ d₁]
      ring
    rw [h1, h2, h3, h4, h5, h6]
    simp only [a₀, b₁, b₂, lam]; ring
  have hnorm_mem_LnzF0 : ∀ t₁ t₂ : ZMod p,
      a₀ + b₁ * t₁ + b₂ * t₂ + lam * t₁ * t₂ = 0 →
      normDir (e₀ + t₁ • d₁ + t₂ • d₂) ∈ LnzF0 := by
    intro t₁ t₂ hzero
    have hLv : Q.gradLin x₀ (e₀ + t₁ • d₁ + t₂ • d₂) = 1 := by
      rw [map_add, map_add, hLe₀, map_smul, hd1L, map_smul, hd2L, smul_zero, smul_zero, add_zero, add_zero]
    have hv_ne : e₀ + t₁ • d₁ + t₂ • d₂ ≠ 0 := by
      intro h; rw [h, map_zero] at hLv; exact zero_ne_one hLv
    obtain ⟨s, hs0, hseq⟩ := normDir_scale hv_ne
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨normDir_mem hv_ne, ?_⟩, ?_⟩
    · intro h0; rw [hseq, map_smul, h0, smul_zero] at hLv; exact zero_ne_one hLv
    · have hF0 : Q.quadPart (e₀ + t₁ • d₁ + t₂ • d₂) = 0 := by rw [hF_form]; exact hzero
      rw [hseq, Q.quadPart_smul] at hF0
      exact (mul_eq_zero.mp hF0).resolve_left (mul_ne_zero hs0 hs0)
  have hnorm_inj : ∀ t₁ t₂ t₁' t₂' : ZMod p,
      normDir (e₀ + t₁ • d₁ + t₂ • d₂) = normDir (e₀ + t₁' • d₁ + t₂' • d₂) →
      t₁ = t₁' ∧ t₂ = t₂' := by
    intro t₁ t₂ t₁' t₂' heq
    have hL1 : Q.gradLin x₀ (e₀ + t₁ • d₁ + t₂ • d₂) = 1 := by rw [map_add, map_add, hLe₀, map_smul, hd1L, map_smul, hd2L, smul_zero, smul_zero, add_zero, add_zero]
    have hL2 : Q.gradLin x₀ (e₀ + t₁' • d₁ + t₂' • d₂) = 1 := by rw [map_add, map_add, hLe₀, map_smul, hd1L, map_smul, hd2L, smul_zero, smul_zero, add_zero, add_zero]
    have hne1 : e₀ + t₁ • d₁ + t₂ • d₂ ≠ 0 := by intro h; rw [h, map_zero] at hL1; exact zero_ne_one hL1
    have hne2 : e₀ + t₁' • d₁ + t₂' • d₂ ≠ 0 := by intro h; rw [h, map_zero] at hL2; exact zero_ne_one hL2
    obtain ⟨s₁, _, hs1⟩ := normDir_scale hne1
    obtain ⟨s₂, _, hs2⟩ := normDir_scale hne2
    rw [heq] at hs1
    have hLn : Q.gradLin x₀ (normDir (e₀ + t₁' • d₁ + t₂' • d₂)) ≠ 0 := by
      intro h0; rw [hs2, map_smul, h0, smul_zero] at hL2; exact zero_ne_one hL2
    have hs_eq : s₁ = s₂ := by
      have h1 : s₁ * Q.gradLin x₀ (normDir (e₀ + t₁' • d₁ + t₂' • d₂)) = 1 := by
        rw [hs1, map_smul, smul_eq_mul] at hL1; exact hL1
      have h2 : s₂ * Q.gradLin x₀ (normDir (e₀ + t₁' • d₁ + t₂' • d₂)) = 1 := by
        rw [hs2, map_smul, smul_eq_mul] at hL2; exact hL2
      exact mul_right_cancel₀ hLn (h1.trans h2.symm)
    have hveq : e₀ + t₁ • d₁ + t₂ • d₂ = e₀ + t₁' • d₁ + t₂' • d₂ := hs1.trans (by rw [hs_eq, ← hs2])
    have hdiff : (t₁ - t₁') • d₁ + (t₂ - t₂') • d₂ = 0 := by
      have : (t₁ • d₁ + t₂ • d₂) = (t₁' • d₁ + t₂' • d₂) := by
        have h1 : e₀ + (t₁ • d₁ + t₂ • d₂) = e₀ + (t₁' • d₁ + t₂' • d₂) := by
          simpa [add_assoc] using hveq
        exact add_left_cancel h1
      rw [sub_smul, sub_smul]; linear_combination this
    have hli_app := Fintype.linearIndependent_iff.mp hli12 ![t₁ - t₁', t₂ - t₂'] (by
      rw [Fin.sum_univ_two]; simpa using hdiff)
    exact ⟨sub_eq_zero.mp (hli_app 0), sub_eq_zero.mp (hli_app 1)⟩
  let Δ : ZMod p := a₀ - b₁ * b₂ * lam⁻¹
  have hLnzF0_ge : p - 1 ≤ LnzF0.card := by
    by_cases hΔ : Δ = 0
    · let f : ZMod p → Fin 3 → ZMod p := fun t₂ => normDir (e₀ + (-b₂ * lam⁻¹) • d₁ + t₂ • d₂)
      have hsub : (Finset.univ : Finset (ZMod p)).image f ⊆ LnzF0 := by
        intro d hd; rcases Finset.mem_image.mp hd with ⟨t₂, _, rfl⟩
        apply hnorm_mem_LnzF0
        have hΔ' : a₀ = b₁ * b₂ * lam⁻¹ := sub_eq_zero.mp hΔ
        rw [hΔ']; field_simp [hlam]; ring
      have hinj : Function.Injective f := fun a b h => (hnorm_inj _ _ _ _ h).2
      have hc := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, ZMod.card] at hc
      omega
    · let S₁ : Finset (ZMod p) := Finset.univ.erase (-b₂ * lam⁻¹)
      let g : ZMod p → Fin 3 → ZMod p := fun t₁ =>
        normDir (e₀ + t₁ • d₁ + (-b₁ * lam⁻¹ - Δ * (lam * (t₁ + b₂ * lam⁻¹))⁻¹) • d₂)
      have hsub : S₁.image g ⊆ LnzF0 := by
        intro d hd; rcases Finset.mem_image.mp hd with ⟨t₁, ht1, rfl⟩
        apply hnorm_mem_LnzF0
        have hnz : t₁ + b₂ * lam⁻¹ ≠ 0 := by
          intro h0; exact (Finset.mem_erase.mp ht1).1 (by linear_combination h0)
        have hnz2 : lam * (t₁ + b₂ * lam⁻¹) ≠ 0 := mul_ne_zero hlam hnz
        have hnz3 : t₁ * lam + b₂ ≠ 0 := by intro h; apply hnz; field_simp [hlam]; linear_combination h
        dsimp only [Δ]; field_simp [hlam, hnz, hnz2, hnz3]; ring
      have hinj : Function.Injective g := fun a b h => (hnorm_inj _ _ _ _ h).1
      have hc := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ hinj, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, ZMod.card] at hc
      exact hc
  have hT_mul : T.card * (p - 1) = 2 * (p - 1) := by rw [hT_eq2]
  omega

/-! ### Part 5: Smooth-Point Cubic Bound for `Q₁ = Q₂ = 0` (`|S_set| ≤ 5 * p`) -/

/-- **Smooth-Point Cubic Bound:** If `p ≥ 3`, `Q₁, Q₂ : QuadForm p` are linearly independent
(not proportional: `∀ c, ∃ x, Q₂.eval x ≠ c * Q₁.eval x`), and `homogRank Q₁ ≥ 3`,
then any common zero set `S_set ⊆ Z(Q₁) ∩ Z(Q₂)` has at most **`5 * p`** points.
(Yields `55 < 73` at `p = 11` and `35 < 41` at `p = 7`) -/
theorem card_inter_two_quadrics_le (hp3 : 3 ≤ p) (Q₁ Q₂ : QuadForm p)
    (hrk : 3 ≤ Q₁.homogRank)
    (hindep : ∀ c : ZMod p, ∃ x : Fin 3 → ZMod p, Q₂.eval x ≠ c * Q₁.eval x)
    {S_set : Finset (Fin 3 → ZMod p)}
    (hQ₁ : ∀ x ∈ S_set, Q₁.eval x = 0) (hQ₂ : ∀ x ∈ S_set, Q₂.eval x = 0) :
    S_set.card ≤ 5 * p := by
  by_cases hcard2 : S_set.card < 2
  · omega
  push Not at hcard2
  obtain ⟨x₀, hx₀, hg1⟩ := exists_smooth_point_of_card_ge_two hp3 Q₁ hrk hQ₁ hcard2
  have hQ₁x₀ : Q₁.eval x₀ = 0 := hQ₁ x₀ hx₀
  have hQ₂x₀ : Q₂.eval x₀ = 0 := hQ₂ x₀ hx₀
  let C (d : Fin 3 → ZMod p) : ZMod p :=
    Q₁.quadPart d * Q₂.gradLin x₀ d - Q₂.quadPart d * Q₁.gradLin x₀ d
  have hC_smul : ∀ (t : ZMod p) (d : Fin 3 → ZMod p), C (t • d) = t ^ 3 * C d := by
    intro t d
    simp only [C, Q₁.quadPart_smul, Q₂.quadPart_smul, map_smul, smul_eq_mul]; ring
  have hC_nz : ∃ v₁ : Fin 3 → ZMod p, C v₁ ≠ 0 := by
    by_contra hC0
    push Not at hC0
    have hL2_ker : ∀ y : Fin 3 → ZMod p, Q₁.gradLin x₀ y = 0 → Q₂.gradLin x₀ y = 0 := by
      obtain ⟨u₁, hu₁L, hu₁F⟩ := exists_ker_gradLin_quadPart_ne_zero hp3 Q₁ hrk hQ₁x₀ hg1
      have hL2_u1 : Q₂.gradLin x₀ u₁ = 0 := by
        have h := hC0 u₁; simp only [C, hu₁L, mul_zero, sub_zero] at h
        exact (mul_eq_zero.mp h).resolve_left hu₁F
      intro y hyL
      by_contra hL2y
      have hall0 : ∀ t : ZMod p, Q₁.quadPart u₁ * t * t + (2 * Q₁.quadBilin u₁ y) * t + Q₁.quadPart y = 0 := by
        intro t
        have htL : Q₁.gradLin x₀ (t • u₁ + y) = 0 := by rw [map_add, map_smul, hu₁L, hyL]; simp
        have hCt := hC0 (t • u₁ + y)
        simp only [C, htL, mul_zero, sub_zero, map_add, map_smul, hL2_u1, smul_zero, zero_add] at hCt
        have hF0 : Q₁.quadPart (t • u₁ + y) = 0 := (mul_eq_zero.mp hCt).resolve_right hL2y
        rw [Q₁.quadPart_add, Q₁.quadPart_smul] at hF0
        have hB : Q₁.quadBilin (t • u₁) y = t * Q₁.quadBilin u₁ y := by
          rw [Q₁.quadBilin_symm, Q₁.quadBilin_smul_right, Q₁.quadBilin_symm]
        rw [hB] at hF0; linear_combination hF0
      have hle2 := card_quadratic_roots_le_two (Q₁.quadPart u₁) (2 * Q₁.quadBilin u₁ y) (Q₁.quadPart y)
        (Or.inl hu₁F)
      have hall_f : ((Finset.univ : Finset (ZMod p)).filter fun t =>
          Q₁.quadPart u₁ * t * t + (2 * Q₁.quadBilin u₁ y) * t + Q₁.quadPart y = 0) = Finset.univ :=
        Finset.filter_true_of_mem fun t _ => hall0 t
      rw [hall_f, Finset.card_univ, ZMod.card] at hle2
      omega
    have ⟨k₀, hk₀⟩ : ∃ k : Fin 3, Q₁.grad x₀ k ≠ 0 := by
      by_contra h; push Not at h; exact hg1 (funext h)
    let e₀ : Fin 3 → ZMod p := (Q₁.grad x₀ k₀)⁻¹ • Pi.single k₀ 1
    have hLe₀ : Q₁.gradLin x₀ e₀ = 1 := by
      simp only [QuadForm.gradLin, LinearMap.coe_mk, AddHom.coe_mk, e₀, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single k₀]
      · simp [mul_inv_cancel₀ hk₀]
      · intro j _ hjk; simp [Pi.single_eq_of_ne hjk]
      · intro h; exact absurd (Finset.mem_univ _) h
    let c : ZMod p := Q₂.gradLin x₀ e₀
    have hL2_eq : ∀ y, Q₂.gradLin x₀ y = c * Q₁.gradLin x₀ y := fun y => by
      have hw : Q₁.gradLin x₀ (y - Q₁.gradLin x₀ y • e₀) = 0 := by
        simp [map_sub, map_smul, hLe₀]
      have h := hL2_ker _ hw
      rw [map_sub, map_smul, smul_eq_mul] at h
      linear_combination h
    have hG_nz : ∀ y, Q₁.gradLin x₀ y ≠ 0 → Q₂.quadPart y = c * Q₁.quadPart y := by
      intro y hLy
      have h := hC0 y
      simp only [C, hL2_eq y] at h
      have hfac : (c * Q₁.quadPart y - Q₂.quadPart y) * Q₁.gradLin x₀ y = 0 := by linear_combination h
      exact (sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right hLy)).symm
    have hG_all : ∀ y, Q₂.quadPart y = c * Q₁.quadPart y := by
      intro y
      by_cases hLy : Q₁.gradLin x₀ y = 0
      · have h0 : ∀ t : ZMod p,
            (Q₂.quadPart y - c * Q₁.quadPart y) * t * t +
            (2 * (Q₂.quadBilin e₀ y - c * Q₁.quadBilin e₀ y)) * t +
            (Q₂.quadPart e₀ - c * Q₁.quadPart e₀) = 0 := by
          intro t
          have hLt : Q₁.gradLin x₀ (e₀ + t • y) = 1 := by
            rw [map_add, hLe₀, map_smul, hLy, smul_zero, add_zero]
          have hEq := hG_nz (e₀ + t • y) (by rw [hLt]; exact one_ne_zero)
          have h2a := Q₂.quadPart_add e₀ (t • y)
          have h1a := Q₁.quadPart_add e₀ (t • y)
          have h2s := Q₂.quadPart_smul t y
          have h1s := Q₁.quadPart_smul t y
          have h2b := Q₂.quadBilin_smul_right e₀ t y
          have h1b := Q₁.quadBilin_smul_right e₀ t y
          rw [h2a, h1a, h2s, h1s, h2b, h1b] at hEq
          linear_combination hEq
        by_contra hne
        have hle2 := card_quadratic_roots_le_two
          (Q₂.quadPart y - c * Q₁.quadPart y)
          (2 * (Q₂.quadBilin e₀ y - c * Q₁.quadBilin e₀ y))
          (Q₂.quadPart e₀ - c * Q₁.quadPart e₀)
          (Or.inl (sub_ne_zero.mpr hne))
        have hall_f : ((Finset.univ : Finset (ZMod p)).filter fun t =>
            (Q₂.quadPart y - c * Q₁.quadPart y) * t * t +
            (2 * (Q₂.quadBilin e₀ y - c * Q₁.quadBilin e₀ y)) * t +
            (Q₂.quadPart e₀ - c * Q₁.quadPart e₀) = 0) = Finset.univ :=
          Finset.filter_true_of_mem fun t _ => h0 t
        rw [hall_f, Finset.card_univ, ZMod.card] at hle2
        omega
      · exact hG_nz y hLy
    obtain ⟨x, hx⟩ := hindep c
    apply hx
    have h1 := Q₁.eval_add x₀ (x - x₀)
    have h2 := Q₂.eval_add x₀ (x - x₀)
    have hadd : x₀ + (x - x₀) = x := by abel
    rw [hadd, hQ₁x₀, zero_add] at h1
    rw [hadd, hQ₂x₀, zero_add] at h2
    change Q₂.eval x = Q₂.gradLin x₀ (x - x₀) + Q₂.quadPart (x - x₀) at h2
    change Q₁.eval x = Q₁.gradLin x₀ (x - x₀) + Q₁.quadPart (x - x₀) at h1
    rw [h2, h1, hL2_eq, hG_all]; ring
  obtain ⟨v₁, hv₁⟩ := hC_nz
  have hv₁_ne : v₁ ≠ 0 := by
    intro h; subst h; simp only [C, QuadForm.quadPart, map_zero, mul_zero, sub_self] at hv₁
    exact hv₁ rfl
  have ⟨k₁, hk₁⟩ : ∃ k : Fin 3, v₁ k ≠ 0 := by
    by_contra h; push Not at h; exact hv₁_ne (funext h)
  let i₂ : Fin 3 := if k₁ = 0 then 1 else 0
  let i₃ : Fin 3 := if k₁ = 2 then 1 else 2
  have hk12 : k₁ ≠ i₂ := by dsimp only [i₂]; fin_cases k₁ <;> decide
  have hk13 : k₁ ≠ i₃ := by dsimp only [i₃]; fin_cases k₁ <;> decide
  have h23 : i₂ ≠ i₃ := by dsimp only [i₂, i₃]; fin_cases k₁ <;> decide
  let v₂ : Fin 3 → ZMod p := Pi.single i₂ 1
  let v₃ : Fin 3 → ZMod p := Pi.single i₃ 1
  have hdecomp : ∀ d : Fin 3 → ZMod p,
      ∃ c₁ c₂ c₃ : ZMod p, d = c₁ • v₁ + c₂ • v₂ + c₃ • v₃ := by
    intro d
    let c₁ := d k₁ * (v₁ k₁)⁻¹
    let c₂ := d i₂ - c₁ * v₁ i₂
    let c₃ := d i₃ - c₁ * v₁ i₃
    refine ⟨c₁, c₂, c₃, ?_⟩
    funext i
    have hcases : i = k₁ ∨ i = i₂ ∨ i = i₃ := by
      dsimp only [i₂, i₃]; fin_cases k₁ <;> fin_cases i <;> decide
    rcases hcases with rfl | rfl | rfl
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, v₂, v₃,
        Pi.single_eq_of_ne hk12, Pi.single_eq_of_ne hk13, mul_zero, add_zero, c₁]
      rw [mul_assoc, inv_mul_cancel₀ hk₁, mul_one]
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, v₂, v₃,
        Pi.single_eq_same, Pi.single_eq_of_ne h23, mul_one, mul_zero, add_zero, c₂]
      ring
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, v₂, v₃,
        Pi.single_eq_same, Pi.single_eq_of_ne h23.symm, mul_one, mul_zero, add_zero, c₃]
      ring
  let Z_C : Finset (Fin 3 → ZMod p) := (projDirs p).filter fun d => C d = 0
  have hZC_le : Z_C.card ≤ 3 * (p + 1) := by
    let Rw (w : ZMod p × ZMod p) : Finset (ZMod p) :=
      (Finset.univ : Finset (ZMod p)).filter fun lam => C (lam • v₁ + (w.1 • v₂ + w.2 • v₃)) = 0
    have hRw_le3 : ∀ w : ZMod p × ZMod p, (Rw w).card ≤ 3 := by
      intro w
      let u := w.1 • v₂ + w.2 • v₃
      let a3 : ZMod p := C v₁
      let a2 : ZMod p := Q₁.quadPart v₁ * Q₂.gradLin x₀ u + 2 * Q₁.quadBilin v₁ u * Q₂.gradLin x₀ v₁ -
        (Q₂.quadPart v₁ * Q₁.gradLin x₀ u + 2 * Q₂.quadBilin v₁ u * Q₁.gradLin x₀ v₁)
      let a1 : ZMod p := 2 * Q₁.quadBilin v₁ u * Q₂.gradLin x₀ u + Q₁.quadPart u * Q₂.gradLin x₀ v₁ -
        (2 * Q₂.quadBilin v₁ u * Q₁.gradLin x₀ u + Q₂.quadPart u * Q₁.gradLin x₀ v₁)
      let a0 : ZMod p := C u
      have hpoly : ∀ lam : ZMod p, C (lam • v₁ + u) = a3 * lam ^ 3 + a2 * lam ^ 2 + a1 * lam + a0 := by
        intro lam
        simp only [C, Q₁.quadPart_add, Q₂.quadPart_add, Q₁.quadPart_smul, Q₂.quadPart_smul,
          map_add, map_smul, smul_eq_mul]
        have hB1 : Q₁.quadBilin (lam • v₁) u = lam * Q₁.quadBilin v₁ u := by
          rw [Q₁.quadBilin_symm, Q₁.quadBilin_smul_right, Q₁.quadBilin_symm]
        have hB2 : Q₂.quadBilin (lam • v₁) u = lam * Q₂.quadBilin v₁ u := by
          rw [Q₂.quadBilin_symm, Q₂.quadBilin_smul_right, Q₂.quadBilin_symm]
        rw [hB1, hB2]
        simp only [a3, a2, a1, a0, C]; ring
      have heq : Rw w = (Finset.univ : Finset (ZMod p)).filter fun lam =>
          a3 * lam ^ 3 + a2 * lam ^ 2 + a1 * lam + a0 = 0 := by
        apply Finset.filter_congr; intro lam _; rw [hpoly lam]
      rw [heq]
      exact card_cubic_roots_le_three a3 a2 a1 a0 hv₁
    have hsub : Z_C ⊆ (projDirs2 p).biUnion fun w =>
        (Rw w).image fun lam => normDir (lam • v₁ + (w.1 • v₂ + w.2 • v₃)) := by
      intro d hd
      have hmem := Finset.mem_filter.mp hd
      obtain ⟨c₁, c₂, c₃, hdc⟩ := hdecomp d
      have hc23 : (c₂, c₃) ≠ (0, 0) := by
        intro h0
        have hc2 : c₂ = 0 := (Prod.mk.inj h0).1
        have hc3 : c₃ = 0 := (Prod.mk.inj h0).2
        rw [hc2, hc3, zero_smul, zero_smul, add_zero, add_zero] at hdc
        have hCd := hmem.2
        rw [hdc, hC_smul] at hCd
        have hc1_0 : c₁ = 0 := by
          have := (mul_eq_zero.mp hCd).resolve_right hv₁
          exact eq_zero_of_pow_eq_zero this
        rw [hc1_0, zero_smul] at hdc
        exact projDirs_ne_zero hmem.1 hdc
      obtain ⟨t, ht0, ht_eq⟩ := normDir2_scale hc23
      let w := normDir2 (c₂, c₃)
      have hw_mem : w ∈ projDirs2 p := normDir2_mem hc23
      have hc2_eq : c₂ = t * w.1 := (Prod.mk.inj ht_eq).1
      have hc3_eq : c₃ = t * w.2 := (Prod.mk.inj ht_eq).2
      let lam := t⁻¹ * c₁
      have hd_scaled : t⁻¹ • d = lam • v₁ + (w.1 • v₂ + w.2 • v₃) := by
        rw [hdc, hc2_eq, hc3_eq]
        funext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, lam]
        field_simp [ht0]; ring
      have hlam_mem : lam ∈ Rw w := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [← hd_scaled, hC_smul, hmem.2, mul_zero]
      refine Finset.mem_biUnion.mpr ⟨w, hw_mem, Finset.mem_image.mpr ⟨lam, hlam_mem, ?_⟩⟩
      rw [← hd_scaled, normDir_smul (inv_ne_zero ht0) (projDirs_ne_zero hmem.1), normDir_of_mem hmem.1]
    calc Z_C.card
        ≤ ((projDirs2 p).biUnion fun w =>
            (Rw w).image fun lam => normDir (lam • v₁ + (w.1 • v₂ + w.2 • v₃))).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ w ∈ projDirs2 p, ((Rw w).image fun lam => normDir (lam • v₁ + (w.1 • v₂ + w.2 • v₃))).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ w ∈ projDirs2 p, (Rw w).card := Finset.sum_le_sum fun _ _ => Finset.card_image_le
      _ ≤ ∑ _w ∈ projDirs2 p, 3 := Finset.sum_le_sum fun w _ => hRw_le3 w
      _ = 3 * (p + 1) := by rw [Finset.sum_const, smul_eq_mul, card_projDirs2, mul_comm]
  have hmaps_ZC : ∀ x ∈ S_set.erase x₀, normDir (x - x₀) ∈ Z_C := by
    intro x hx
    have hne : x - x₀ ≠ 0 := sub_ne_zero.mpr (Finset.mem_erase.mp hx).1
    obtain ⟨t, ht0, htx⟩ := normDir_scale hne
    have hx_eq : x = x₀ + t • normDir (x - x₀) := eq_add_of_sub_eq' htx
    have h1 : Q₁.eval (x₀ + t • normDir (x - x₀)) = 0 := hx_eq ▸ hQ₁ x (Finset.mem_erase.mp hx).2
    have h2 : Q₂.eval (x₀ + t • normDir (x - x₀)) = 0 := hx_eq ▸ hQ₂ x (Finset.mem_erase.mp hx).2
    rw [Q₁.eval_add, hQ₁x₀, zero_add, Q₁.quadPart_smul] at h1
    rw [Q₂.eval_add, hQ₂x₀, zero_add, Q₂.quadPart_smul] at h2
    have hL1 : ∑ i : Fin 3, Q₁.grad x₀ i * (t • normDir (x - x₀)) i = t * Q₁.gradLin x₀ (normDir (x - x₀)) := by
      simp only [QuadForm.gradLin, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _; ring
    have hL2 : ∑ i : Fin 3, Q₂.grad x₀ i * (t • normDir (x - x₀)) i = t * Q₂.gradLin x₀ (normDir (x - x₀)) := by
      simp only [QuadForm.gradLin, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _; ring
    rw [hL1] at h1; rw [hL2] at h2
    have heq1 : Q₁.gradLin x₀ (normDir (x - x₀)) + t * Q₁.quadPart (normDir (x - x₀)) = 0 :=
      (mul_eq_zero.mp (show t * _ = 0 by linear_combination h1)).resolve_left ht0
    have heq2 : Q₂.gradLin x₀ (normDir (x - x₀)) + t * Q₂.quadPart (normDir (x - x₀)) = 0 :=
      (mul_eq_zero.mp (show t * _ = 0 by linear_combination h2)).resolve_left ht0
    refine Finset.mem_filter.mpr ⟨normDir_mem hne, ?_⟩
    have hC0 : t * C (normDir (x - x₀)) = 0 := by
      simp only [C]; linear_combination Q₂.gradLin x₀ (normDir (x - x₀)) * heq1 - Q₁.gradLin x₀ (normDir (x - x₀)) * heq2
    exact (mul_eq_zero.mp hC0).resolve_left ht0
  have hpart : (S_set.erase x₀).card =
      ∑ d ∈ Z_C, ((S_set.erase x₀).filter fun x => normDir (x - x₀) = d).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext x; simp only [Finset.mem_biUnion, Finset.mem_filter]
      constructor
      · intro hx; exact ⟨normDir (x - x₀), hmaps_ZC x hx, hx, rfl⟩
      · rintro ⟨_, _, hx, _⟩; exact hx
    · intro d₁ _ d₂ _ hne
      dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro x h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hsum_le : ∑ d ∈ Z_C, ((S_set.erase x₀).filter fun x => normDir (x - x₀) = d).card ≤
      Z_C.card + (Q₁.tangentDirs x₀).card * (p - 2) := by
    calc ∑ d ∈ Z_C, ((S_set.erase x₀).filter fun x => normDir (x - x₀) = d).card
        ≤ ∑ d ∈ Z_C, (if d ∈ Q₁.tangentDirs x₀ then p - 1 else 1) := by
          apply Finset.sum_le_sum; intro d hd
          exact card_dir_fiber_le Q₁ x₀ hQ₁x₀ S_set hQ₁ d (Finset.mem_filter.mp hd).1
      _ = ∑ d ∈ Z_C, (1 + if d ∈ Q₁.tangentDirs x₀ then p - 2 else 0) := by
          apply Finset.sum_congr rfl; intro d _; split_ifs <;> omega
      _ = Z_C.card + ∑ d ∈ Z_C, (if d ∈ Q₁.tangentDirs x₀ then p - 2 else 0) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
      _ = Z_C.card + (Z_C ∩ Q₁.tangentDirs x₀).card * (p - 2) := by
          rw [Finset.sum_ite_mem, Finset.sum_const, smul_eq_mul]
      _ ≤ Z_C.card + (Q₁.tangentDirs x₀).card * (p - 2) := by
          gcongr; exact Finset.inter_subset_right
  have hT_le2 : (Q₁.tangentDirs x₀).card ≤ 2 := card_tangentDirs_le_two hp3 Q₁ hrk hQ₁x₀ hg1
  have hcard_er : (S_set.erase x₀).card + 1 = S_set.card := by
    rw [Finset.card_erase_of_mem hx₀]; omega
  have h2mul : (Q₁.tangentDirs x₀).card * (p - 2) ≤ 2 * (p - 2) := Nat.mul_le_mul_right _ hT_le2
  omega

/-! ### Part 6: Radial `(p + 1)`-Plane Bound (`|S_set| ≤ 3 * p - 2`) -/

/-- **`Reserve143` Radial `(p + 1)`-Plane Bound:** If `p ≥ 3`, `Q : QuadForm p` has `homogRank Q ≥ 3`,
`S_set ⊆ Z(Q) \ {0}`, and no 2 or 3 distinct points of `S_set` affinely span `0`,
then **`S_set.card ≤ 3 * p - 2`** (at `p = 11`, **`|S_set| ≤ 31`**, so `|Y| ≥ 71 > 2 * 31`). -/
theorem card_supp_radial_planes_le (hp3 : 3 ≤ p) (Q : QuadForm p) (hrk : 3 ≤ Q.homogRank)
    {S_set : Finset (Fin 3 → ZMod p)}
    (hQ : ∀ x ∈ S_set, Q.eval x = 0)
    (h0 : (0 : Fin 3 → ZMod p) ∉ S_set)
    (hno2 : ∀ x ∈ S_set, ∀ y ∈ S_set, x ≠ y →
      ¬ ∃ c₁ c₂ : ZMod p, c₁ + c₂ = 1 ∧ c₁ • x + c₂ • y = 0)
    (hno3 : ∀ x ∈ S_set, ∀ y ∈ S_set, ∀ z ∈ S_set, x ≠ y → x ≠ z → y ≠ z →
      ¬ ∃ c₁ c₂ c₃ : ZMod p, c₁ + c₂ + c₃ = 1 ∧ c₁ • x + c₂ • y + c₃ • z = 0) :
    S_set.card ≤ 3 * p - 2 := by
  by_cases hcard2 : S_set.card < 2
  · omega
  push Not at hcard2
  obtain ⟨x₀, hx₀, hg0⟩ := exists_smooth_point_of_card_ge_two hp3 Q hrk hQ hcard2
  have hQx₀ : Q.eval x₀ = 0 := hQ x₀ hx₀
  have hx₀_ne : x₀ ≠ 0 := fun h => h0 (h ▸ hx₀)
  have ⟨k₁, hk₁⟩ : ∃ k : Fin 3, x₀ k ≠ 0 := by
    by_contra h; push Not at h; exact hx₀_ne (funext h)
  let i₂ : Fin 3 := if k₁ = 0 then 1 else 0
  let i₃ : Fin 3 := if k₁ = 2 then 1 else 2
  have hk12 : k₁ ≠ i₂ := by dsimp only [i₂]; fin_cases k₁ <;> decide
  have hk13 : k₁ ≠ i₃ := by dsimp only [i₃]; fin_cases k₁ <;> decide
  have h23 : i₂ ≠ i₃ := by dsimp only [i₂, i₃]; fin_cases k₁ <;> decide
  let v₂ : Fin 3 → ZMod p := Pi.single i₂ 1
  let v₃ : Fin 3 → ZMod p := Pi.single i₃ 1
  let π (y : Fin 3 → ZMod p) : ZMod p × ZMod p :=
    (y i₂ - (y k₁ * (x₀ k₁)⁻¹) * x₀ i₂, y i₃ - (y k₁ * (x₀ k₁)⁻¹) * x₀ i₃)
  have hπ_decomp : ∀ y : Fin 3 → ZMod p,
      y = (y k₁ * (x₀ k₁)⁻¹) • x₀ + (π y).1 • v₂ + (π y).2 • v₃ := by
    intro y; funext i
    have hcases : i = k₁ ∨ i = i₂ ∨ i = i₃ := by
      dsimp only [i₂, i₃]; fin_cases k₁ <;> fin_cases i <;> decide
    rcases hcases with rfl | rfl | rfl
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, v₂, v₃,
        Pi.single_eq_of_ne hk12, Pi.single_eq_of_ne hk13, mul_zero, add_zero]
      rw [mul_assoc, inv_mul_cancel₀ hk₁, mul_one]
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, v₂, v₃, π,
        Pi.single_eq_same, Pi.single_eq_of_ne h23, mul_one, mul_zero, add_zero]; ring
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, v₂, v₃, π,
        Pi.single_eq_same, Pi.single_eq_of_ne h23.symm, mul_one, mul_zero, add_zero]; ring
  have hπ_sub_x₀ : ∀ y : Fin 3 → ZMod p, π (y - x₀) = π y := by
    intro y; ext
    · simp only [π, Pi.sub_apply]; field_simp [hk₁]; ring
    · simp only [π, Pi.sub_apply]; field_simp [hk₁]; ring
  have hπ_smul : ∀ (c : ZMod p) (y : Fin 3 → ZMod p), π (c • y) = (c * (π y).1, c * (π y).2) := by
    intro c y; ext <;> (simp only [π, Pi.smul_apply, smul_eq_mul]; ring)
  have hπ_ne : ∀ y ∈ S_set.erase x₀, π y ≠ (0, 0) := by
    intro y hy h0'
    have hyS : y ∈ S_set := (Finset.mem_erase.mp hy).2
    have hne : y ≠ x₀ := (Finset.mem_erase.mp hy).1
    have hdecomp := hπ_decomp y
    rw [h0'] at hdecomp
    simp only [zero_smul, add_zero] at hdecomp
    set t := y k₁ * (x₀ k₁)⁻¹
    have ht1 : t ≠ 1 := by
      intro ht; rw [ht, one_smul] at hdecomp; exact hne hdecomp
    apply hno2 x₀ hx₀ y hyS hne.symm
    refine ⟨t * (t - 1)⁻¹, -(t - 1)⁻¹, ?_, ?_⟩
    · have ht' : t - 1 ≠ 0 := sub_ne_zero.mpr ht1
      field_simp [ht']; ring
    · have ht' : t - 1 ≠ 0 := sub_ne_zero.mpr ht1
      conv_lhs => rw [hdecomp]
      funext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, t]
      field_simp [ht']; ring
  have hsame_dir : ∀ y₁ ∈ S_set.erase x₀, ∀ y₂ ∈ S_set.erase x₀,
      normDir2 (π y₁) = normDir2 (π y₂) → normDir (y₁ - x₀) = normDir (y₂ - x₀) := by
    intro y₁ hy₁ y₂ hy₂ hplane
    by_cases heq : y₁ = y₂
    · rw [heq]
    have hne2 : y₂ - x₀ ≠ 0 := sub_ne_zero.mpr (Finset.mem_erase.mp hy₂).1
    obtain ⟨t₁, ht1, ht1_eq⟩ := normDir2_scale (hπ_ne y₁ hy₁)
    obtain ⟨t₂, ht2, ht2_eq⟩ := normDir2_scale (hπ_ne y₂ hy₂)
    rw [hplane] at ht1_eq
    let w := normDir2 (π y₂)
    let u_w : Fin 3 → ZMod p := w.1 • v₂ + w.2 • v₃
    let α₁ : ZMod p := (y₁ - x₀) k₁ * (x₀ k₁)⁻¹
    let α₂ : ZMod p := (y₂ - x₀) k₁ * (x₀ k₁)⁻¹
    have hd1 : y₁ - x₀ = α₁ • x₀ + t₁ • u_w := by
      have h := hπ_decomp (y₁ - x₀)
      rw [hπ_sub_x₀, ht1_eq] at h
      funext i; have hi := congrFun h i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, u_w, α₁, w] at hi ⊢
      linear_combination hi
    have hd2 : y₂ - x₀ = α₂ • x₀ + t₂ • u_w := by
      have h := hπ_decomp (y₂ - x₀)
      rw [hπ_sub_x₀, ht2_eq] at h
      funext i; have hi := congrFun h i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, u_w, α₂, w] at hi ⊢
      linear_combination hi
    have hdet : α₁ * t₂ - α₂ * t₁ = 0 := by
      by_contra hdet_ne
      apply hno3 x₀ hx₀ y₁ (Finset.mem_erase.mp hy₁).2 y₂ (Finset.mem_erase.mp hy₂).2
        (Finset.mem_erase.mp hy₁).1.symm (Finset.mem_erase.mp hy₂).1.symm heq
      let a : ZMod p := -t₂ * (α₁ * t₂ - α₂ * t₁)⁻¹
      let b : ZMod p := t₁ * (α₁ * t₂ - α₂ * t₁)⁻¹
      refine ⟨1 - a - b, a, b, by ring, ?_⟩
      have hrew : (1 - a - b) • x₀ + a • y₁ + b • y₂ = x₀ + a • (y₁ - x₀) + b • (y₂ - x₀) := by
        funext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [hrew, hd1, hd2]
      have hinv : (α₁ * t₂ - α₂ * t₁) * (α₁ * t₂ - α₂ * t₁)⁻¹ = 1 := mul_inv_cancel₀ hdet_ne
      funext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, a, b]
      linear_combination -x₀ i * hinv
    have hprop : y₁ - x₀ = (t₁ * t₂⁻¹) • (y₂ - x₀) := by
      rw [hd1, hd2]
      funext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      field_simp [ht2]; linear_combination (x₀ i) * hdet
    rw [hprop, normDir_smul (mul_ne_zero ht1 (inv_ne_zero ht2)) hne2]
  let D : Finset (Fin 3 → ZMod p) := (S_set.erase x₀).image fun y => normDir (y - x₀)
  have hD_le : D.card ≤ p + 1 := by
    have hinj : Set.InjOn (fun d => normDir2 (π d)) (D : Set (Fin 3 → ZMod p)) := by
      intro d₁ hd1 d₂ hd2 heq
      rcases Finset.mem_image.mp hd1 with ⟨y₁, hy₁, rfl⟩
      rcases Finset.mem_image.mp hd2 with ⟨y₂, hy₂, rfl⟩
      have hne1 : y₁ - x₀ ≠ 0 := sub_ne_zero.mpr (Finset.mem_erase.mp hy₁).1
      have hne2 : y₂ - x₀ ≠ 0 := sub_ne_zero.mpr (Finset.mem_erase.mp hy₂).1
      obtain ⟨s₁, hs1, hseq1⟩ := normDir_scale hne1
      obtain ⟨s₂, hs2, hseq2⟩ := normDir_scale hne2
      have hπ1 : normDir2 (π (normDir (y₁ - x₀))) = normDir2 (π y₁) := by
        have h1 : π (y₁ - x₀) = (s₁ * (π (normDir (y₁ - x₀))).1, s₁ * (π (normDir (y₁ - x₀))).2) := by
          conv_lhs => rw [hseq1]
          exact hπ_smul s₁ _
        rw [← hπ_sub_x₀ y₁, h1]
        have hnz : π (normDir (y₁ - x₀)) ≠ 0 := by
          intro h0'; simp only [h0', Prod.fst_zero, Prod.snd_zero, mul_zero] at h1
          exact hπ_ne y₁ hy₁ (by rw [← hπ_sub_x₀, h1])
        exact (normDir2_smul hs1 hnz).symm
      have hπ2 : normDir2 (π (normDir (y₂ - x₀))) = normDir2 (π y₂) := by
        have h2 : π (y₂ - x₀) = (s₂ * (π (normDir (y₂ - x₀))).1, s₂ * (π (normDir (y₂ - x₀))).2) := by
          conv_lhs => rw [hseq2]
          exact hπ_smul s₂ _
        rw [← hπ_sub_x₀ y₂, h2]
        have hnz : π (normDir (y₂ - x₀)) ≠ 0 := by
          intro h0'; simp only [h0', Prod.fst_zero, Prod.snd_zero, mul_zero] at h2
          exact hπ_ne y₂ hy₂ (by rw [← hπ_sub_x₀, h2])
        exact (normDir2_smul hs2 hnz).symm
      dsimp only at heq; rw [hπ1, hπ2] at heq
      exact hsame_dir y₁ hy₁ y₂ hy₂ heq
    have hsub : D.image (fun d => normDir2 (π d)) ⊆ projDirs2 p := by
      intro w hw
      rcases Finset.mem_image.mp hw with ⟨d, hd, rfl⟩
      rcases Finset.mem_image.mp hd with ⟨y, hy, rfl⟩
      have hne : y - x₀ ≠ 0 := sub_ne_zero.mpr (Finset.mem_erase.mp hy).1
      obtain ⟨s, _, hseq⟩ := normDir_scale hne
      have hnz : π (normDir (y - x₀)) ≠ 0 := by
        intro h0'
        have h1 : π (y - x₀) = (s * (π (normDir (y - x₀))).1, s * (π (normDir (y - x₀))).2) := by
          conv_lhs => rw [hseq]
          exact hπ_smul s _
        simp only [h0', Prod.fst_zero, Prod.snd_zero, mul_zero] at h1
        exact hπ_ne y hy (by rw [← hπ_sub_x₀, h1])
      exact normDir2_mem hnz
    calc D.card
        = (D.image fun d => normDir2 (π d)).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (projDirs2 p).card := Finset.card_le_card hsub
      _ = p + 1 := card_projDirs2
  have hpart : (S_set.erase x₀).card =
      ∑ d ∈ D, ((S_set.erase x₀).filter fun x => normDir (x - x₀) = d).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext x; simp only [Finset.mem_biUnion, Finset.mem_filter]
      constructor
      · intro hx; exact ⟨normDir (x - x₀), Finset.mem_image.mpr ⟨x, hx, rfl⟩, hx, rfl⟩
      · rintro ⟨_, _, hx, _⟩; exact hx
    · intro d₁ _ d₂ _ hne
      dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro x h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hsum_le : ∑ d ∈ D, ((S_set.erase x₀).filter fun x => normDir (x - x₀) = d).card ≤
      D.card + (Q.tangentDirs x₀).card * (p - 2) := by
    calc ∑ d ∈ D, ((S_set.erase x₀).filter fun x => normDir (x - x₀) = d).card
        ≤ ∑ d ∈ D, (if d ∈ Q.tangentDirs x₀ then p - 1 else 1) := by
          apply Finset.sum_le_sum; intro d hd
          rcases Finset.mem_image.mp hd with ⟨y, hy, rfl⟩
          exact card_dir_fiber_le Q x₀ hQx₀ S_set hQ _ (normDir_mem (sub_ne_zero.mpr (Finset.mem_erase.mp hy).1))
      _ = ∑ d ∈ D, (1 + if d ∈ Q.tangentDirs x₀ then p - 2 else 0) := by
          apply Finset.sum_congr rfl; intro d _; split_ifs <;> omega
      _ = D.card + ∑ d ∈ D, (if d ∈ Q.tangentDirs x₀ then p - 2 else 0) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
      _ = D.card + (D ∩ Q.tangentDirs x₀).card * (p - 2) := by
          rw [Finset.sum_ite_mem, Finset.sum_const, smul_eq_mul]
      _ ≤ D.card + (Q.tangentDirs x₀).card * (p - 2) := by
          gcongr; exact Finset.inter_subset_right
  have hT_le2 : (Q.tangentDirs x₀).card ≤ 2 := card_tangentDirs_le_two hp3 Q hrk hQx₀ hg0
  have hcard_er : (S_set.erase x₀).card + 1 = S_set.card := by
    rw [Finset.card_erase_of_mem hx₀]; omega
  have h2mul : (Q.tangentDirs x₀).card * (p - 2) ≤ 2 * (p - 2) := Nat.mul_le_mul_right _ hT_le2
  omega

end SmoothPointAndBounds

end DavenportC53
