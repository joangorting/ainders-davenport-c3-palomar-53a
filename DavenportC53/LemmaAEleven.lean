/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.
Lemma A over `𝔽_11` (`lemmaA_eleven_mult_free_le_111`):
Every multiplicity-free subset `R` of a quadric `Q(x) = 0` in `𝔽_11^3` with `Q(0) = 1`
and `homogRank Q ≥ 3` that has no nonempty zero-sum subset of size `≤ 11` satisfies `|R| ≤ 111`.
-/
module

public import DavenportC53.QuadricGeometry
public import DavenportC53.LemmaAElevenCert
public import Mathlib.Combinatorics.Additive.CauchyDavenport

@[expose] public section

namespace DavenportC53

open scoped Pointwise

local instance instFactPrimeElevenA : Fact (Nat.Prime 11) := ⟨by decide⟩

/-! ### Part 1: Soundness of `tripleExcessCheck11` -/

/-- Diagonal quadratic form `1 + b·x + ∑ d_i x_i²` over `ZMod 11`. -/
def diagQuad11 (d b : Fin 3 → ZMod 11) : QuadForm 11 where
  q0 := 1
  b := b
  A := fun i j => if i = j then d i else 0
  symm := fun i j => by split_ifs with h1 h2 <;> simp_all

lemma diagQuad11_eval (d b x : Fin 3 → ZMod 11) :
    (diagQuad11 d b).eval x =
      1 + b 0 * x 0 + b 1 * x 1 + b 2 * x 2 +
      d 0 * x 0 * x 0 + d 1 * x 1 * x 1 + d 2 * x 2 * x 2 := by
  unfold QuadForm.eval diagQuad11
  simp only [Fin.sum_univ_three, ↓reduceIte]
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  simp only [h01, h02, h12, h01.symm, h02.symm, h12.symm, ↓reduceIte, zero_mul, add_zero, zero_add]
  ring

/-- Abstract parametric 3-sum double-counting lemma. -/
theorem card_le_111_of_double_count_3sum
    (Zf R : Finset (Fin 3 → ZMod 11)) (hR_sub : R ⊆ Zf) (C : ℕ)
    (hno3 : ∀ x ∈ R, ∀ y ∈ R, ∀ z ∈ R, x ≠ y → x ≠ z → y ≠ z → x + y + z ≠ 0)
    (T : (Fin 3 → ZMod 11) → Finset (Fin 3 → ZMod 11))
    (hT_def : ∀ x : Fin 3 → ZMod 11, T x =
      Zf.filter fun y => y ≠ x ∧ -(x + y) ∈ Zf ∧ -(x + y) ≠ x ∧ -(x + y) ≠ y)
    (hlt : 3 * (C * (Zf.card - 112) + ∑ x ∈ Zf, ((T x).card - C)) < ∑ x ∈ Zf, (T x).card) :
    R.card ≤ 111 := by
  by_contra hgt; push Not at hgt
  set K : Finset (Fin 3 → ZMod 11) := Zf \ R
  have hK_card : K.card ≤ Zf.card - 112 := by
    have hsd := Finset.card_sdiff_add_card_eq_card hR_sub
    change K.card + R.card = Zf.card at hsd
    omega
  let Pairs : Finset ((Fin 3 → ZMod 11) × (Fin 3 → ZMod 11)) :=
    (Zf ×ˢ Zf).filter fun pq => pq.2 ∈ T pq.1
  have hPairs_card : Pairs.card = ∑ x ∈ Zf, (T x).card := by
    have hpart : Pairs = Zf.biUnion fun x => (T x).image fun y => (x, y) := by
      ext ⟨x, y⟩; simp only [Pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion,
        Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hx, _⟩, hyT⟩; exact ⟨x, hx, y, hyT, rfl, rfl⟩
      · rintro ⟨x', hx', y', hyT, rfl, rfl⟩
        have hyZf : y' ∈ Zf := by rw [hT_def] at hyT; exact (Finset.mem_filter.mp hyT).1
        exact ⟨⟨hx', hyZf⟩, hyT⟩
    rw [hpart, Finset.card_biUnion]
    · apply Finset.sum_congr rfl; intro x _
      exact Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)
    · intro x₁ _ x₂ _ hne
      dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      rintro ⟨a, b⟩ h1 h2
      rcases Finset.mem_image.mp h1 with ⟨_, _, h1'⟩
      rcases Finset.mem_image.mp h2 with ⟨_, _, h2'⟩
      exact hne ((Prod.mk.inj h1').1.trans (Prod.mk.inj h2').1.symm)
  let P1 := Pairs.filter fun pq => pq.1 ∈ K
  let P2 := Pairs.filter fun pq => pq.2 ∈ K
  let P3 := Pairs.filter fun pq => -(pq.1 + pq.2) ∈ K
  have hPairs_sub : Pairs ⊆ P1 ∪ P2 ∪ P3 := by
    intro ⟨x, y⟩ hxy
    have hmem := Finset.mem_filter.mp hxy
    have hxZf : x ∈ Zf := (Finset.mem_product.mp hmem.1).1
    have hyT := hmem.2; rw [hT_def] at hyT
    have hT := Finset.mem_filter.mp hyT
    have hyZf : y ∈ Zf := hT.1
    have hzZf : -(x + y) ∈ Zf := hT.2.2.1
    by_cases hxK : x ∈ K
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hxy, hxK⟩))
    · by_cases hyK : y ∈ K
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hxy, hyK⟩))
      · by_cases hzK : -(x + y) ∈ K
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hxy, hzK⟩)
        · exfalso
          have hxR : x ∈ R := by by_contra h; exact hxK (Finset.mem_sdiff.mpr ⟨hxZf, h⟩)
          have hyR : y ∈ R := by by_contra h; exact hyK (Finset.mem_sdiff.mpr ⟨hyZf, h⟩)
          have hzR : -(x + y) ∈ R := by by_contra h; exact hzK (Finset.mem_sdiff.mpr ⟨hzZf, h⟩)
          exact hno3 x hxR y hyR (-(x + y)) hzR hT.2.1.symm hT.2.2.2.1.symm hT.2.2.2.2.symm (by abel)
  have hP1_card : P1.card = ∑ x ∈ K, (T x).card := by
    have hpart : P1 = K.biUnion fun x => (T x).image fun y => (x, y) := by
      ext ⟨x, y⟩; simp only [P1, Pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion,
        Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨⟨_, _⟩, hyT⟩, hxK⟩; exact ⟨x, hxK, y, hyT, rfl, rfl⟩
      · rintro ⟨x', hx', y', hyT, rfl, rfl⟩
        have hyZf : y' ∈ Zf := by rw [hT_def] at hyT; exact (Finset.mem_filter.mp hyT).1
        exact ⟨⟨⟨(Finset.mem_sdiff.mp hx').1, hyZf⟩, hyT⟩, hx'⟩
    rw [hpart, Finset.card_biUnion]
    · apply Finset.sum_congr rfl; intro x _
      exact Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)
    · intro x₁ _ x₂ _ hne
      dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      rintro ⟨a, b⟩ h1 h2
      rcases Finset.mem_image.mp h1 with ⟨_, _, h1'⟩
      rcases Finset.mem_image.mp h2 with ⟨_, _, h2'⟩
      exact hne ((Prod.mk.inj h1').1.trans (Prod.mk.inj h2').1.symm)
  have hP2_le : P2.card ≤ P1.card := by
    have hsub : P2.image Prod.swap ⊆ P1 := by
      intro pq hpq
      rcases Finset.mem_image.mp hpq with ⟨⟨x, y⟩, hxy, rfl⟩
      have hmem := Finset.mem_filter.mp hxy
      have hP := Finset.mem_filter.mp hmem.1
      have hyT := hP.2; rw [hT_def] at hyT
      have hT := Finset.mem_filter.mp hyT
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨(Finset.mem_product.mp hP.1).2, (Finset.mem_product.mp hP.1).1⟩, ?_⟩, hmem.2⟩
      dsimp only [Prod.swap]; rw [hT_def]; simp only [Finset.mem_filter, add_comm y x]
      exact ⟨(Finset.mem_product.mp hP.1).1, hT.2.1.symm, hT.2.2.1, hT.2.2.2.2, hT.2.2.2.1⟩
    calc P2.card = (P2.image Prod.swap).card :=
          (Finset.card_image_of_injective _ Prod.swap_injective).symm
      _ ≤ P1.card := Finset.card_le_card hsub
  have hP3_le : P3.card ≤ P1.card := by
    let f3 : (Fin 3 → ZMod 11) × (Fin 3 → ZMod 11) → (Fin 3 → ZMod 11) × (Fin 3 → ZMod 11) :=
      fun pq => (-(pq.1 + pq.2), pq.2)
    have hf3_inj : Function.Injective f3 := by
      rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ h
      have hy : y₁ = y₂ := (Prod.mk.inj h).2
      have hx : -(x₁ + y₁) = -(x₂ + y₂) := (Prod.mk.inj h).1
      subst hy
      exact Prod.ext (add_right_cancel (neg_injective hx)) rfl
    have hsub : P3.image f3 ⊆ P1 := by
      intro pq hpq
      rcases Finset.mem_image.mp hpq with ⟨⟨x, y⟩, hxy, rfl⟩
      have hmem := Finset.mem_filter.mp hxy
      have hP := Finset.mem_filter.mp hmem.1
      have hyT := hP.2; rw [hT_def] at hyT
      have hT := Finset.mem_filter.mp hyT
      have hneg : -(-(x + y) + y) = x := by abel
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨hT.2.2.1, (Finset.mem_product.mp hP.1).2⟩, ?_⟩, hmem.2⟩
      dsimp only [f3]; rw [hT_def]; simp only [Finset.mem_filter, hneg]
      exact ⟨(Finset.mem_product.mp hP.1).2, hT.2.2.2.2.symm,
        (Finset.mem_product.mp hP.1).1, hT.2.2.2.1.symm, hT.2.1.symm⟩
    calc P3.card = (P3.image f3).card := (Finset.card_image_of_injective _ hf3_inj).symm
      _ ≤ P1.card := Finset.card_le_card hsub
  have hK_sum_le : ∑ x ∈ K, (T x).card ≤ C * (Zf.card - 112) + ∑ x ∈ Zf, ((T x).card - C) := by
    have h1 : ∑ x ∈ K, (T x).card ≤ ∑ x ∈ K, (C + ((T x).card - C)) :=
      Finset.sum_le_sum fun x _ => by omega
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_comm] at h1
    have h2 : ∑ x ∈ K, ((T x).card - C) ≤ ∑ x ∈ Zf, ((T x).card - C) :=
      Finset.sum_le_sum_of_subset Finset.sdiff_subset
    have h3 : C * K.card ≤ C * (Zf.card - 112) := Nat.mul_le_mul_left C hK_card
    omega
  have hPairs_le : Pairs.card ≤ P1.card + P2.card + P3.card :=
    (Finset.card_le_card hPairs_sub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  omega

lemma evalDiag11Nat_eq_zero_iff (d0 d1 d2 b0 b1 b2 x0 x1 x2 : ℕ) :
    evalDiag11Nat d0 d1 d2 b0 b1 b2 x0 x1 x2 = 0 ↔
      (diagQuad11 ![(d0 : ZMod 11), d1, d2] ![(b0 : ZMod 11), b1, b2]).eval
        ![(x0 : ZMod 11), x1, x2] = 0 := by
  rw [diagQuad11_eval]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, evalDiag11Nat]
  have hcast :
      (1 + (b0 : ZMod 11) * x0 + b1 * x1 + b2 * x2 +
        d0 * x0 * x0 + d1 * x1 * x1 + d2 * x2 * x2 : ZMod 11) =
      ((1 + b0 * x0 + b1 * x1 + b2 * x2 + d0 * x0 * x0 + d1 * x1 * x1 + d2 * x2 * x2 : ℕ) : ZMod 11) := by
    push_cast; ring
  rw [hcast, ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero]

lemma nat11_neg_add (a b : ℕ) (ha : a < 11) (hb : b < 11) :
    (((22 - a - b) % 11 : ℕ) : ZMod 11) = -((a : ZMod 11) + (b : ZMod 11)) := by
  have h1 : (22 - a - b) + a + b = 22 := by omega
  rw [ZMod.natCast_mod]
  have h3 : (((22 - a - b) + a + b : ℕ) : ZMod 11) = ((22 : ℕ) : ZMod 11) := congrArg Nat.cast h1
  push_cast at h3
  have h22 : (22 : ZMod 11) = 0 := by decide
  rw [h22] at h3
  linear_combination h3

lemma sum11_eq_sum_zmod11 (f : ZMod 11 → ℕ) :
    sum11 (fun n => f (n : ZMod 11)) = ∑ x : ZMod 11, f x := by
  unfold sum11
  change _ = ∑ x : Fin 11, f (x.val : ZMod 11)
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc,
    Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc,
    Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_one]
  rfl

lemma sum11_eq_sum_nat (f : ℕ → ℕ) :
    sum11 f = ∑ x : ZMod 11, f x.val := by
  have h := sum11_eq_sum_zmod11 (fun x : ZMod 11 => f x.val)
  rw [← h]
  unfold sum11
  simp only [ZMod.val_natCast_of_lt (by decide : 0 < 11),
    ZMod.val_natCast_of_lt (by decide : 1 < 11),
    ZMod.val_natCast_of_lt (by decide : 2 < 11),
    ZMod.val_natCast_of_lt (by decide : 3 < 11),
    ZMod.val_natCast_of_lt (by decide : 4 < 11),
    ZMod.val_natCast_of_lt (by decide : 5 < 11),
    ZMod.val_natCast_of_lt (by decide : 6 < 11),
    ZMod.val_natCast_of_lt (by decide : 7 < 11),
    ZMod.val_natCast_of_lt (by decide : 8 < 11),
    ZMod.val_natCast_of_lt (by decide : 9 < 11),
    ZMod.val_natCast_of_lt (by decide : 10 < 11)]

lemma sum11Pair_eq (f : ℕ → ℕ) (g : ℕ → ℕ) :
    sum11Pair (fun n => (f n, g n)) = (sum11 f, sum11 g) := rfl

lemma foldl_add_list {α : Type*} (l : List α) (f : α → ℕ) (init : ℕ) :
    l.foldl (fun acc x => acc + f x) init = init + (l.map f).sum := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih => simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]; omega

lemma foldl_pair_list {α : Type*} (l : List α) (f g : α → ℕ) (init : ℕ × ℕ) :
    l.foldl (fun (acc : ℕ × ℕ) x => (acc.1 + f x, acc.2 + g x)) init =
      (init.1 + (l.map f).sum, init.2 + (l.map g).sum) := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih => simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, Prod.mk.injEq]; omega

lemma sum_filter_list (l : List ℕ) (P : ℕ → Bool) (f : ℕ → ℕ) :
    ((l.filter P).map f).sum = (l.map fun n => if P n then f n else 0).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp only [List.filter_cons, List.map_cons]; split_ifs <;> simp [ih]

lemma sum_filter_range11 (P : ℕ → Bool) (f : ℕ → ℕ) :
    (((List.range 11).filter P).map f).sum = ∑ x : ZMod 11, if P x.val then f x.val else 0 := by
  rw [sum_filter_list, ← sum11_eq_sum_nat (fun n => if P n then f n else 0)]
  have hr : List.range 11 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] := rfl
  rw [hr]; unfold sum11; simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  omega

lemma sum_fin3_zmod11 (F : (Fin 3 → ZMod 11) → ℕ) :
    (∑ x : Fin 3 → ZMod 11, F x) =
      ∑ x0 : ZMod 11, ∑ x1 : ZMod 11, ∑ x2 : ZMod 11, F ![x0, x1, x2] := by
  let e : (ZMod 11 × ZMod 11 × ZMod 11) ≃ (Fin 3 → ZMod 11) :=
    { toFun := fun t => ![t.1, t.2.1, t.2.2]
      invFun := fun x => (x 0, x 1, x 2)
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun x => by funext i; match i with | 0 => rfl | 1 => rfl | 2 => rfl }
  rw [← Equiv.sum_comp e F]
  simp only [e, Equiv.coe_fn_mk, Fintype.sum_prod_type]

/-- **Soundness of `tripleExcessCheck11`:** -/
theorem card_le_111_of_tripleExcessCheck11 (d0 d1 d2 b0 b1 b2 C : ℕ)
    (hcert : tripleExcessCheck11 d0 d1 d2 b0 b1 b2 C = true)
    (R : Finset (Fin 3 → ZMod 11))
    (hRQ : ∀ x ∈ R, (diagQuad11 ![(d0 : ZMod 11), d1, d2] ![(b0 : ZMod 11), b1, b2]).eval x = 0)
    (hno3 : ∀ x ∈ R, ∀ y ∈ R, ∀ z ∈ R, x ≠ y → x ≠ z → y ≠ z → x + y + z ≠ 0) :
    R.card ≤ 111 := by
  let Q := diagQuad11 ![(d0 : ZMod 11), d1, d2] ![(b0 : ZMod 11), b1, b2]
  let Zf : Finset (Fin 3 → ZMod 11) := Finset.univ.filter fun x => Q.eval x = 0
  have hR_sub : R ⊆ Zf := fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hRQ x hx⟩
  have hmem_Zf : ∀ x0 x1 x2 : ZMod 11,
      (![x0, x1, x2] : Fin 3 → ZMod 11) ∈ Zf ↔
        evalDiag11Nat d0 d1 d2 b0 b1 b2 x0.val x1.val x2.val = 0 := by
    intro x0 x1 x2
    simp only [Zf, Finset.mem_filter, Finset.mem_univ, true_and, evalDiag11Nat_eq_zero_iff,
      ZMod.natCast_zmod_val, Q]
  have hcount : countZeros11 d0 d1 d2 b0 b1 b2 = Zf.card := by
    unfold countZeros11 zerosX2
    rw [sum11_eq_sum_nat]
    have hinner : ∀ x0 : ZMod 11,
        (sum11 fun x1 => ((List.range 11).filter fun x2 => evalDiag11Nat d0 d1 d2 b0 b1 b2 x0.val x1 x2 == 0).length) =
        ∑ x1 : ZMod 11, ∑ x2 : ZMod 11, if (![x0, x1, x2] : Fin 3 → ZMod 11) ∈ Zf then 1 else 0 := by
      intro x0
      rw [sum11_eq_sum_nat]
      apply Finset.sum_congr rfl; intro x1 _
      have hlen : ((List.range 11).filter fun x2 => evalDiag11Nat d0 d1 d2 b0 b1 b2 x0.val x1.val x2 == 0).length =
          (((List.range 11).filter fun x2 => evalDiag11Nat d0 d1 d2 b0 b1 b2 x0.val x1.val x2 == 0).map fun _ => 1).sum := by
        simp
      rw [hlen, sum_filter_range11]
      apply Finset.sum_congr rfl; intro x2 _
      simp only [beq_iff_eq, hmem_Zf]
    have hcard : Zf.card = ∑ x : Fin 3 → ZMod 11, if x ∈ Zf then 1 else 0 := by simp
    rw [hcard, sum_fin3_zmod11]
    apply Finset.sum_congr rfl; intro x0 _
    exact hinner x0
  unfold tripleExcessCheck11 at hcert
  dsimp only at hcert
  split_ifs at hcert with hsmall
  · exact (Finset.card_le_card hR_sub).trans (by rw [← hcount]; exact hsmall)
  · let T (x : Fin 3 → ZMod 11) : Finset (Fin 3 → ZMod 11) :=
      Zf.filter fun y => y ≠ x ∧ -(x + y) ∈ Zf ∧ -(x + y) ≠ x ∧ -(x + y) ≠ y
    have hdeg_eq : ∀ x0 x1 x2 : ZMod 11,
        deg3Fast11 d0 d1 d2 b0 b1 b2 x0.val x1.val x2.val = (T ![x0, x1, x2]).card := by
      intro x0 x1 x2
      unfold deg3Fast11 zerosX2
      have hTcard : (T ![x0, x1, x2]).card =
          ∑ y : Fin 3 → ZMod 11, if y ∈ T ![x0, x1, x2] then 1 else 0 := by simp
      rw [hTcard, sum_fin3_zmod11, sum11_eq_sum_nat]
      apply Finset.sum_congr rfl; intro y0 _
      rw [sum11_eq_sum_nat]
      apply Finset.sum_congr rfl; intro y1 _
      let z0 := (22 - x0.val - y0.val) % 11
      let z1 := (22 - x1.val - y1.val) % 11
      let step (y2 : ℕ) : ℕ :=
        if y0.val == x0.val && y1.val == x1.val && y2 == x2.val then 0
        else
          let z2 := (22 - x2.val - y2) % 11
          if (z0 == x0.val && z1 == x1.val && z2 == x2.val) || (z0 == y0.val && z1 == y1.val && z2 == y2) then 0
          else if evalDiag11Nat d0 d1 d2 b0 b1 b2 z0 z1 z2 == 0 then 1 else 0
      have hfold : ((List.range 11).filter fun y2 => evalDiag11Nat d0 d1 d2 b0 b1 b2 y0.val y1.val y2 == 0).foldl
          (fun acc y2 =>
            if y0.val == x0.val && y1.val == x1.val && y2 == x2.val then acc
            else
              let z2 := (22 - x2.val - y2) % 11
              if (z0 == x0.val && z1 == x1.val && z2 == x2.val) || (z0 == y0.val && z1 == y1.val && z2 == y2) then acc
              else if evalDiag11Nat d0 d1 d2 b0 b1 b2 z0 z1 z2 == 0 then acc + 1 else acc) 0 =
          (((List.range 11).filter fun y2 => evalDiag11Nat d0 d1 d2 b0 b1 b2 y0.val y1.val y2 == 0).map step).sum := by
        have heq : (fun acc y2 =>
            if y0.val == x0.val && y1.val == x1.val && y2 == x2.val then acc
            else
              let z2 := (22 - x2.val - y2) % 11
              if (z0 == x0.val && z1 == x1.val && z2 == x2.val) || (z0 == y0.val && z1 == y1.val && z2 == y2) then acc
              else if evalDiag11Nat d0 d1 d2 b0 b1 b2 z0 z1 z2 == 0 then acc + 1 else acc) =
            (fun acc y2 => acc + step y2) := by
          funext acc y2; simp only [step]; split_ifs <;> omega
        rw [heq, foldl_add_list, zero_add]
      rw [hfold, sum_filter_range11]
      apply Finset.sum_congr rfl; intro y2 _
      let z2 := (22 - x2.val - y2.val) % 11
      have hz0_lt : z0 < 11 := Nat.mod_lt _ (by decide)
      have hz1_lt : z1 < 11 := Nat.mod_lt _ (by decide)
      have hz2_lt : z2 < 11 := Nat.mod_lt _ (by decide)
      have hz0_c : (z0 : ZMod 11) = -(x0 + y0) := by
        simpa [z0] using nat11_neg_add x0.val y0.val x0.val_lt y0.val_lt
      have hz1_c : (z1 : ZMod 11) = -(x1 + y1) := by
        simpa [z1] using nat11_neg_add x1.val y1.val x1.val_lt y1.val_lt
      have hz2_c : (z2 : ZMod 11) = -(x2 + y2) := by
        simpa [z2] using nat11_neg_add x2.val y2.val x2.val_lt y2.val_lt
      have hz_vec : -(![x0, x1, x2] + ![y0, y1, y2] : Fin 3 → ZMod 11) = ![(z0 : ZMod 11), z1, z2] := by
        funext i; match i with | 0 => simp [hz0_c] | 1 => simp [hz1_c] | 2 => simp [hz2_c]
      have hy_eq_x : (![y0, y1, y2] : Fin 3 → ZMod 11) = ![x0, x1, x2] ↔
          y0.val = x0.val ∧ y1.val = x1.val ∧ y2.val = x2.val := by
        constructor
        · intro h; exact ⟨congrArg ZMod.val (congrFun h 0), congrArg ZMod.val (congrFun h 1),
            congrArg ZMod.val (congrFun h 2)⟩
        · rintro ⟨h0, h1, h2⟩; funext i; match i with
          | 0 => exact ZMod.val_injective 11 h0
          | 1 => exact ZMod.val_injective 11 h1
          | 2 => exact ZMod.val_injective 11 h2
      have hz_eq_x : -(![x0, x1, x2] + ![y0, y1, y2] : Fin 3 → ZMod 11) = ![x0, x1, x2] ↔
          z0 = x0.val ∧ z1 = x1.val ∧ z2 = x2.val := by
        rw [hz_vec]
        constructor
        · intro h
          refine ⟨?_, ?_, ?_⟩
          · have h0 := congrArg ZMod.val (congrFun h 0)
            rw [Matrix.cons_val_zero, Matrix.cons_val_zero, ZMod.val_natCast_of_lt hz0_lt] at h0; exact h0
          · have h1 := congrArg ZMod.val (congrFun h 1)
            simp only [Matrix.cons_val_one, Matrix.cons_val_zero, ZMod.val_natCast_of_lt hz1_lt] at h1; exact h1
          · have h2 := congrArg ZMod.val (congrFun h 2)
            simp only [Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
              ZMod.val_natCast_of_lt hz2_lt] at h2; exact h2
        · rintro ⟨h0, h1, h2⟩; funext i; match i with | 0 => simp [h0] | 1 => simp [h1] | 2 => simp [h2]
      have hz_eq_y : -(![x0, x1, x2] + ![y0, y1, y2] : Fin 3 → ZMod 11) = ![y0, y1, y2] ↔
          z0 = y0.val ∧ z1 = y1.val ∧ z2 = y2.val := by
        rw [hz_vec]
        constructor
        · intro h
          refine ⟨?_, ?_, ?_⟩
          · have h0 := congrArg ZMod.val (congrFun h 0)
            rw [Matrix.cons_val_zero, Matrix.cons_val_zero, ZMod.val_natCast_of_lt hz0_lt] at h0; exact h0
          · have h1 := congrArg ZMod.val (congrFun h 1)
            simp only [Matrix.cons_val_one, Matrix.cons_val_zero, ZMod.val_natCast_of_lt hz1_lt] at h1; exact h1
          · have h2 := congrArg ZMod.val (congrFun h 2)
            simp only [Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
              ZMod.val_natCast_of_lt hz2_lt] at h2; exact h2
        · rintro ⟨h0, h1, h2⟩; funext i; match i with | 0 => simp [h0] | 1 => simp [h1] | 2 => simp [h2]
      have hz_mem : -(![x0, x1, x2] + ![y0, y1, y2] : Fin 3 → ZMod 11) ∈ Zf ↔
          evalDiag11Nat d0 d1 d2 b0 b1 b2 z0 z1 z2 = 0 := by
        rw [hz_vec, hmem_Zf, ZMod.val_natCast_of_lt hz0_lt,
          ZMod.val_natCast_of_lt hz1_lt, ZMod.val_natCast_of_lt hz2_lt]
      have hT_iff : (![y0, y1, y2] : Fin 3 → ZMod 11) ∈ T ![x0, x1, x2] ↔
          evalDiag11Nat d0 d1 d2 b0 b1 b2 y0.val y1.val y2.val = 0 ∧
          ¬(y0.val = x0.val ∧ y1.val = x1.val ∧ y2.val = x2.val) ∧
          evalDiag11Nat d0 d1 d2 b0 b1 b2 z0 z1 z2 = 0 ∧
          ¬(z0 = x0.val ∧ z1 = x1.val ∧ z2 = x2.val) ∧
          ¬(z0 = y0.val ∧ z1 = y1.val ∧ z2 = y2.val) := by
        simp only [T, Finset.mem_filter, ne_eq]
        rw [hmem_Zf, hy_eq_x, hz_eq_x, hz_eq_y, hz_mem]
      rw [if_congr hT_iff rfl rfl]
      dsimp only [step]
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
      change (if evalDiag11Nat d0 d1 d2 b0 b1 b2 y0.val y1.val y2.val = 0 then
          if (y0.val = x0.val ∧ y1.val = x1.val) ∧ y2.val = x2.val then 0
          else if ((z0 = x0.val ∧ z1 = x1.val) ∧ z2 = x2.val) ∨ ((z0 = y0.val ∧ z1 = y1.val) ∧ z2 = y2.val) then 0
          else if evalDiag11Nat d0 d1 d2 b0 b1 b2 z0 z1 z2 = 0 then 1 else 0
        else 0) = _
      by_cases hyZ : evalDiag11Nat d0 d1 d2 b0 b1 b2 y0.val y1.val y2.val = 0
      · by_cases hyx : y0.val = x0.val ∧ y1.val = x1.val ∧ y2.val = x2.val
        · have hyx' : (y0.val = x0.val ∧ y1.val = x1.val) ∧ y2.val = x2.val := ⟨⟨hyx.1, hyx.2.1⟩, hyx.2.2⟩
          simp [hyx]
        · have hyx' : ¬((y0.val = x0.val ∧ y1.val = x1.val) ∧ y2.val = x2.val) :=
            fun h => hyx ⟨h.1.1, h.1.2, h.2⟩
          by_cases hzx : z0 = x0.val ∧ z1 = x1.val ∧ z2 = x2.val
          · have hzx' : (z0 = x0.val ∧ z1 = x1.val) ∧ z2 = x2.val := ⟨⟨hzx.1, hzx.2.1⟩, hzx.2.2⟩
            simp [hyZ, hyx, hyx', hzx]
          · have hzx' : ¬((z0 = x0.val ∧ z1 = x1.val) ∧ z2 = x2.val) :=
              fun h => hzx ⟨h.1.1, h.1.2, h.2⟩
            by_cases hzy : z0 = y0.val ∧ z1 = y1.val ∧ z2 = y2.val
            · have hzy' : (z0 = y0.val ∧ z1 = y1.val) ∧ z2 = y2.val := ⟨⟨hzy.1, hzy.2.1⟩, hzy.2.2⟩
              simp [hyZ, hyx, hyx', hzy]
            · have hzy' : ¬((z0 = y0.val ∧ z1 = y1.val) ∧ z2 = y2.val) :=
                fun h => hzy ⟨h.1.1, h.1.2, h.2⟩
              by_cases hzZ : evalDiag11Nat d0 d1 d2 b0 b1 b2 z0 z1 z2 = 0
              · simp [hyZ, hyx, hyx', hzx, hzx', hzy, hzy', hzZ]
              · simp [hyZ, hyx, hyx', hzx, hzx', hzy, hzy', hzZ]
      · simp [hyZ]
    have hlt_raw := of_decide_eq_true hcert
    let pTot : ℕ × ℕ :=
      sum11Pair fun x0 => sum11Pair fun x1 =>
        (zerosX2 d0 d1 d2 b0 b1 b2 x0 x1).foldl (fun (acc : ℕ × ℕ) x2 =>
          let dg := deg3Fast11 d0 d1 d2 b0 b1 b2 x0 x1 x2
          (acc.1 + dg, acc.2 + (dg - C))) (0, 0)
    have hpTot_eq : pTot = (∑ x ∈ Zf, (T x).card, ∑ x ∈ Zf, ((T x).card - C)) := by
      have hfold_inner : ∀ x0 x1 : ℕ,
          (zerosX2 d0 d1 d2 b0 b1 b2 x0 x1).foldl (fun (acc : ℕ × ℕ) x2 =>
            let dg := deg3Fast11 d0 d1 d2 b0 b1 b2 x0 x1 x2
            (acc.1 + dg, acc.2 + (dg - C))) (0, 0) =
          (((zerosX2 d0 d1 d2 b0 b1 b2 x0 x1).map (fun x2 => deg3Fast11 d0 d1 d2 b0 b1 b2 x0 x1 x2)).sum,
           ((zerosX2 d0 d1 d2 b0 b1 b2 x0 x1).map (fun x2 => deg3Fast11 d0 d1 d2 b0 b1 b2 x0 x1 x2 - C)).sum) := by
        intro x0 x1
        simpa using foldl_pair_list (zerosX2 d0 d1 d2 b0 b1 b2 x0 x1)
          (fun x2 => deg3Fast11 d0 d1 d2 b0 b1 b2 x0 x1 x2)
          (fun x2 => deg3Fast11 d0 d1 d2 b0 b1 b2 x0 x1 x2 - C) (0, 0)
      have hpTot_split : pTot =
          (sum11 fun x0 => sum11 fun x1 => ((zerosX2 d0 d1 d2 b0 b1 b2 x0 x1).map fun x2 => deg3Fast11 d0 d1 d2 b0 b1 b2 x0 x1 x2).sum,
           sum11 fun x0 => sum11 fun x1 => ((zerosX2 d0 d1 d2 b0 b1 b2 x0 x1).map fun x2 => deg3Fast11 d0 d1 d2 b0 b1 b2 x0 x1 x2 - C).sum) := by
        dsimp only [pTot]
        have h1 : ∀ x0,
            (sum11Pair fun x1 =>
              (zerosX2 d0 d1 d2 b0 b1 b2 x0 x1).foldl (fun (acc : ℕ × ℕ) x2 =>
                let dg := deg3Fast11 d0 d1 d2 b0 b1 b2 x0 x1 x2
                (acc.1 + dg, acc.2 + (dg - C))) (0, 0)) =
            (sum11 fun x1 => ((zerosX2 d0 d1 d2 b0 b1 b2 x0 x1).map fun x2 => deg3Fast11 d0 d1 d2 b0 b1 b2 x0 x1 x2).sum,
             sum11 fun x1 => ((zerosX2 d0 d1 d2 b0 b1 b2 x0 x1).map fun x2 => deg3Fast11 d0 d1 d2 b0 b1 b2 x0 x1 x2 - C).sum) := by
          intro x0; simp_rw [hfold_inner]; exact sum11Pair_eq _ _
        simp_rw [h1]; exact sum11Pair_eq _ _
      have hp1 : pTot.1 = ∑ x ∈ Zf, (T x).card := by
        rw [hpTot_split]
        dsimp only
        rw [sum11_eq_sum_nat]
        have hsumZf : ∑ x ∈ Zf, (T x).card = ∑ x : Fin 3 → ZMod 11, if x ∈ Zf then (T x).card else 0 := by
          simp [Zf, Finset.sum_filter]
        rw [hsumZf, sum_fin3_zmod11]
        apply Finset.sum_congr rfl; intro x0 _
        rw [sum11_eq_sum_nat]
        apply Finset.sum_congr rfl; intro x1 _
        rw [zerosX2, sum_filter_range11]
        apply Finset.sum_congr rfl; intro x2 _
        simp only [beq_iff_eq, hmem_Zf, hdeg_eq]
      have hp2 : pTot.2 = ∑ x ∈ Zf, ((T x).card - C) := by
        rw [hpTot_split]
        dsimp only
        rw [sum11_eq_sum_nat]
        have hsumZf : ∑ x ∈ Zf, ((T x).card - C) = ∑ x : Fin 3 → ZMod 11, if x ∈ Zf then ((T x).card - C) else 0 := by
          simp [Zf, Finset.sum_filter]
        rw [hsumZf, sum_fin3_zmod11]
        apply Finset.sum_congr rfl; intro x0 _
        rw [sum11_eq_sum_nat]
        apply Finset.sum_congr rfl; intro x1 _
        rw [zerosX2, sum_filter_range11]
        apply Finset.sum_congr rfl; intro x2 _
        simp only [beq_iff_eq, hmem_Zf, hdeg_eq]
      exact Prod.ext hp1 hp2
    have hlt_fin : 3 * (C * (Zf.card - 112) + ∑ x ∈ Zf, ((T x).card - C)) < ∑ x ∈ Zf, (T x).card := by
      have hp1 : pTot.1 = ∑ x ∈ Zf, (T x).card := congrArg Prod.fst hpTot_eq
      have hp2 : pTot.2 = ∑ x ∈ Zf, ((T x).card - C) := congrArg Prod.snd hpTot_eq
      rw [← hcount, ← hp1, ← hp2]
      exact hlt_raw
    exact card_le_111_of_double_count_3sum Zf R hR_sub C hno3 T (fun _ => rfl) hlt_fin

/-! ### Part 2: Linear-Equivalence Transfer of Lemma A & `homogRank` Invariance -/

/-- The `4×4` homogenized rank is invariant under any invertible linear change of coordinates
`Q.eval (T x) = Q'.eval x` over `𝔽_11`. -/
theorem homogRank_eq_of_eval_comp {Q Q' : QuadForm 11}
    (T : (Fin 3 → ZMod 11) ≃ₗ[ZMod 11] (Fin 3 → ZMod 11))
    (heval : ∀ x : Fin 3 → ZMod 11, Q.eval (T x) = Q'.eval x) :
    Q'.homogRank = Q.homogRank := by
  have hp3 : 3 ≤ 11 := by decide
  have h2 : (2 : ZMod 11) ≠ 0 := by decide
  -- Lift T to E : (Fin 4 → ZMod 11) ≃ₗ (Fin 4 → ZMod 11) via E(t, x) = (t, T x)!
  let E : (Fin 4 → ZMod 11) ≃ₗ[ZMod 11] (Fin 4 → ZMod 11) :=
    { toFun := fun X => Fin.cons (X 0) (T fun i => X i.succ)
      invFun := fun X => Fin.cons (X 0) (T.symm fun i => X i.succ)
      map_add' := fun X Y => by
        funext r; rcases r.eq_zero_or_eq_succ with rfl | ⟨i, rfl⟩
        · simp
        · simp only [Fin.cons_succ, Pi.add_apply]
          change T ((fun j => X j.succ) + (fun j => Y j.succ)) i = _
          rw [map_add]; rfl
      map_smul' := fun c X => by
        funext r; rcases r.eq_zero_or_eq_succ with rfl | ⟨i, rfl⟩
        · simp
        · simp only [Fin.cons_succ, Pi.smul_apply, RingHom.id_apply]
          change T (c • fun j => X j.succ) i = _
          rw [map_smul]; rfl
      left_inv := fun X => by
        funext r; rcases r.eq_zero_or_eq_succ with rfl | ⟨i, rfl⟩
        · simp
        · simp only [Fin.cons_succ]
          have h1 : (fun j : Fin 3 => (Fin.cons (X 0) (T fun k => X k.succ) : Fin 4 → ZMod 11) j.succ) =
              T (fun k => X k.succ) := by funext j; simp
          change T.symm (fun j : Fin 3 => (Fin.cons (X 0) (T fun k => X k.succ) : Fin 4 → ZMod 11) j.succ) i = X i.succ
          rw [h1, T.symm_apply_apply]
      right_inv := fun X => by
        funext r; rcases r.eq_zero_or_eq_succ with rfl | ⟨i, rfl⟩
        · simp
        · simp only [Fin.cons_succ]
          have h1 : (fun j : Fin 3 => (Fin.cons (X 0) (T.symm fun k => X k.succ) : Fin 4 → ZMod 11) j.succ) =
              T.symm (fun k => X k.succ) := by funext j; simp
          change T (fun j : Fin 3 => (Fin.cons (X 0) (T.symm fun k => X k.succ) : Fin 4 → ZMod 11) j.succ) i = X i.succ
          rw [h1, T.apply_symm_apply] }
  -- Check quadratic form equality Xᵀ M_{Q'} X = (E X)ᵀ M_Q (E X) for ALL X : Fin 4 → ZMod 11!
  have hQ0_eq : Q.q0 = Q'.q0 := by
    have h0 := heval 0; rw [map_zero] at h0; simpa [QuadForm.eval] using h0
  have hquad_eq : ∀ X : Fin 4 → ZMod 11,
      (∑ r : Fin 4, ∑ s : Fin 4, Q'.homogMat r s * X r * X s) =
      (∑ r : Fin 4, ∑ s : Fin 4, Q.homogMat r s * (E X) r * (E X) s) := by
    intro X
    let t := X 0
    let x : Fin 3 → ZMod 11 := fun i => X i.succ
    by_cases ht : t = 0
    · -- At t = 0: Xᵀ M_{Q'} X = Q'.quadPart x, and (E X)ᵀ M_Q (E X) = Q.quadPart (T x)!
      have hX0 : X = Fin.cons 0 x := by
        funext r; rcases r.eq_zero_or_eq_succ with rfl | ⟨i, rfl⟩ <;> simp [t, x, ht]
      have hEX0 : E X = Fin.cons 0 (T x) := by
        funext r; rcases r.eq_zero_or_eq_succ with rfl | ⟨i, rfl⟩ <;> simp [E, t, x, ht]
      have hlhs : ∑ r : Fin 4, ∑ s : Fin 4, Q'.homogMat r s * X r * X s = Q'.quadPart x := by
        rw [hX0, Fin.sum_univ_succ]
        simp only [Fin.cons_zero, mul_zero, zero_mul, Finset.sum_const_zero, zero_add]
        apply Finset.sum_congr rfl; intro i _
        rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ, mul_zero, zero_add, QuadForm.homogMat, Fin.cases_succ]
      have hrhs : ∑ r : Fin 4, ∑ s : Fin 4, Q.homogMat r s * (E X) r * (E X) s = Q.quadPart (T x) := by
        rw [hEX0, Fin.sum_univ_succ]
        simp only [Fin.cons_zero, mul_zero, zero_mul, Finset.sum_const_zero, zero_add]
        apply Finset.sum_congr rfl; intro i _
        rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ, mul_zero, zero_add, QuadForm.homogMat, Fin.cases_succ]
      rw [hlhs, hrhs]
      -- Extract quadPart from Q(T(x)) + Q(T(-x)) - 2 Q(0) = 2 Q.quadPart (T x)!
      have hp1 := heval x
      have hm1 := heval (-x)
      rw [map_neg] at hm1
      have hQ1 : Q.eval (T x) + Q.eval (-(T x)) - 2 * Q.q0 = 2 * Q.quadPart (T x) := by
        unfold QuadForm.eval QuadForm.quadPart
        simp only [Fin.sum_univ_three, Pi.neg_apply]; ring
      have hQ2 : Q'.eval x + Q'.eval (-x) - 2 * Q'.q0 = 2 * Q'.quadPart x := by
        unfold QuadForm.eval QuadForm.quadPart
        simp only [Fin.sum_univ_three, Pi.neg_apply]; ring
      have h2eq : 2 * Q'.quadPart x = 2 * Q.quadPart (T x) := by
        rw [← hQ2, ← hQ1, hp1, hm1, hQ0_eq]
      exact mul_left_cancel₀ h2 h2eq
    · -- At t ≠ 0: scale by t⁻¹ and apply homog_eval!
      let u : Fin 3 → ZMod 11 := t⁻¹ • x
      have hXt : X = t • (![1, u 0, u 1, u 2] : Fin 4 → ZMod 11) := by
        funext r; rcases r.eq_zero_or_eq_succ with rfl | ⟨i, rfl⟩
        · simp [t]
        · match i with
          | 0 => simp [u, x, mul_inv_cancel_left₀ ht]
          | 1 => simp [u, x, mul_inv_cancel_left₀ ht]
          | 2 => simp [u, x, mul_inv_cancel_left₀ ht]
      have hEXt : E X = t • (![1, (T u) 0, (T u) 1, (T u) 2] : Fin 4 → ZMod 11) := by
        have hTu : T x = t • T u := by
          have : x = t • u := by funext i; simp [u, mul_inv_cancel_left₀ ht]
          rw [this, map_smul]
        funext r; rcases r.eq_zero_or_eq_succ with rfl | ⟨i, rfl⟩
        · simp [E, t]
        · simp only [E, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, Fin.cons_succ]
          change (T x) i = (t • (![1, (T u) 0, (T u) 1, (T u) 2] : Fin 4 → ZMod 11)) i.succ
          rw [hTu]
          match i with | 0 => simp | 1 => simp | 2 => simp
      have hlhs : ∑ r : Fin 4, ∑ s : Fin 4, Q'.homogMat r s * X r * X s = t * t * Q'.eval u := by
        rw [hXt, ← Q'.homog_eval hp3 u, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro r _
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro s _
        simp only [Pi.smul_apply, smul_eq_mul]; ring
      have hrhs : ∑ r : Fin 4, ∑ s : Fin 4, Q.homogMat r s * (E X) r * (E X) s = t * t * Q.eval (T u) := by
        rw [hEXt, ← Q.homog_eval hp3 (T u), Finset.mul_sum]
        apply Finset.sum_congr rfl; intro r _
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro s _
        simp only [Pi.smul_apply, smul_eq_mul]; ring
      rw [hlhs, hrhs, heval u]
  -- Polarize hquad_eq: ∀ X Y, X · Q'.homogMap Y = (E X) · Q.homogMap (E Y)!
  have hpol : ∀ X Y : Fin 4 → ZMod 11,
      (∑ r : Fin 4, X r * Q'.homogMap Y r) = ∑ r : Fin 4, (E X) r * Q.homogMap (E Y) r := by
    intro X Y
    have hdot : ∀ (M : QuadForm 11) (A B : Fin 4 → ZMod 11),
        2 * (∑ r : Fin 4, A r * M.homogMap B r) =
        (∑ r : Fin 4, ∑ s : Fin 4, M.homogMat r s * (A + B) r * (A + B) s) -
        (∑ r : Fin 4, ∑ s : Fin 4, M.homogMat r s * A r * A s) -
        (∑ r : Fin 4, ∑ s : Fin 4, M.homogMat r s * B r * B s) := by
      intro M A B
      have h1 : ∑ r : Fin 4, A r * M.homogMap B r =
          ∑ r : Fin 4, ∑ s : Fin 4, M.homogMat r s * A r * B s := by
        apply Finset.sum_congr rfl; intro r _
        simp only [QuadForm.homogMap, LinearMap.coe_mk, AddHom.coe_mk, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro s _; ring
      have h2' : ∑ r : Fin 4, ∑ s : Fin 4, M.homogMat r s * B r * A s =
          ∑ r : Fin 4, ∑ s : Fin 4, M.homogMat r s * A r * B s := by
        rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro r _
        apply Finset.sum_congr rfl; intro s _; rw [M.homogMat_symm]; ring
      have hexp : ∑ r : Fin 4, ∑ s : Fin 4, M.homogMat r s * (A + B) r * (A + B) s =
          (∑ r : Fin 4, ∑ s : Fin 4, M.homogMat r s * A r * A s) +
          (∑ r : Fin 4, ∑ s : Fin 4, M.homogMat r s * B r * B s) +
          (∑ r : Fin 4, ∑ s : Fin 4, M.homogMat r s * A r * B s) +
          (∑ r : Fin 4, ∑ s : Fin 4, M.homogMat r s * B r * A s) := by
        simp only [Pi.add_apply, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro r _
        apply Finset.sum_congr rfl; intro s _; ring
      rw [hexp, h2', ← h1]; ring
    apply mul_left_cancel₀ h2
    rw [hdot Q' X Y, hdot Q (E X) (E Y), hquad_eq (X + Y), map_add, hquad_eq X, hquad_eq Y]
  -- Hence Y ∈ ker Q'.homogMap ↔ E Y ∈ ker Q.homogMap!
  have hker_iff : ∀ Y : Fin 4 → ZMod 11, Y ∈ LinearMap.ker Q'.homogMap ↔ E Y ∈ LinearMap.ker Q.homogMap := by
    intro Y; simp only [LinearMap.mem_ker]
    constructor
    · intro h0; funext r
      have h := hpol (E.symm (Pi.single r 1)) Y
      rw [h0, E.apply_symm_apply] at h
      simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero] at h
      rw [Finset.sum_eq_single r] at h
      · simpa using h.symm
      · intro s _ hsr; simp [Pi.single_eq_of_ne hsr]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro h0; funext r
      have h := hpol (Pi.single r 1) Y
      rw [h0] at h
      simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero] at h
      rw [Finset.sum_eq_single r] at h
      · simpa using h
      · intro s _ hsr; simp [Pi.single_eq_of_ne hsr]
      · intro hm; exact absurd (Finset.mem_univ _) hm
  have hker_eq : Module.finrank (ZMod 11) (LinearMap.ker Q'.homogMap) =
      Module.finrank (ZMod 11) (LinearMap.ker Q.homogMap) := by
    have hmap : Submodule.map E.toLinearMap (LinearMap.ker Q'.homogMap) = LinearMap.ker Q.homogMap := by
      ext Z; simp only [Submodule.mem_map, LinearEquiv.coe_toLinearMap]
      constructor
      · rintro ⟨Y, hY, rfl⟩; exact (hker_iff Y).mp hY
      · intro hZ; exact ⟨E.symm Z, (hker_iff _).mpr (by simpa using hZ), E.apply_symm_apply Z⟩
    rw [← hmap]
    exact (Submodule.equivMapOfInjective E.toLinearMap E.injective (LinearMap.ker Q'.homogMap)).finrank_eq
  have hrn1 := LinearMap.finrank_range_add_finrank_ker Q.homogMap
  have hrn2 := LinearMap.finrank_range_add_finrank_ker Q'.homogMap
  unfold QuadForm.homogRank
  omega

/-- Transfer the Lemma A conclusion across any linear equivalence `T` with `Q.eval (T x) = Q'.eval x`. -/
lemma lemmaA_transfer {Q Q' : QuadForm 11}
    (T : (Fin 3 → ZMod 11) ≃ₗ[ZMod 11] (Fin 3 → ZMod 11))
    (heval : ∀ x : Fin 3 → ZMod 11, Q.eval (T x) = Q'.eval x)
    (R : Finset (Fin 3 → ZMod 11))
    (hRQ : ∀ x ∈ R, Q.eval x = 0)
    (hno0 : ∀ U : Finset (Fin 3 → ZMod 11), U ⊆ R → U.Nonempty → U.card ≤ 11 → ∑ x ∈ U, x ≠ 0)
    (hgoal : ∀ R' : Finset (Fin 3 → ZMod 11),
      (∀ x ∈ R', Q'.eval x = 0) →
      (∀ U : Finset (Fin 3 → ZMod 11), U ⊆ R' → U.Nonempty → U.card ≤ 11 → ∑ x ∈ U, x ≠ 0) →
      R'.card ≤ 111) :
    R.card ≤ 111 := by
  let R' := R.image T.symm
  have hcard : R'.card = R.card := Finset.card_image_of_injective R T.symm.injective
  rw [← hcard]
  apply hgoal R'
  · intro x hx
    rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
    rw [← heval, T.apply_symm_apply]
    exact hRQ y hy
  · intro U hUR' hUne hUcard hUsum
    let V := U.image T
    have hVR : V ⊆ R := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨x, hxU, rfl⟩
      rcases Finset.mem_image.mp (hUR' hxU) with ⟨z, hzR, hz_eq⟩
      have : T x = z := by rw [← hz_eq, T.apply_symm_apply]
      rwa [this]
    have hVne : V.Nonempty := hUne.image T
    have hVcard : V.card ≤ 11 := by rw [Finset.card_image_of_injective U T.injective]; exact hUcard
    have hVsum : ∑ y ∈ V, y = 0 := by
      rw [Finset.sum_image (fun _ _ _ _ h => T.injective h), ← map_sum, hUsum, map_zero]
    exact hno0 V hVR hVne hVcard hVsum

/-! ### Part 3: Cylinders & Elliptic Cylinders via `ZMod.cauchy_davenport` -/

/-- Any fiber along a free coordinate of a zero-sum-free subset `R ⊆ 𝔽_11^3` has size `≤ 10`
(since all 11 elements `(x₀, y, z)` with `x₀` varying over `ZMod 11` sum to `0`). -/
lemma card_free_x0_fiber_le_10
    (R : Finset (Fin 3 → ZMod 11))
    (hno0 : ∀ U : Finset (Fin 3 → ZMod 11), U ⊆ R → U.Nonempty → U.card ≤ 11 → ∑ x ∈ U, x ≠ 0)
    (y z : ZMod 11) :
    ((Finset.univ : Finset (ZMod 11)).filter fun x0 => ![x0, y, z] ∈ R).card ≤ 10 := by
  set F : Finset (ZMod 11) := Finset.univ.filter fun x0 => ![x0, y, z] ∈ R
  by_contra hgt; push Not at hgt
  have hF_le : F.card ≤ 11 := (Finset.card_le_univ F).trans (by rw [ZMod.card])
  have hF_univ : F = Finset.univ := Finset.eq_univ_of_card F (by rw [ZMod.card]; omega)
  let U : Finset (Fin 3 → ZMod 11) := (Finset.univ : Finset (ZMod 11)).image fun x0 => ![x0, y, z]
  have hUR : U ⊆ R := by
    intro v hv; rcases Finset.mem_image.mp hv with ⟨x0, _, rfl⟩
    have hxF : x0 ∈ F := by rw [hF_univ]; exact Finset.mem_univ x0
    exact (Finset.mem_filter.mp hxF).2
  have hUne : U.Nonempty := ⟨![0, y, z], Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩⟩
  have hUcard : U.card ≤ 11 := by
    calc U.card ≤ (Finset.univ : Finset (ZMod 11)).card := Finset.card_image_le
      _ = 11 := ZMod.card 11
  have hUsum : ∑ v ∈ U, v = 0 := by
    rw [Finset.sum_image (fun a _ b _ h => congrFun h 0)]
    funext i; rw [Finset.sum_apply]; match i with
    | 0 => change ∑ x : ZMod 11, x = 0; decide
    | 1 =>
      change ∑ _x : ZMod 11, y = 0
      rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
      have h11 : ((11 : ℕ) : ZMod 11) = 0 := by decide
      rw [h11, zero_mul]
    | 2 =>
      change ∑ _x : ZMod 11, z = 0
      rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
      have h11 : ((11 : ℕ) : ZMod 11) = 0 := by decide
      rw [h11, zero_mul]
  exact hno0 U hUR hUne hUcard hUsum

/-- If `R` lies on a cylinder over a base `B ⊆ (ZMod 11)^2` of size `≤ 11` (with `x₀` free),
then `R.card ≤ 110 ≤ 111`. -/
lemma card_le_111_of_free_x0_base_le_11
    (R : Finset (Fin 3 → ZMod 11))
    (hno0 : ∀ U : Finset (Fin 3 → ZMod 11), U ⊆ R → U.Nonempty → U.card ≤ 11 → ∑ x ∈ U, x ≠ 0)
    (B : Finset (ZMod 11 × ZMod 11)) (hB : B.card ≤ 11)
    (hRB : ∀ x ∈ R, (x 1, x 2) ∈ B) :
    R.card ≤ 111 := by
  have hpart : R.card = ∑ yz ∈ B, ((Finset.univ : Finset (ZMod 11)).filter fun x0 => ![x0, yz.1, yz.2] ∈ R).card := by
    have hR_eq : R = B.biUnion fun yz =>
        ((Finset.univ : Finset (ZMod 11)).filter fun x0 => ![x0, yz.1, yz.2] ∈ R).image fun x0 => ![x0, yz.1, yz.2] := by
      ext v; simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hv
        have hv_eq : ![v 0, v 1, v 2] = v := by funext i; match i with | 0 => rfl | 1 => rfl | 2 => rfl
        exact ⟨(v 1, v 2), hRB v hv, v 0, hv_eq.symm ▸ hv, hv_eq⟩
      · rintro ⟨_, _, x0, hx0, rfl⟩; exact hx0
    conv_lhs => rw [hR_eq]
    rw [Finset.card_biUnion]
    · apply Finset.sum_congr rfl; intro yz _
      exact Finset.card_image_of_injective _ (fun _ _ h => congrFun h 0)
    · intro yz1 _ yz2 _ hne
      dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro v h1 h2
      rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨_, _, h2'⟩
      exact hne (Prod.ext (congrFun h2' 1).symm (congrFun h2' 2).symm)
  calc R.card
      = ∑ yz ∈ B, ((Finset.univ : Finset (ZMod 11)).filter fun x0 => ![x0, yz.1, yz.2] ∈ R).card := hpart
    _ ≤ ∑ _yz ∈ B, 10 := Finset.sum_le_sum fun yz _ => card_free_x0_fiber_le_10 R hno0 yz.1 yz.2
    _ = B.card * 10 := by simp
    _ ≤ 11 * 10 := Nat.mul_le_mul_right 10 hB
    _ ≤ 111 := by decide

/-- Helper: Cauchy-Davenport over `ZMod 11` for a 2-point conic zero-sum witness. -/
lemma elliptic_witness_2
    (R : Finset (Fin 3 → ZMod 11))
    (hno0 : ∀ U : Finset (Fin 3 → ZMod 11), U ⊆ R → U.Nonempty → U.card ≤ 11 → ∑ x ∈ U, x ≠ 0)
    (B : Finset (ZMod 11 × ZMod 11)) (hB : B.card ≤ 12) (hRB : ∀ x ∈ R, (x 1, x 2) ∈ B)
    (v1 v2 : ZMod 11 × ZMod 11) (hv1 : v1 ∈ B) (hv2 : v2 ∈ B) (hne : v1 ≠ v2)
    (hsum : v1.1 + v2.1 = 0 ∧ v1.2 + v2.2 = 0) :
    R.card ≤ 111 := by
  let A (v : ZMod 11 × ZMod 11) : Finset (ZMod 11) := Finset.univ.filter fun x0 => ![x0, v.1, v.2] ∈ R
  have hpart : R.card = ∑ v ∈ B, (A v).card := by
    have hR_eq : R = B.biUnion fun v => (A v).image fun x0 => ![x0, v.1, v.2] := by
      ext x; simp only [A, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hx
        have hx_eq : ![x 0, x 1, x 2] = x := by funext i; match i with | 0 => rfl | 1 => rfl | 2 => rfl
        exact ⟨(x 1, x 2), hRB x hx, x 0, hx_eq.symm ▸ hx, hx_eq⟩
      · rintro ⟨_, _, x0, hx0, rfl⟩; exact hx0
    conv_lhs => rw [hR_eq]
    rw [Finset.card_biUnion]
    · apply Finset.sum_congr rfl; intro v _
      exact Finset.card_image_of_injective _ (fun _ _ h => congrFun h 0)
    · intro a _ b _ hab; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro x h1 h2
      rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨_, _, h2'⟩
      exact hab (Prod.ext (congrFun h2' 1).symm (congrFun h2' 2).symm)
  have hA_le : ∀ v, (A v).card ≤ 10 := fun v => card_free_x0_fiber_le_10 R hno0 v.1 v.2
  by_contra hgt; push Not at hgt
  let W : Finset (ZMod 11 × ZMod 11) := {v1, v2}
  have hWB : W ⊆ B := by intro v hv; simp only [W, Finset.mem_insert, Finset.mem_singleton] at hv; rcases hv with rfl | rfl <;> assumption
  have hW_card : W.card = 2 := Finset.card_pair hne
  have hrest : ∑ v ∈ B \ W, (A v).card ≤ (B \ W).card * 10 := by
    calc _ ≤ ∑ _v ∈ B \ W, 10 := Finset.sum_le_sum fun v _ => hA_le v
      _ = (B \ W).card * 10 := by simp
  have hsd := Finset.card_sdiff_add_card_eq_card hWB
  have hsum_split : ∑ v ∈ B, (A v).card = (A v1).card + (A v2).card + ∑ v ∈ B \ W, (A v).card := by
    rw [← Finset.sum_sdiff hWB, Finset.sum_pair hne]; ring
  have hA12 : 12 ≤ (A v1).card + (A v2).card := by omega
  have hne1 : (A v1).Nonempty := Finset.card_pos.mp (by have := hA_le v2; omega)
  have hne2 : (A v2).Nonempty := Finset.card_pos.mp (by have := hA_le v1; omega)
  have hcd := ZMod.cauchy_davenport (by decide : Nat.Prime 11) hne1 hne2
  have hle11 : (A v1 + A v2).card ≤ 11 := (Finset.card_le_univ _).trans (by rw [ZMod.card])
  have hfull : A v1 + A v2 = Finset.univ := Finset.eq_univ_of_card _ (by rw [ZMod.card]; omega)
  have h0mem : (0 : ZMod 11) ∈ A v1 + A v2 := hfull ▸ Finset.mem_univ 0
  rcases Finset.mem_add.mp h0mem with ⟨x1, hx1, x2, hx2, hx12⟩
  let p1 : Fin 3 → ZMod 11 := ![x1, v1.1, v1.2]
  let p2 : Fin 3 → ZMod 11 := ![x2, v2.1, v2.2]
  have hp12 : p1 ≠ p2 := fun h => hne (Prod.ext (congrFun h 1) (congrFun h 2))
  apply hno0 {p1, p2}
  · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact (Finset.mem_filter.mp hx1).2
    · exact (Finset.mem_filter.mp hx2).2
  · exact ⟨p1, Finset.mem_insert_self _ _⟩
  · rw [Finset.card_pair hp12]; decide
  · rw [Finset.sum_pair hp12]; funext i; match i with
    | 0 => simpa [p1, p2] using hx12
    | 1 => simpa [p1, p2] using hsum.1
    | 2 => simpa [p1, p2] using hsum.2

/-- Helper: Cauchy-Davenport over `ZMod 11` for a 3-point conic zero-sum witness. -/
lemma elliptic_witness_3
    (R : Finset (Fin 3 → ZMod 11))
    (hno0 : ∀ U : Finset (Fin 3 → ZMod 11), U ⊆ R → U.Nonempty → U.card ≤ 11 → ∑ x ∈ U, x ≠ 0)
    (B : Finset (ZMod 11 × ZMod 11)) (hB : B.card ≤ 12) (hRB : ∀ x ∈ R, (x 1, x 2) ∈ B)
    (v1 v2 v3 : ZMod 11 × ZMod 11) (hv1 : v1 ∈ B) (hv2 : v2 ∈ B) (hv3 : v3 ∈ B)
    (h12 : v1 ≠ v2) (h13 : v1 ≠ v3) (h23 : v2 ≠ v3)
    (hsum : v1.1 + v2.1 + v3.1 = 0 ∧ v1.2 + v2.2 + v3.2 = 0) :
    R.card ≤ 111 := by
  let A (v : ZMod 11 × ZMod 11) : Finset (ZMod 11) := Finset.univ.filter fun x0 => ![x0, v.1, v.2] ∈ R
  have hpart : R.card = ∑ v ∈ B, (A v).card := by
    have hR_eq : R = B.biUnion fun v => (A v).image fun x0 => ![x0, v.1, v.2] := by
      ext x; simp only [A, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hx
        have hx_eq : ![x 0, x 1, x 2] = x := by funext i; match i with | 0 => rfl | 1 => rfl | 2 => rfl
        exact ⟨(x 1, x 2), hRB x hx, x 0, hx_eq.symm ▸ hx, hx_eq⟩
      · rintro ⟨_, _, x0, hx0, rfl⟩; exact hx0
    conv_lhs => rw [hR_eq]
    rw [Finset.card_biUnion]
    · apply Finset.sum_congr rfl; intro v _
      exact Finset.card_image_of_injective _ (fun _ _ h => congrFun h 0)
    · intro a _ b _ hab; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro x h1 h2
      rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨_, _, h2'⟩
      exact hab (Prod.ext (congrFun h2' 1).symm (congrFun h2' 2).symm)
  have hA_le : ∀ v, (A v).card ≤ 10 := fun v => card_free_x0_fiber_le_10 R hno0 v.1 v.2
  by_contra hgt; push Not at hgt
  let W : Finset (ZMod 11 × ZMod 11) := {v1, v2, v3}
  have hWB : W ⊆ B := by
    intro v hv; simp only [W, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl <;> assumption
  have hW_card : W.card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair h23]
    simp [h12, h13]
  have hrest : ∑ v ∈ B \ W, (A v).card ≤ (B \ W).card * 10 := by
    calc _ ≤ ∑ _v ∈ B \ W, 10 := Finset.sum_le_sum fun v _ => hA_le v
      _ = (B \ W).card * 10 := by simp
  have hsd := Finset.card_sdiff_add_card_eq_card hWB
  have hsumW : ∑ v ∈ W, (A v).card = (A v1).card + (A v2).card + (A v3).card := by
    rw [Finset.sum_insert (by simp [h12, h13]), Finset.sum_pair h23]; ring
  have hsum_split : ∑ v ∈ B, (A v).card = (A v1).card + (A v2).card + (A v3).card + ∑ v ∈ B \ W, (A v).card := by
    rw [← Finset.sum_sdiff hWB, hsumW]; ring
  have hA123 : 22 ≤ (A v1).card + (A v2).card + (A v3).card := by omega
  have hne1 : (A v1).Nonempty := Finset.card_pos.mp (by have := hA_le v2; have := hA_le v3; omega)
  have hne2 : (A v2).Nonempty := Finset.card_pos.mp (by have := hA_le v1; have := hA_le v3; omega)
  have hne3 : (A v3).Nonempty := Finset.card_pos.mp (by have := hA_le v1; have := hA_le v2; omega)
  have hcd1 := ZMod.cauchy_davenport (by decide : Nat.Prime 11) hne1 hne2
  have hcd2 := ZMod.cauchy_davenport (by decide : Nat.Prime 11) (hne1.add hne2) hne3
  have h1p : 1 ≤ (A v1).card := Finset.card_pos.mpr hne1
  have h2p : 1 ≤ (A v2).card := Finset.card_pos.mpr hne2
  have h3p : 1 ≤ (A v3).card := Finset.card_pos.mpr hne3
  have hle11 : ((A v1 + A v2) + A v3).card ≤ 11 := (Finset.card_le_univ _).trans (by rw [ZMod.card])
  have hfull : (A v1 + A v2) + A v3 = Finset.univ := Finset.eq_univ_of_card _ (by rw [ZMod.card]; omega)
  have h0mem : (0 : ZMod 11) ∈ (A v1 + A v2) + A v3 := hfull ▸ Finset.mem_univ 0
  rcases Finset.mem_add.mp h0mem with ⟨x12, hx12, x3, hx3, hx123⟩
  rcases Finset.mem_add.mp hx12 with ⟨x1, hx1, x2, hx2, rfl⟩
  let p1 : Fin 3 → ZMod 11 := ![x1, v1.1, v1.2]
  let p2 : Fin 3 → ZMod 11 := ![x2, v2.1, v2.2]
  let p3 : Fin 3 → ZMod 11 := ![x3, v3.1, v3.2]
  have hp12 : p1 ≠ p2 := fun h => h12 (Prod.ext (congrFun h 1) (congrFun h 2))
  have hp13 : p1 ≠ p3 := fun h => h13 (Prod.ext (congrFun h 1) (congrFun h 2))
  have hp23 : p2 ≠ p3 := fun h => h23 (Prod.ext (congrFun h 1) (congrFun h 2))
  apply hno0 {p1, p2, p3}
  · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact (Finset.mem_filter.mp hx1).2
    · exact (Finset.mem_filter.mp hx2).2
    · exact (Finset.mem_filter.mp hx3).2
  · exact ⟨p1, Finset.mem_insert_self _ _⟩
  · rw [Finset.card_insert_of_notMem (by simp [hp12, hp13]), Finset.card_pair hp23]; decide
  · rw [Finset.sum_insert (by simp [hp12, hp13]), Finset.sum_pair hp23]
    funext i; match i with
    | 0 => simpa [p1, p2, p3, add_assoc] using hx123
    | 1 => simpa [p1, p2, p3, add_assoc] using hsum.1
    | 2 => simpa [p1, p2, p3, add_assoc] using hsum.2

/-- Helper: Cauchy-Davenport over `ZMod 11` for a 4-point conic zero-sum witness. -/
lemma elliptic_witness_4
    (R : Finset (Fin 3 → ZMod 11))
    (hno0 : ∀ U : Finset (Fin 3 → ZMod 11), U ⊆ R → U.Nonempty → U.card ≤ 11 → ∑ x ∈ U, x ≠ 0)
    (B : Finset (ZMod 11 × ZMod 11)) (hB : B.card ≤ 12) (hRB : ∀ x ∈ R, (x 1, x 2) ∈ B)
    (v1 v2 v3 v4 : ZMod 11 × ZMod 11) (hv1 : v1 ∈ B) (hv2 : v2 ∈ B) (hv3 : v3 ∈ B) (hv4 : v4 ∈ B)
    (h12 : v1 ≠ v2) (h13 : v1 ≠ v3) (h14 : v1 ≠ v4) (h23 : v2 ≠ v3) (h24 : v2 ≠ v4) (h34 : v3 ≠ v4)
    (hsum : v1.1 + v2.1 + v3.1 + v4.1 = 0 ∧ v1.2 + v2.2 + v3.2 + v4.2 = 0) :
    R.card ≤ 111 := by
  let A (v : ZMod 11 × ZMod 11) : Finset (ZMod 11) := Finset.univ.filter fun x0 => ![x0, v.1, v.2] ∈ R
  have hpart : R.card = ∑ v ∈ B, (A v).card := by
    have hR_eq : R = B.biUnion fun v => (A v).image fun x0 => ![x0, v.1, v.2] := by
      ext x; simp only [A, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hx
        have hx_eq : ![x 0, x 1, x 2] = x := by funext i; match i with | 0 => rfl | 1 => rfl | 2 => rfl
        exact ⟨(x 1, x 2), hRB x hx, x 0, hx_eq.symm ▸ hx, hx_eq⟩
      · rintro ⟨_, _, x0, hx0, rfl⟩; exact hx0
    conv_lhs => rw [hR_eq]
    rw [Finset.card_biUnion]
    · apply Finset.sum_congr rfl; intro v _
      exact Finset.card_image_of_injective _ (fun _ _ h => congrFun h 0)
    · intro a _ b _ hab; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro x h1 h2
      rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨_, _, h2'⟩
      exact hab (Prod.ext (congrFun h2' 1).symm (congrFun h2' 2).symm)
  have hA_le : ∀ v, (A v).card ≤ 10 := fun v => card_free_x0_fiber_le_10 R hno0 v.1 v.2
  by_contra hgt; push Not at hgt
  let W : Finset (ZMod 11 × ZMod 11) := {v1, v2, v3, v4}
  have hWB : W ⊆ B := by
    intro v hv; simp only [W, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl <;> assumption
  have hW_card : W.card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [h12, h13, h14]),
        Finset.card_insert_of_notMem (by simp [h23, h24]), Finset.card_pair h34]
  have hrest : ∑ v ∈ B \ W, (A v).card ≤ (B \ W).card * 10 := by
    calc _ ≤ ∑ _v ∈ B \ W, 10 := Finset.sum_le_sum fun v _ => hA_le v
      _ = (B \ W).card * 10 := by simp
  have hsd := Finset.card_sdiff_add_card_eq_card hWB
  have hsumW : ∑ v ∈ W, (A v).card = (A v1).card + (A v2).card + (A v3).card + (A v4).card := by
    rw [Finset.sum_insert (by simp [h12, h13, h14]),
        Finset.sum_insert (by simp [h23, h24]), Finset.sum_pair h34]; ring
  have hsum_split : ∑ v ∈ B, (A v).card = (A v1).card + (A v2).card + (A v3).card + (A v4).card + ∑ v ∈ B \ W, (A v).card := by
    rw [← Finset.sum_sdiff hWB, hsumW]; ring
  have hA1234 : 32 ≤ (A v1).card + (A v2).card + (A v3).card + (A v4).card := by omega
  have hne1 : (A v1).Nonempty := Finset.card_pos.mp (by have := hA_le v2; have := hA_le v3; have := hA_le v4; omega)
  have hne2 : (A v2).Nonempty := Finset.card_pos.mp (by have := hA_le v1; have := hA_le v3; have := hA_le v4; omega)
  have hne3 : (A v3).Nonempty := Finset.card_pos.mp (by have := hA_le v1; have := hA_le v2; have := hA_le v4; omega)
  have hne4 : (A v4).Nonempty := Finset.card_pos.mp (by have := hA_le v1; have := hA_le v2; have := hA_le v3; omega)
  have hcd1 := ZMod.cauchy_davenport (by decide : Nat.Prime 11) hne1 hne2
  have hcd2 := ZMod.cauchy_davenport (by decide : Nat.Prime 11) (hne1.add hne2) hne3
  have hcd3 := ZMod.cauchy_davenport (by decide : Nat.Prime 11) ((hne1.add hne2).add hne3) hne4
  have h1p : 1 ≤ (A v1).card := Finset.card_pos.mpr hne1
  have h2p : 1 ≤ (A v2).card := Finset.card_pos.mpr hne2
  have h3p : 1 ≤ (A v3).card := Finset.card_pos.mpr hne3
  have h4p : 1 ≤ (A v4).card := Finset.card_pos.mpr hne4
  have hle11 : (((A v1 + A v2) + A v3) + A v4).card ≤ 11 := (Finset.card_le_univ _).trans (by rw [ZMod.card])
  have hfull : ((A v1 + A v2) + A v3) + A v4 = Finset.univ := Finset.eq_univ_of_card _ (by rw [ZMod.card]; omega)
  have h0mem : (0 : ZMod 11) ∈ ((A v1 + A v2) + A v3) + A v4 := hfull ▸ Finset.mem_univ 0
  rcases Finset.mem_add.mp h0mem with ⟨x123, hx123, x4, hx4, hx1234⟩
  rcases Finset.mem_add.mp hx123 with ⟨x12, hx12, x3, hx3, rfl⟩
  rcases Finset.mem_add.mp hx12 with ⟨x1, hx1, x2, hx2, rfl⟩
  let p1 : Fin 3 → ZMod 11 := ![x1, v1.1, v1.2]
  let p2 : Fin 3 → ZMod 11 := ![x2, v2.1, v2.2]
  let p3 : Fin 3 → ZMod 11 := ![x3, v3.1, v3.2]
  let p4 : Fin 3 → ZMod 11 := ![x4, v4.1, v4.2]
  have hp12 : p1 ≠ p2 := fun h => h12 (Prod.ext (congrFun h 1) (congrFun h 2))
  have hp13 : p1 ≠ p3 := fun h => h13 (Prod.ext (congrFun h 1) (congrFun h 2))
  have hp14 : p1 ≠ p4 := fun h => h14 (Prod.ext (congrFun h 1) (congrFun h 2))
  have hp23 : p2 ≠ p3 := fun h => h23 (Prod.ext (congrFun h 1) (congrFun h 2))
  have hp24 : p2 ≠ p4 := fun h => h24 (Prod.ext (congrFun h 1) (congrFun h 2))
  have hp34 : p3 ≠ p4 := fun h => h34 (Prod.ext (congrFun h 1) (congrFun h 2))
  apply hno0 {p1, p2, p3, p4}
  · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact (Finset.mem_filter.mp hx1).2
    · exact (Finset.mem_filter.mp hx2).2
    · exact (Finset.mem_filter.mp hx3).2
    · exact (Finset.mem_filter.mp hx4).2
  · exact ⟨p1, Finset.mem_insert_self _ _⟩
  · rw [Finset.card_insert_of_notMem (by simp [hp12, hp13, hp14]),
        Finset.card_insert_of_notMem (by simp [hp23, hp24]), Finset.card_pair hp34]; decide
  · rw [Finset.sum_insert (by simp [hp12, hp13, hp14]),
        Finset.sum_insert (by simp [hp23, hp24]), Finset.sum_pair hp34]
    funext i; match i with
    | 0 => simpa [p1, p2, p3, p4, add_assoc] using hx1234
    | 1 => simpa [p1, p2, p3, p4, add_assoc] using hsum.1
    | 2 => simpa [p1, p2, p3, p4, add_assoc] using hsum.2

/-- 2D Householder reflection in `O_2(1, 1)` over `ZMod 11`: maps `b = (b₁, b₂)` to `t = (t₁, t₂)`
whenever `b₁² + b₂² = t₁² + t₂²`. -/
lemma elliptic_cylinder_canon_le_111 (b1 b2 : ZMod 11)
    (R : Finset (Fin 3 → ZMod 11))
    (hRQ : ∀ x ∈ R, (diagQuad11 ![0, 1, 1] ![0, b1, b2]).eval x = 0)
    (hno0 : ∀ U : Finset (Fin 3 → ZMod 11), U ⊆ R → U.Nonempty → U.card ≤ 11 → ∑ x ∈ U, x ≠ 0) :
    R.card ≤ 111 := by
  -- First, for any fixed (t1, t2) with t1² + t2² = b1² + b2², reduce (b1, b2) to (t1, t2) via 2D Householder!
  have hreduce : ∀ t1 t2 : ZMod 11, b1 * b1 + b2 * b2 = t1 * t1 + t2 * t2 →
      (∀ R' : Finset (Fin 3 → ZMod 11),
        (∀ x ∈ R', (diagQuad11 ![0, 1, 1] ![0, t1, t2]).eval x = 0) →
        (∀ U : Finset (Fin 3 → ZMod 11), U ⊆ R' → U.Nonempty → U.card ≤ 11 → ∑ x ∈ U, x ≠ 0) →
        R'.card ≤ 111) → R.card ≤ 111 := by
    intro t1 t2 hnorm hgoal
    by_cases hbt : b1 = t1 ∧ b2 = t2
    · rw [hbt.1, hbt.2] at hRQ; exact hgoal R hRQ hno0
    · let u1 := b1 - t1; let u2 := b2 - t2
      have hq : u1 * u1 + u2 * u2 ≠ 0 := by
        have hnz : u1 ≠ 0 ∨ u2 ≠ 0 := by
          by_contra h; push Not at h; exact hbt ⟨sub_eq_zero.mp h.1, sub_eq_zero.mp h.2⟩
        have hani : ∀ a b : ZMod 11, a * a + b * b = 0 → a = 0 ∧ b = 0 := by decide
        intro h0; rcases hani u1 u2 h0 with ⟨h1, h2⟩; rcases hnz with h | h <;> exact h (by assumption)
      let c := (2 : ZMod 11) * (u1 * u1 + u2 * u2)⁻¹
      let T : (Fin 3 → ZMod 11) ≃ₗ[ZMod 11] (Fin 3 → ZMod 11) :=
        { toFun := fun x => ![x 0, x 1 - c * u1 * (u1 * x 1 + u2 * x 2), x 2 - c * u2 * (u1 * x 1 + u2 * x 2)]
          invFun := fun x => ![x 0, x 1 - c * u1 * (u1 * x 1 + u2 * x 2), x 2 - c * u2 * (u1 * x 1 + u2 * x 2)]
          map_add' := fun x y => by funext i; match i with | 0 => simp | 1 => simp; ring | 2 => simp; ring
          map_smul' := fun s x => by funext i; match i with | 0 => simp | 1 => simp; ring | 2 => simp; ring
          left_inv := fun x => by
            have hc : c * (u1 * u1 + u2 * u2) = 2 := by
              simp only [c, mul_assoc, inv_mul_cancel₀ hq, mul_one]
            funext i; match i with
            | 0 => simp
            | 1 =>
              simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
              linear_combination (c * u1 * (u1 * x 1 + u2 * x 2)) * hc
            | 2 =>
              simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
              linear_combination (c * u2 * (u1 * x 1 + u2 * x 2)) * hc
          right_inv := fun x => by
            have hc : c * (u1 * u1 + u2 * u2) = 2 := by
              simp only [c, mul_assoc, inv_mul_cancel₀ hq, mul_one]
            funext i; match i with
            | 0 => simp
            | 1 =>
              simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
              linear_combination (c * u1 * (u1 * x 1 + u2 * x 2)) * hc
            | 2 =>
              simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
              linear_combination (c * u2 * (u1 * x 1 + u2 * x 2)) * hc }
      apply lemmaA_transfer T _ R hRQ hno0 hgoal
      intro x
      have hc : c * (u1 * u1 + u2 * u2) = 2 := by simp only [c, mul_assoc, inv_mul_cancel₀ hq, mul_one]
      have hdot : 2 * (b1 * u1 + b2 * u2) = u1 * u1 + u2 * u2 := by
        dsimp only [u1, u2]; linear_combination hnorm
      have hc_dot : c * (b1 * u1 + b2 * u2) = 1 := by
        have : 2 * (c * (b1 * u1 + b2 * u2)) = 2 := by
          calc 2 * (c * (b1 * u1 + b2 * u2)) = c * (2 * (b1 * u1 + b2 * u2)) := by ring
            _ = c * (u1 * u1 + u2 * u2) := by rw [hdot]
            _ = 2 := hc
        exact mul_left_cancel₀ (by decide : (2 : ZMod 11) ≠ 0) (by simpa using this)
      simp only [diagQuad11_eval, T, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, zero_mul, add_zero, one_mul]
      linear_combination (c * (u1 * x 1 + u2 * x 2) ^ 2) * hc - (u1 * x 1 + u2 * x 2) * hc_dot
  -- Helper to verify a canonical conic rep (t1, t2) with its explicit witness!
  let conic (t1 t2 : ZMod 11) : Finset (ZMod 11 × ZMod 11) :=
    Finset.univ.filter fun yz => 1 + t1 * yz.1 + t2 * yz.2 + yz.1 * yz.1 + yz.2 * yz.2 = 0
  have hconic_mem : ∀ (t1 t2 : ZMod 11) (R' : Finset (Fin 3 → ZMod 11)),
      (∀ x ∈ R', (diagQuad11 ![0, 1, 1] ![0, t1, t2]).eval x = 0) →
      ∀ x ∈ R', (x 1, x 2) ∈ conic t1 t2 := by
    intro t1 t2 R' hR' x hx
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have h := hR' x hx; rw [diagQuad11_eval] at h
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, zero_mul, add_zero, one_mul] at h
    linear_combination h
  -- Split on the 11 values of r = b1*b1 + b2*b2 ∈ ZMod 11!
  have hr_cases : ∀ r : ZMod 11,
      r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 := by
    decide
  rcases hr_cases (b1 * b1 + b2 * b2) with hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr
  · exact hreduce 0 0 (by rw [hr]; decide) fun R' hR' hno0' =>
      elliptic_witness_2 R' hno0' (conic 0 0) (by decide) (hconic_mem 0 0 R' hR')
        (1, 3) (10, 8) (by decide) (by decide) (by decide) (by decide)
  · exact hreduce 0 1 (by rw [hr]; decide) fun R' hR' hno0' =>
      elliptic_witness_3 R' hno0' (conic 0 1) (by decide) (hconic_mem 0 1 R' hR')
        (1, 6) (2, 2) (8, 3) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact hreduce 1 1 (by rw [hr]; decide) fun R' hR' hno0' =>
      elliptic_witness_2 R' hno0' (conic 1 1) (by decide) (hconic_mem 1 1 R' hR')
        (4, 7) (7, 4) (by decide) (by decide) (by decide) (by decide)
  · exact hreduce 0 5 (by rw [hr]; decide) fun R' hR' hno0' =>
      elliptic_witness_4 R' hno0' (conic 0 5) (by decide) (hconic_mem 0 5 R' hR')
        (2, 1) (4, 8) (7, 8) (9, 5) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · -- r = 4: conic has only 1 point ≤ 11!
    exact hreduce 0 2 (by rw [hr]; decide) fun R' hR' hno0' =>
      card_le_111_of_free_x0_base_le_11 R' hno0' (conic 0 2) (by decide) (hconic_mem 0 2 R' hR')
  · exact hreduce 0 4 (by rw [hr]; decide) fun R' hR' hno0' =>
      elliptic_witness_3 R' hno0' (conic 0 4) (by decide) (hconic_mem 0 4 R' hR')
        (0, 4) (3, 2) (8, 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact hreduce 1 4 (by rw [hr]; decide) fun R' hR' hno0' =>
      elliptic_witness_2 R' hno0' (conic 1 4) (by decide) (hconic_mem 1 4 R' hR')
        (1, 8) (10, 3) (by decide) (by decide) (by decide) (by decide)
  · exact hreduce 2 5 (by rw [hr]; decide) fun R' hR' hno0' =>
      elliptic_witness_2 R' hno0' (conic 2 5) (by decide) (hconic_mem 2 5 R' hR')
        (3, 1) (8, 10) (by decide) (by decide) (by decide) (by decide)
  · exact hreduce 2 2 (by rw [hr]; decide) fun R' hR' hno0' =>
      elliptic_witness_2 R' hno0' (conic 2 2) (by decide) (hconic_mem 2 2 R' hR')
        (4, 7) (7, 4) (by decide) (by decide) (by decide) (by decide)
  · exact hreduce 0 3 (by rw [hr]; decide) fun R' hR' hno0' =>
      elliptic_witness_3 R' hno0' (conic 0 3) (by decide) (hconic_mem 0 3 R' hR')
        (0, 2) (1, 10) (10, 10) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact hreduce 1 3 (by rw [hr]; decide) fun R' hR' hno0' =>
      elliptic_witness_2 R' hno0' (conic 1 3) (by decide) (hconic_mem 1 3 R' hR')
        (3, 10) (8, 1) (by decide) (by decide) (by decide) (by decide)

/-! ### Part 4: 3D Householder Witt Reduction & Main Theorem `lemmaA_eleven_mult_free_le_111` -/

/-- Dual inner product for `d = (1, 1, d3)` over `ZMod 11` (`d3inv = d3⁻¹`). -/
def dotS11 (d3inv : ZMod 11) (u v : Fin 3 → ZMod 11) : ZMod 11 :=
  u 0 * v 0 + u 1 * v 1 + d3inv * u 2 * v 2

/-- Single 3D Householder reflection in `O_3(1, 1, d3)` mapping `b ↦ t` when `qS(b) = qS(t)` and `qS(b - t) ≠ 0`. -/
lemma householder3D_step {d3 d3inv : ZMod 11} (hd3 : d3 * d3inv = 1)
    {b t : Fin 3 → ZMod 11}
    (hnorm : dotS11 d3inv b b = dotS11 d3inv t t)
    (hqu : dotS11 d3inv (b - t) (b - t) ≠ 0) :
    ∃ T : (Fin 3 → ZMod 11) ≃ₗ[ZMod 11] (Fin 3 → ZMod 11),
      ∀ x : Fin 3 → ZMod 11, (diagQuad11 ![1, 1, d3] b).eval (T x) = (diagQuad11 ![1, 1, d3] t).eval x := by
  let u := b - t
  let q := dotS11 d3inv u u
  have hq : q ≠ 0 := hqu
  let c := (2 : ZMod 11) * q⁻¹
  have hc : c * q = 2 := by simp only [c, mul_assoc, inv_mul_cancel₀ hq, mul_one]
  let ux (x : Fin 3 → ZMod 11) : ZMod 11 := u 0 * x 0 + u 1 * x 1 + u 2 * x 2
  let T : (Fin 3 → ZMod 11) ≃ₗ[ZMod 11] (Fin 3 → ZMod 11) :=
    { toFun := fun x => ![x 0 - c * ux x * u 0, x 1 - c * ux x * u 1, x 2 - c * ux x * (d3inv * u 2)]
      invFun := fun x => ![x 0 - c * ux x * u 0, x 1 - c * ux x * u 1, x 2 - c * ux x * (d3inv * u 2)]
      map_add' := fun x y => by funext i; match i with | 0 => simp [ux]; ring | 1 => simp [ux]; ring | 2 => simp [ux]; ring
      map_smul' := fun s x => by funext i; match i with | 0 => simp [ux]; ring | 1 => simp [ux]; ring | 2 => simp [ux]; ring
      left_inv := fun x => by
        have hq_exp : c * (u 0 * u 0 + u 1 * u 1 + d3inv * u 2 * u 2) = 2 := hc
        funext i; match i with
        | 0 =>
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, ux]
          linear_combination (c * u 0 * ux x) * hq_exp
        | 1 =>
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, ux]
          linear_combination (c * u 1 * ux x) * hq_exp
        | 2 =>
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, ux]
          linear_combination (c * d3inv * u 2 * ux x) * hq_exp
      right_inv := fun x => by
        have hq_exp : c * (u 0 * u 0 + u 1 * u 1 + d3inv * u 2 * u 2) = 2 := hc
        funext i; match i with
        | 0 =>
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, ux]
          linear_combination (c * u 0 * ux x) * hq_exp
        | 1 =>
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, ux]
          linear_combination (c * u 1 * ux x) * hq_exp
        | 2 =>
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, ux]
          linear_combination (c * d3inv * u 2 * ux x) * hq_exp }
  refine ⟨T, fun x => ?_⟩
  have hdot : 2 * dotS11 d3inv b u = q := by
    simp only [q, dotS11, u, Pi.sub_apply] at hnorm ⊢; linear_combination hnorm
  have hc_dot : c * dotS11 d3inv b u = 1 := by
    have : 2 * (c * dotS11 d3inv b u) = 2 := by
      calc 2 * (c * dotS11 d3inv b u) = c * (2 * dotS11 d3inv b u) := by ring
        _ = c * q := by rw [hdot]
        _ = 2 := hc
    exact mul_left_cancel₀ (by decide : (2 : ZMod 11) ≠ 0) (by simpa using this)
  have hT0 : T x 0 = x 0 - c * ux x * u 0 := rfl
  have hT1 : T x 1 = x 1 - c * ux x * u 1 := rfl
  have hT2 : T x 2 = x 2 - c * ux x * (d3inv * u 2) := rfl
  rw [diagQuad11_eval, diagQuad11_eval, hT0, hT1, hT2]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, one_mul]
  have hq_exp : c * (u 0 * u 0 + u 1 * u 1 + d3inv * u 2 * u 2) = 2 := hc
  have hbu_exp : c * (b 0 * u 0 + b 1 * u 1 + d3inv * b 2 * u 2) = 1 := hc_dot
  have hux_exp : ux x = (b 0 - t 0) * x 0 + (b 1 - t 1) * x 1 + (b 2 - t 2) * x 2 := rfl
  have hu0 : u 0 = b 0 - t 0 := rfl
  have hu1 : u 1 = b 1 - t 1 := rfl
  have hu2 : u 2 = b 2 - t 2 := rfl
  linear_combination
    (c * (ux x) ^ 2) * hq_exp +
    (-2 * c * ux x * u 2 * x 2 + c ^ 2 * (ux x) ^ 2 * d3inv * u 2 ^ 2) * hd3 -
    (ux x) * hbu_exp +
    hux_exp - 2 * (x 0) * hu0 - 2 * (x 1) * hu1 - 2 * (x 2) * hu2

/-- Full 3D Householder orbit reduction for `(1, 1, d3)` (`d3 = 1` or `d3 = 2`):
reduces ANY `b : Fin 3 → ZMod 11` to a canonical representative `t` with the same `dotS11` norm
in at most 2 reflections (using `-I` or a fixed isotropic bridge `w₀` when `qS(b) = 0`). -/
lemma householder3D_reduce {d3 d3inv : ZMod 11} (hd3 : d3 * d3inv = 1)
    {b t w0 : Fin 3 → ZMod 11}
    (hnorm : dotS11 d3inv b b = dotS11 d3inv t t)
    (hw0 : dotS11 d3inv b b = 0 → dotS11 d3inv b t = 0 →
      dotS11 d3inv w0 w0 = 0 ∧ dotS11 d3inv b w0 ≠ 0 ∧ dotS11 d3inv t w0 ≠ 0) :
    ∃ T : (Fin 3 → ZMod 11) ≃ₗ[ZMod 11] (Fin 3 → ZMod 11),
      ∀ x : Fin 3 → ZMod 11, (diagQuad11 ![1, 1, d3] b).eval (T x) = (diagQuad11 ![1, 1, d3] t).eval x := by
  by_cases h1 : dotS11 d3inv (b - t) (b - t) ≠ 0
  · exact householder3D_step hd3 hnorm h1
  · push Not at h1
    by_cases h2 : dotS11 d3inv (b - (-t)) (b - (-t)) ≠ 0
    · have hnorm_neg : dotS11 d3inv b b = dotS11 d3inv (-t) (-t) := by
        rw [hnorm]; simp only [dotS11, Pi.neg_apply]; ring
      obtain ⟨T1, hT1⟩ := householder3D_step hd3 hnorm_neg h2
      let negE : (Fin 3 → ZMod 11) ≃ₗ[ZMod 11] (Fin 3 → ZMod 11) := LinearEquiv.neg (ZMod 11)
      refine ⟨negE.trans T1, fun x => ?_⟩
      change (diagQuad11 ![1, 1, d3] b).eval (T1 (-x)) = (diagQuad11 ![1, 1, d3] t).eval x
      rw [hT1 (-x)]
      simp only [diagQuad11_eval, Pi.neg_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; ring
    · push Not at h2
      -- Both qS(b - t) = 0 and qS(b + t) = 0 → qS(b) = qS(t) = dotS(b, t) = 0!
      have hqb0 : dotS11 d3inv b b = 0 := by
        have hsum : 4 * dotS11 d3inv b b =
            dotS11 d3inv (b - t) (b - t) + dotS11 d3inv (b - (-t)) (b - (-t)) +
            2 * (dotS11 d3inv b b - dotS11 d3inv t t) := by
          simp only [dotS11, Pi.sub_apply, Pi.neg_apply]; ring
        rw [h1, h2, ← hnorm, sub_self, mul_zero, add_zero, add_zero] at hsum
        exact (mul_eq_zero.mp hsum).resolve_left (by decide)
      have hbt0 : dotS11 d3inv b t = 0 := by
        have hdiff : 4 * dotS11 d3inv b t =
            dotS11 d3inv (b - (-t)) (b - (-t)) - dotS11 d3inv (b - t) (b - t) := by
          simp only [dotS11, Pi.sub_apply, Pi.neg_apply]; ring
        rw [h1, h2, sub_self] at hdiff
        exact (mul_eq_zero.mp hdiff).resolve_left (by decide)
      obtain ⟨hw0_q, hbw0, htw0⟩ := hw0 hqb0 hbt0
      have hbw_ne : dotS11 d3inv (b - w0) (b - w0) ≠ 0 := by
        have : dotS11 d3inv (b - w0) (b - w0) = -2 * dotS11 d3inv b w0 := by
          simp only [dotS11, Pi.sub_apply] at hqb0 hw0_q ⊢; linear_combination hqb0 + hw0_q
        rw [this]; exact mul_ne_zero (by decide) hbw0
      have hwt_ne : dotS11 d3inv (w0 - t) (w0 - t) ≠ 0 := by
        have hqt0 : dotS11 d3inv t t = 0 := hnorm.symm.trans hqb0
        have : dotS11 d3inv (w0 - t) (w0 - t) = -2 * dotS11 d3inv t w0 := by
          simp only [dotS11, Pi.sub_apply] at hqt0 hw0_q ⊢; linear_combination hqt0 + hw0_q
        rw [this]; exact mul_ne_zero (by decide) htw0
      obtain ⟨T1, hT1⟩ := householder3D_step hd3 (hqb0.trans hw0_q.symm) hbw_ne
      obtain ⟨T2, hT2⟩ := householder3D_step hd3 (hw0_q.trans (hnorm.symm.trans hqb0).symm) hwt_ne
      exact ⟨T2.trans T1, fun x => (hT1 (T2 x)).trans (hT2 x)⟩

/-- Helper: `no0` implies `no3` (no 3 distinct elements summing to 0). -/
lemma hno3_of_hno0 {R : Finset (Fin 3 → ZMod 11)}
    (hno0 : ∀ U : Finset (Fin 3 → ZMod 11), U ⊆ R → U.Nonempty → U.card ≤ 11 → ∑ x ∈ U, x ≠ 0) :
    ∀ x ∈ R, ∀ y ∈ R, ∀ z ∈ R, x ≠ y → x ≠ z → y ≠ z → x + y + z ≠ 0 := by
  intro x hx y hy z hz hxy hxz hyz hsum
  apply hno0 {x, y, z}
  · intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl <;> assumption
  · exact ⟨x, Finset.mem_insert_self _ _⟩
  · rw [Finset.card_insert_of_notMem (by simp [hxy, hxz]), Finset.card_pair hyz]; decide
  · rw [Finset.sum_insert (by simp [hxy, hxz]), Finset.sum_pair hyz]; linear_combination hsum

/-- Nondegenerate `(1, 1, 1)` case of Lemma A for all `b : Fin 3 → ZMod 11`. -/
lemma lemmaA_diag_111 (b : Fin 3 → ZMod 11) (R : Finset (Fin 3 → ZMod 11))
    (hRQ : ∀ x ∈ R, (diagQuad11 ![1, 1, 1] b).eval x = 0)
    (hno0 : ∀ U : Finset (Fin 3 → ZMod 11), U ⊆ R → U.Nonempty → U.card ≤ 11 → ∑ x ∈ U, x ≠ 0) :
    R.card ≤ 111 := by
  by_cases hb0 : b = 0
  · subst hb0
    have hRQ' : ∀ x ∈ R, (diagQuad11 ![(1 : ZMod 11), 1, 1] ![(0 : ZMod 11), 0, 0]).eval x = 0 := by
      intro x hx
      have h0 : (0 : Fin 3 → ZMod 11) = ![(0 : ZMod 11), 0, 0] := by funext i; match i with | 0 => rfl | 1 => rfl | 2 => rfl
      rw [← h0]; exact hRQ x hx
    exact card_le_111_of_tripleExcessCheck11 1 1 1 0 0 0 10 cert_111_0 R hRQ' (hno3_of_hno0 hno0)
  -- Helper for any nonzero norm r:
  have hcase : ∀ (t0 t1 t2 C : ℕ),
      tripleExcessCheck11 1 1 1 t0 t1 t2 C = true →
      dotS11 1 b b = dotS11 1 ![(t0 : ZMod 11), t1, t2] ![(t0 : ZMod 11), t1, t2] →
      (dotS11 1 b b = 0 → dotS11 1 b ![(t0 : ZMod 11), t1, t2] = 0 →
        dotS11 1 ![1, 1, 8] ![1, 1, 8] = 0 ∧ dotS11 1 b ![1, 1, 8] ≠ 0 ∧ dotS11 1 ![(t0 : ZMod 11), t1, t2] ![1, 1, 8] ≠ 0) →
      R.card ≤ 111 := by
    intro t0 t1 t2 C hcert hnorm hw0
    obtain ⟨T, hT⟩ := householder3D_reduce (d3 := 1) (d3inv := 1) (by decide) (w0 := ![1, 1, 8]) hnorm hw0
    exact lemmaA_transfer T hT R hRQ hno0 fun R' hR' hno0' =>
      card_le_111_of_tripleExcessCheck11 1 1 1 t0 t1 t2 C hcert R'
        (by intro x hx; simpa using hR' x hx) (hno3_of_hno0 hno0')
  have hr_cases : ∀ r : ZMod 11,
      r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 := by
    decide
  rcases hr_cases (dotS11 1 b b) with hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr
  · -- r = 0: rep t = (1, 1, 3), bridge w0 = (1, 1, 8)!
    refine hcase 1 1 3 22 cert_111_r0 (by rw [hr]; decide) (fun hqb hbt => ?_)
    refine ⟨by decide, ?_, by decide⟩
    -- From b0² + b1² + b2² = 0 and b0 + b1 + 3*b2 = 0, deduce b0 = 4*b2, b1 = 4*b2!
    simp only [dotS11, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, one_mul] at hqb hbt ⊢
    have hsq : 2 * ((b 1 - 4 * b 2) * (b 1 - 4 * b 2)) = 0 := by
      have h11 : (11 : ZMod 11) = 0 := by decide
      linear_combination hqb + (-b 0 + b 1 + 3 * b 2) * hbt + (-2 * b 1 * b 2 + 2 * b 2 * b 2) * h11
    have hb1 : b 1 = 4 * b 2 := sub_eq_zero.mp (mul_self_eq_zero.mp ((mul_eq_zero.mp hsq).resolve_left (by decide)))
    have hb0' : b 0 = 4 * b 2 := by
      have h11 : (11 : ZMod 11) = 0 := by decide
      linear_combination hbt - hb1 - b 2 * h11
    have hb2_ne : b 2 ≠ 0 := by
      intro h; apply hb0; funext i; match i with
      | 0 => rw [hb0', h, mul_zero]; rfl
      | 1 => rw [hb1, h, mul_zero]; rfl
      | 2 => exact h
    rw [hb0', hb1]
    have : 4 * b 2 * 1 + 4 * b 2 * 1 + b 2 * 8 = 5 * b 2 := by
      have h11 : (11 : ZMod 11) = 0 := by decide
      linear_combination b 2 * h11
    rw [this]; exact mul_ne_zero (by decide) hb2_ne
  · exact hcase 0 0 1 22 cert_111_r1 (by rw [hr]; decide) (fun h => by rw [hr] at h; exact absurd h (by decide))
  · exact hcase 0 1 1 22 cert_111_r2 (by rw [hr]; decide) (fun h => by rw [hr] at h; exact absurd h (by decide))
  · exact hcase 0 0 5 22 cert_111_r3 (by rw [hr]; decide) (fun h => by rw [hr] at h; exact absurd h (by decide))
  · exact hcase 0 0 2 22 cert_111_r4 (by rw [hr]; decide) (fun h => by rw [hr] at h; exact absurd h (by decide))
  · exact hcase 0 0 4 22 cert_111_r5 (by rw [hr]; decide) (fun h => by rw [hr] at h; exact absurd h (by decide))
  · exact hcase 0 1 4 22 cert_111_r6 (by rw [hr]; decide) (fun h => by rw [hr] at h; exact absurd h (by decide))
  · exact hcase 0 2 5 22 cert_111_r7 (by rw [hr]; decide) (fun h => by rw [hr] at h; exact absurd h (by decide))
  · exact hcase 0 2 2 22 cert_111_r8 (by rw [hr]; decide) (fun h => by rw [hr] at h; exact absurd h (by decide))
  · exact hcase 0 0 3 22 cert_111_r9 (by rw [hr]; decide) (fun h => by rw [hr] at h; exact absurd h (by decide))
  · exact hcase 0 1 3 22 cert_111_r10 (by rw [hr]; decide) (fun h => by rw [hr] at h; exact absurd h (by decide))

/-- Nondegenerate `(1, 1, 2)` case of Lemma A for all `b : Fin 3 → ZMod 11`. -/
lemma lemmaA_diag_112 (b : Fin 3 → ZMod 11) (R : Finset (Fin 3 → ZMod 11))
    (hRQ : ∀ x ∈ R, (diagQuad11 ![1, 1, 2] b).eval x = 0)
    (hno0 : ∀ U : Finset (Fin 3 → ZMod 11), U ⊆ R → U.Nonempty → U.card ≤ 11 → ∑ x ∈ U, x ≠ 0) :
    R.card ≤ 111 := by
  by_cases hb0 : b = 0
  · subst hb0
    have hRQ' : ∀ x ∈ R, (diagQuad11 ![(1 : ZMod 11), 1, 2] ![(0 : ZMod 11), 0, 0]).eval x = 0 := by
      intro x hx
      have h0 : (0 : Fin 3 → ZMod 11) = ![(0 : ZMod 11), 0, 0] := by funext i; match i with | 0 => rfl | 1 => rfl | 2 => rfl
      rw [← h0]; exact hRQ x hx
    exact card_le_111_of_tripleExcessCheck11 1 1 2 0 0 0 22 cert_112_0 R hRQ' (hno3_of_hno0 hno0)
  have hcase : ∀ (t0 t1 t2 C : ℕ),
      tripleExcessCheck11 1 1 2 t0 t1 t2 C = true →
      dotS11 6 b b = dotS11 6 ![(t0 : ZMod 11), t1, t2] ![(t0 : ZMod 11), t1, t2] →
      (dotS11 6 b b = 0 → dotS11 6 b ![(t0 : ZMod 11), t1, t2] = 0 →
        dotS11 6 ![0, 1, 8] ![0, 1, 8] = 0 ∧ dotS11 6 b ![0, 1, 8] ≠ 0 ∧ dotS11 6 ![(t0 : ZMod 11), t1, t2] ![0, 1, 8] ≠ 0) →
      R.card ≤ 111 := by
    intro t0 t1 t2 C hcert hnorm hw0
    obtain ⟨T, hT⟩ := householder3D_reduce (d3 := 2) (d3inv := 6) (by decide) (w0 := ![0, 1, 8]) hnorm hw0
    exact lemmaA_transfer T hT R hRQ hno0 fun R' hR' hno0' =>
      card_le_111_of_tripleExcessCheck11 1 1 2 t0 t1 t2 C hcert R'
        (by intro x hx; simpa using hR' x hx) (hno3_of_hno0 hno0')
  have hr_cases : ∀ r : ZMod 11,
      r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 := by
    decide
  rcases hr_cases (dotS11 6 b b) with hr | hr | hr | hr | hr | hr | hr | hr | hr | hr | hr
  · -- r = 0: rep t = (0, 1, 3), bridge w0 = (0, 1, 8)!
    refine hcase 0 1 3 22 cert_112_r0 (by rw [hr]; decide) (fun hqb hbt => ?_)
    refine ⟨by decide, ?_, by decide⟩
    simp only [dotS11, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, mul_zero, zero_add, mul_one] at hqb hbt ⊢
    have hb1 : b 1 = 4 * b 2 := by
      have h11 : (11 : ZMod 11) = 0 := by decide
      linear_combination hbt - 2 * b 2 * h11
    have hb0_sq : b 0 * b 0 = 0 := by
      have h11 : (11 : ZMod 11) = 0 := by decide
      rw [hb1] at hqb; linear_combination hqb - 2 * b 2 * b 2 * h11
    have hb0' : b 0 = 0 := mul_self_eq_zero.mp hb0_sq
    have hb2_ne : b 2 ≠ 0 := by
      intro h; apply hb0; funext i; match i with
      | 0 => exact hb0'
      | 1 => rw [hb1, h, mul_zero]; rfl
      | 2 => exact h
    rw [hb1]
    have : 4 * b 2 + 6 * b 2 * 8 = 8 * b 2 := by
      have h11 : (11 : ZMod 11) = 0 := by decide
      linear_combination 4 * b 2 * h11
    rw [this]; exact mul_ne_zero (by decide) hb2_ne
  · exact hcase 0 1 0 22 cert_112_r1 (by rw [hr]; decide) (fun h => by rw [hr] at h; exact absurd h (by decide))
  · exact hcase 0 0 2 22 cert_112_r2 (by rw [hr]; decide) (fun h => by rw [hr] at h; exact absurd h (by decide))
  · exact hcase 0 1 2 22 cert_112_r3 (by rw [hr]; decide) (fun h => by rw [hr] at h; exact absurd h (by decide))
  · exact hcase 0 2 0 22 cert_112_r4 (by rw [hr]; decide) (fun h => by rw [hr] at h; exact absurd h (by decide))
  · exact hcase 0 3 5 22 cert_112_r5 (by rw [hr]; decide) (fun h => by rw [hr] at h; exact absurd h (by decide))
  · exact hcase 0 0 1 22 cert_112_r6 (by rw [hr]; decide) (fun h => by rw [hr] at h; exact absurd h (by decide))
  · exact hcase 0 0 5 22 cert_112_r7 (by rw [hr]; decide) (fun h => by rw [hr] at h; exact absurd h (by decide))
  · exact hcase 0 0 4 22 cert_112_r8 (by rw [hr]; decide) (fun h => by rw [hr] at h; exact absurd h (by decide))
  · exact hcase 0 1 4 22 cert_112_r9 (by rw [hr]; decide) (fun h => by rw [hr] at h; exact absurd h (by decide))
  · exact hcase 0 0 3 22 cert_112_r10 (by rw [hr]; decide) (fun h => by rw [hr] at h; exact absurd h (by decide))

/-- Helper: `homogRank (diagQuad11 d b) ≤ 2` when `d = 0`. -/
lemma homogRank_diag_zero_le_two (b : Fin 3 → ZMod 11) :
    (diagQuad11 ![0, 0, 0] b).homogRank ≤ 2 := by
  set Q := diagQuad11 ![0, 0, 0] b
  let e0 : Fin 4 → ZMod 11 := Pi.single 0 1
  let v1 : Fin 4 → ZMod 11 := ![1, (2 : ZMod 11)⁻¹ * b 0, (2 : ZMod 11)⁻¹ * b 1, (2 : ZMod 11)⁻¹ * b 2]
  have hsub : LinearMap.range Q.homogMap ≤ Submodule.span (ZMod 11) ({e0, v1} : Set (Fin 4 → ZMod 11)) := by
    rintro _ ⟨X, rfl⟩
    have heq : Q.homogMap X =
        ((2 : ZMod 11)⁻¹ * (b 0 * X 1 + b 1 * X 2 + b 2 * X 3)) • e0 + (X 0) • v1 := by
      funext r; rcases r.eq_zero_or_eq_succ with rfl | ⟨i, rfl⟩
      · simp only [Q, QuadForm.homogMap, LinearMap.coe_mk, AddHom.coe_mk, Fin.sum_univ_succ,
          Fin.sum_univ_zero, QuadForm.homogMat, Fin.cases_zero, Fin.cases_succ, add_zero,
          diagQuad11, Pi.add_apply, Pi.smul_apply, smul_eq_mul, e0, v1, Pi.single_eq_same,
          Matrix.cons_val_zero]
        have h3 : (Fin.succ (2 : Fin 3)) = (3 : Fin 4) := rfl
        simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two, h3]
        ring
      · simp only [Q, QuadForm.homogMap, LinearMap.coe_mk, AddHom.coe_mk, Fin.sum_univ_succ,
          Fin.sum_univ_zero, QuadForm.homogMat, Fin.cases_zero, Fin.cases_succ, add_zero,
          diagQuad11, Pi.add_apply, Pi.smul_apply, smul_eq_mul, e0, v1,
          Pi.single_eq_of_ne (Fin.succ_ne_zero i)]
        match i with
        | 0 => simp; ring
        | 1 => simp; ring
        | 2 => simp; ring
    rw [heq]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
  have hle := Submodule.finrank_mono hsub
  have h2 := finrank_span_le_card (R := ZMod 11) ({e0, v1} : Set (Fin 4 → ZMod 11))
  have hc : ({e0, v1} : Set (Fin 4 → ZMod 11)).toFinset.card ≤ 2 := by
    simpa using Finset.card_le_two (a := e0) (b := v1)
  change Module.finrank (ZMod 11) (LinearMap.range Q.homogMap) ≤ 2
  exact (hle.trans h2).trans hc

/-- Helper: if `ker Q.homogMap` contains two linearly independent vectors `u, v`, then `homogRank Q ≤ 2`. -/
lemma homogRank_le_two_of_two_ker {Q : QuadForm 11} {u v : Fin 4 → ZMod 11}
    (hu : Q.homogMap u = 0) (hv : Q.homogMap v = 0)
    (hli : LinearIndependent (ZMod 11) (![u, v] : Fin 2 → Fin 4 → ZMod 11)) :
    Q.homogRank ≤ 2 := by
  have hsub : Submodule.span (ZMod 11) (Set.range (![u, v] : Fin 2 → Fin 4 → ZMod 11)) ≤ LinearMap.ker Q.homogMap := by
    rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact LinearMap.mem_ker.mpr hu
    · exact LinearMap.mem_ker.mpr hv
  have hle := Submodule.finrank_mono hsub
  rw [finrank_span_eq_card hli, Fintype.card_fin] at hle
  have hrn := LinearMap.finrank_range_add_finrank_ker Q.homogMap
  rw [Module.finrank_fin_fun] at hrn
  unfold QuadForm.homogRank; omega

/-- Helper: shear `x₀ ↦ b₀⁻¹(x₀ - b₁ x₁ - b₂ x₂)` turns `diagQuad11 ![0, d1, d2] ![b0, b1, b2]` (`b0 ≠ 0`)
into `diagQuad11 ![0, d1, d2] ![1, 0, 0]`. -/
lemma shear_x0_diag {d1 d2 b0 b1 b2 : ZMod 11} (hb0 : b0 ≠ 0) :
    ∃ T : (Fin 3 → ZMod 11) ≃ₗ[ZMod 11] (Fin 3 → ZMod 11),
      ∀ x : Fin 3 → ZMod 11,
        (diagQuad11 ![0, d1, d2] ![b0, b1, b2]).eval (T x) =
        (diagQuad11 ![0, d1, d2] ![1, 0, 0]).eval x := by
  let T : (Fin 3 → ZMod 11) ≃ₗ[ZMod 11] (Fin 3 → ZMod 11) :=
    { toFun := fun x => ![b0⁻¹ * (x 0 - b1 * x 1 - b2 * x 2), x 1, x 2]
      invFun := fun y => ![b0 * y 0 + b1 * y 1 + b2 * y 2, y 1, y 2]
      map_add' := fun x y => by funext i; match i with | 0 => simp; ring | 1 => simp | 2 => simp
      map_smul' := fun c x => by funext i; match i with | 0 => simp; ring | 1 => simp | 2 => simp
      left_inv := fun x => by
        funext i; match i with
        | 0 => simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
               rw [mul_inv_cancel_left₀ hb0]; ring
        | 1 => simp
        | 2 => simp
      right_inv := fun y => by
        funext i; match i with
        | 0 => simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
               field_simp [hb0]; ring
        | 1 => simp
        | 2 => simp }
  refine ⟨T, fun x => ?_⟩
  simp only [diagQuad11_eval, T, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, zero_mul, add_zero, one_mul]
  rw [← mul_assoc, mul_inv_cancel₀ hb0, one_mul]; ring

/-- Helper: every `c : ZMod 11` has `c = 0`, or `∃ s ≠ 0, c * s^2 = 1`, or `∃ s ≠ 0, c * s^2 = 2`. -/
lemma zmod11_sq_class (c : ZMod 11) :
    c = 0 ∨ (∃ s : ZMod 11, s ≠ 0 ∧ c * s * s = 1) ∨ (∃ s : ZMod 11, s ≠ 0 ∧ c * s * s = 2) := by
  fin_cases c
  · exact Or.inl rfl
  · exact Or.inr (Or.inl ⟨1, by decide, by decide⟩)
  · exact Or.inr (Or.inr ⟨1, by decide, by decide⟩)
  · exact Or.inr (Or.inl ⟨2, by decide, by decide⟩)
  · exact Or.inr (Or.inl ⟨6, by decide, by decide⟩)
  · exact Or.inr (Or.inl ⟨3, by decide, by decide⟩)
  · exact Or.inr (Or.inr ⟨2, by decide, by decide⟩)
  · exact Or.inr (Or.inr ⟨4, by decide, by decide⟩)
  · exact Or.inr (Or.inr ⟨6, by decide, by decide⟩)
  · exact Or.inr (Or.inl ⟨4, by decide, by decide⟩)
  · exact Or.inr (Or.inr ⟨3, by decide, by decide⟩)

/-- Helper: `2*y² + 2*z²` transforms to `u² + v²` via `[[7, 1], [10, 7]]` over `ZMod 11`. -/
lemma transform_22_to_11 :
    ∃ M : (Fin 2 → ZMod 11) ≃ₗ[ZMod 11] (Fin 2 → ZMod 11),
      ∀ u v : ZMod 11, 2 * (M ![u, v] 0) ^ 2 + 2 * (M ![u, v] 1) ^ 2 = u ^ 2 + v ^ 2 := by
  -- det [[7, 1], [10, 7]] = 49 - 10 = 39 ≡ 6 (mod 11), inv = 2, inverse = [[3, 9], [2, 3]]!
  let M : (Fin 2 → ZMod 11) ≃ₗ[ZMod 11] (Fin 2 → ZMod 11) :=
    { toFun := fun x => ![7 * x 0 + x 1, 10 * x 0 + 7 * x 1]
      invFun := fun y => ![3 * y 0 + 9 * y 1, 2 * y 0 + 3 * y 1]
      map_add' := fun x y => by funext i; match i with | 0 => simp; ring | 1 => simp; ring
      map_smul' := fun c x => by funext i; match i with | 0 => simp; ring | 1 => simp; ring
      left_inv := fun x => by
        have h11 : (11 : ZMod 11) = 0 := by decide
        funext i; match i with
        | 0 => simp; linear_combination (10 * x 0 + 6 * x 1) * h11
        | 1 => simp; linear_combination (4 * x 0 + 2 * x 1) * h11
      right_inv := fun y => by
        have h11 : (11 : ZMod 11) = 0 := by decide
        funext i; match i with
        | 0 => simp; linear_combination (2 * y 0 + 6 * y 1) * h11
        | 1 => simp; linear_combination (4 * y 0 + 10 * y 1) * h11 }
  refine ⟨M, fun u v => ?_⟩
  have h11 : (11 : ZMod 11) = 0 := by decide
  simp only [M, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  linear_combination (27 * u ^ 2 + 28 * u * v + 9 * v ^ 2) * h11

/-- Lemma A for any diagonal quadric `diagQuad11 ![d0, d1, d2] b` with `d_i ∈ {0, 1, 2}` and `homogRank ≥ 3`. -/
lemma lemmaA_diag_012 (d0 d1 d2 : ZMod 11)
    (hd0 : d0 = 0 ∨ d0 = 1 ∨ d0 = 2)
    (hd1 : d1 = 0 ∨ d1 = 1 ∨ d1 = 2)
    (hd2 : d2 = 0 ∨ d2 = 1 ∨ d2 = 2)
    (b : Fin 3 → ZMod 11)
    (hrk : 3 ≤ (diagQuad11 ![d0, d1, d2] b).homogRank)
    (R : Finset (Fin 3 → ZMod 11))
    (hRQ : ∀ x ∈ R, (diagQuad11 ![d0, d1, d2] b).eval x = 0)
    (hno0 : ∀ U : Finset (Fin 3 → ZMod 11), U ⊆ R → U.Nonempty → U.card ≤ 11 → ∑ x ∈ U, x ≠ 0) :
    R.card ≤ 111 := by
  -- Coordinate permutation helper: any permutation σ : Equiv.Perm (Fin 3) preserves Lemma A & homogRank!
  have hperm : ∀ (σ : Equiv.Perm (Fin 3)) (d' : Fin 3 → ZMod 11) (b' : Fin 3 → ZMod 11),
      (∀ x, (diagQuad11 d' b').eval (fun i => x (σ i)) =
        (diagQuad11 (fun i => d' (σ.symm i)) (fun i => b' (σ.symm i))).eval x) := by
    intro σ d' b' x
    unfold QuadForm.eval diagQuad11
    dsimp only
    have hlin : ∑ i : Fin 3, b' i * x (σ i) = ∑ j : Fin 3, b' (σ.symm j) * x j := by
      rw [← Equiv.sum_comp σ.symm]; simp
    have hqd : ∑ i : Fin 3, ∑ j : Fin 3, (if i = j then d' i else 0) * x (σ i) * x (σ j) =
        ∑ i : Fin 3, ∑ j : Fin 3, (if i = j then d' (σ.symm i) else 0) * x i * x j := by
      have h1 : ∀ f : Fin 3 → ZMod 11, ∀ y : Fin 3 → ZMod 11,
          ∑ i : Fin 3, ∑ j : Fin 3, (if i = j then f i else 0) * y i * y j = ∑ i : Fin 3, f i * y i * y i := by
        intro f y; apply Finset.sum_congr rfl; intro i _
        rw [Finset.sum_eq_single i]; · simp
        · intro j _ hji; simp [Ne.symm hji]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [h1, h1, ← Equiv.sum_comp σ.symm]; simp
    rw [hlin, hqd]
  -- Handle the 6 canonical sorted diagonal shapes!
  have h_00d : ∀ (dd : ZMod 11) (b' : Fin 3 → ZMod 11) (R' : Finset (Fin 3 → ZMod 11)),
      3 ≤ (diagQuad11 ![0, 0, dd] b').homogRank →
      (∀ x ∈ R', (diagQuad11 ![0, 0, dd] b').eval x = 0) →
      (∀ U : Finset (Fin 3 → ZMod 11), U ⊆ R' → U.Nonempty → U.card ≤ 11 → ∑ x ∈ U, x ≠ 0) →
      R'.card ≤ 111 := by
    intro dd b' R' hrk' hRQ' hno0'
    -- Either b' 0 ≠ 0 or b' 1 ≠ 0 (else ker contains e₁, e₂ → homogRank ≤ 2)!
    have hnz : b' 0 ≠ 0 ∨ b' 1 ≠ 0 := by
      by_contra h; push Not at h
      have hu : (diagQuad11 ![0, 0, dd] b').homogMap (Pi.single 1 1) = 0 := by
        funext r; simp only [QuadForm.homogMap, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
        rw [Finset.sum_eq_single (1 : Fin 4)]
        · rcases r.eq_zero_or_eq_succ with rfl | ⟨i, rfl⟩
          · change (2 : ZMod 11)⁻¹ * b' 0 * 1 = 0; simp [h.1]
          · change (if i = 0 then (![0, 0, dd] : Fin 3 → ZMod 11) i else 0) * 1 = 0
            match i with | 0 => simp | 1 => simp | 2 => simp
        · intro s _ hs; simp [Pi.single_eq_of_ne hs]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      have hv : (diagQuad11 ![0, 0, dd] b').homogMap (Pi.single 2 1) = 0 := by
        funext r; simp only [QuadForm.homogMap, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
        rw [Finset.sum_eq_single (2 : Fin 4)]
        · rcases r.eq_zero_or_eq_succ with rfl | ⟨i, rfl⟩
          · change (2 : ZMod 11)⁻¹ * b' 1 * 1 = 0; simp [h.2]
          · change (if i = 1 then (![0, 0, dd] : Fin 3 → ZMod 11) i else 0) * 1 = 0
            match i with | 0 => simp | 1 => simp | 2 => simp
        · intro s _ hs; simp [Pi.single_eq_of_ne hs]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      have hli : LinearIndependent (ZMod 11) (![(Pi.single 1 1 : Fin 4 → ZMod 11), Pi.single 2 1]) := by
        rw [Fintype.linearIndependent_iff]; intro g hg i
        rw [Fin.sum_univ_two] at hg
        fin_cases i
        · have := congrFun hg 1; simpa using this
        · have := congrFun hg 2; simpa using this
      have := homogRank_le_two_of_two_ker hu hv hli; omega
    -- Shear to ![1, 0, 0] (swapping coords 0 and 1 if b' 0 = 0), then coord 1 is free → swap 0↔1 → base size ≤ 11 → ≤ 110!
    have h_shear_free : ∀ (bb : Fin 3 → ZMod 11) (RR : Finset (Fin 3 → ZMod 11)), bb 0 ≠ 0 →
        (∀ x ∈ RR, (diagQuad11 ![0, 0, dd] bb).eval x = 0) →
        (∀ U : Finset (Fin 3 → ZMod 11), U ⊆ RR → U.Nonempty → U.card ≤ 11 → ∑ x ∈ U, x ≠ 0) →
        RR.card ≤ 111 := by
      intro bb RR hbb0 hRR hno
      have hbb_eq : bb = ![bb 0, bb 1, bb 2] := by funext i; match i with | 0 => rfl | 1 => rfl | 2 => rfl
      rw [hbb_eq] at hRR
      obtain ⟨Ts, hTs⟩ := shear_x0_diag (d1 := 0) (d2 := dd) (b1 := bb 1) (b2 := bb 2) hbb0
      apply lemmaA_transfer Ts hTs RR hRR hno
      intro R1 hR1 hno1
      -- Swap coords 0 and 1 so coord 0 is FREE (`1 + x1 + dd * x2^2 = 0`)!
      let Tsw : (Fin 3 → ZMod 11) ≃ₗ[ZMod 11] (Fin 3 → ZMod 11) :=
        { toFun := fun x => ![x 1, x 0, x 2], invFun := fun x => ![x 1, x 0, x 2]
          map_add' := fun x y => by funext i; match i with | 0 => simp | 1 => simp | 2 => simp
          map_smul' := fun c x => by funext i; match i with | 0 => simp | 1 => simp | 2 => simp
          left_inv := fun x => by funext i; match i with | 0 => simp | 1 => simp | 2 => simp
          right_inv := fun x => by funext i; match i with | 0 => simp | 1 => simp | 2 => simp }
      have hTsw : ∀ x, (diagQuad11 ![0, 0, dd] ![1, 0, 0]).eval (Tsw x) = (diagQuad11 ![0, 0, dd] ![0, 1, 0]).eval x := by
        intro x; simp [diagQuad11_eval, Tsw]
      apply lemmaA_transfer Tsw hTsw R1 hR1 hno1
      intro R2 hR2 hno2
      let B : Finset (ZMod 11 × ZMod 11) := (Finset.univ : Finset (ZMod 11)).image fun z => (-1 - dd * z * z, z)
      have hB : B.card ≤ 11 := Finset.card_image_le.trans (by rw [Finset.card_univ, ZMod.card])
      refine card_le_111_of_free_x0_base_le_11 R2 hno2 B hB (fun x hx => ?_)
      refine Finset.mem_image.mpr ⟨x 2, Finset.mem_univ _, ?_⟩
      have h := hR2 x hx; rw [diagQuad11_eval] at h
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, zero_mul, add_zero, one_mul] at h
      exact Prod.ext (by linear_combination -h) rfl
    rcases hnz with hb0 | hb1
    · exact h_shear_free b' R' hb0 hRQ' hno0'
    · let Tsw : (Fin 3 → ZMod 11) ≃ₗ[ZMod 11] (Fin 3 → ZMod 11) :=
        { toFun := fun x => ![x 1, x 0, x 2], invFun := fun x => ![x 1, x 0, x 2]
          map_add' := fun x y => by funext i; match i with | 0 => simp | 1 => simp | 2 => simp
          map_smul' := fun c x => by funext i; match i with | 0 => simp | 1 => simp | 2 => simp
          left_inv := fun x => by funext i; match i with | 0 => simp | 1 => simp | 2 => simp
          right_inv := fun x => by funext i; match i with | 0 => simp | 1 => simp | 2 => simp }
      have hTsw : ∀ x, (diagQuad11 ![0, 0, dd] b').eval (Tsw x) = (diagQuad11 ![0, 0, dd] ![b' 1, b' 0, b' 2]).eval x := by
        intro x; simp [diagQuad11_eval, Tsw]; ring
      exact lemmaA_transfer Tsw hTsw R' hRQ' hno0' fun R1 hR1 hno1 =>
        h_shear_free ![b' 1, b' 0, b' 2] R1 (by simpa using hb1) hR1 hno1
  have h_011 : ∀ (b' : Fin 3 → ZMod 11) (R' : Finset (Fin 3 → ZMod 11)),
      (∀ x ∈ R', (diagQuad11 ![0, 1, 1] b').eval x = 0) →
      (∀ U : Finset (Fin 3 → ZMod 11), U ⊆ R' → U.Nonempty → U.card ≤ 11 → ∑ x ∈ U, x ≠ 0) →
      R'.card ≤ 111 := by
    intro b' R' hRQ' hno0'
    have hbb_eq : b' = ![b' 0, b' 1, b' 2] := by funext i; match i with | 0 => rfl | 1 => rfl | 2 => rfl
    rw [hbb_eq] at hRQ'
    by_cases hb0 : b' 0 = 0
    · rw [hb0] at hRQ'; exact elliptic_cylinder_canon_le_111 (b' 1) (b' 2) R' hRQ' hno0'
    · obtain ⟨Ts, hTs⟩ := shear_x0_diag (d1 := 1) (d2 := 1) (b1 := b' 1) (b2 := b' 2) hb0
      exact lemmaA_transfer Ts hTs R' hRQ' hno0' fun R1 hR1 hno1 =>
        card_le_111_of_tripleExcessCheck11 0 1 1 1 0 0 22 cert_parab_1 R1
          (by intro x hx; simpa using hR1 x hx) (hno3_of_hno0 hno1)
  have h_012 : ∀ (b' : Fin 3 → ZMod 11) (R' : Finset (Fin 3 → ZMod 11)),
      3 ≤ (diagQuad11 ![0, 1, 2] b').homogRank →
      (∀ x ∈ R', (diagQuad11 ![0, 1, 2] b').eval x = 0) →
      (∀ U : Finset (Fin 3 → ZMod 11), U ⊆ R' → U.Nonempty → U.card ≤ 11 → ∑ x ∈ U, x ≠ 0) →
      R'.card ≤ 111 := by
    intro b' R' hrk' hRQ' hno0'
    have hbb_eq : b' = ![b' 0, b' 1, b' 2] := by funext i; match i with | 0 => rfl | 1 => rfl | 2 => rfl
    by_cases hb0 : b' 0 = 0
    · -- Hyperbolic cylinder: γ = 1 - 3*(b1^2) - 7*(b2^2) ≠ 0 (else homogRank ≤ 2), so conic has 10 pts ≤ 11!
      have hγ : 1 + 8 * b' 1 * b' 1 + 4 * b' 2 * b' 2 ≠ 0 := by
        intro hγ0
        let x₀ : Fin 3 → ZMod 11 := ![0, 5 * b' 1, 8 * b' 2]
        have h11 : (11 : ZMod 11) = 0 := by decide
        have heval0 : (diagQuad11 ![0, 1, 2] b').eval x₀ = 0 := by
          simp only [diagQuad11_eval, x₀, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.head_cons, Matrix.tail_cons, hb0, zero_mul, add_zero, one_mul]
          linear_combination hγ0 + (2 * b' 1 ^ 2 + 12 * b' 2 ^ 2) * h11
        have hgrad0 : (diagQuad11 ![0, 1, 2] b').grad x₀ = 0 := by
          funext i; match i with
          | 0 => simp [QuadForm.grad, diagQuad11, hb0]
          | 1 => simp [QuadForm.grad, diagQuad11, x₀]; linear_combination b' 1 * h11
          | 2 => simp [QuadForm.grad, diagQuad11, x₀]; linear_combination 3 * b' 2 * h11
        have hu : (diagQuad11 ![0, 1, 2] b').homogMap ![1, x₀ 0, x₀ 1, x₀ 2] = 0 :=
          ((diagQuad11 ![0, 1, 2] b').homogMap_eq_zero_iff (by decide) x₀).mpr ⟨heval0, hgrad0⟩
        have hv : (diagQuad11 ![0, 1, 2] b').homogMap (Pi.single 1 1) = 0 := by
          funext r; simp only [QuadForm.homogMap, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
          rw [Finset.sum_eq_single (1 : Fin 4)]
          · rcases r.eq_zero_or_eq_succ with rfl | ⟨i, rfl⟩
            · change (2 : ZMod 11)⁻¹ * b' 0 * 1 = 0; simp [hb0]
            · change (if i = 0 then (![0, 1, 2] : Fin 3 → ZMod 11) i else 0) * 1 = 0
              match i with | 0 => simp | 1 => simp | 2 => simp
          · intro s _ hs; simp [Pi.single_eq_of_ne hs]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        have hli : LinearIndependent (ZMod 11) (![![1, x₀ 0, x₀ 1, x₀ 2], (Pi.single 1 1 : Fin 4 → ZMod 11)]) := by
          rw [Fintype.linearIndependent_iff]; intro g hg i
          rw [Fin.sum_univ_two] at hg
          have hg0 : g 0 = 0 := by have := congrFun hg 0; simpa using this
          fin_cases i
          · exact hg0
          · have := congrFun hg 1; simpa [hg0] using this
        have := homogRank_le_two_of_two_ker hu hv hli; omega
      -- Since 1 + b1*y + b2*z + y^2 + 2*z^2 = (y + 6*b1)^2 - 9*(z + 3*b2)^2 + γ = u * v + γ:
      -- u * v = -γ ≠ 0 has ONLY 10 solutions (y, z) (since u ≠ 0 determines v = -γ * u⁻¹ uniquely)!
      let B : Finset (ZMod 11 × ZMod 11) :=
        Finset.univ.filter fun yz => 1 + b' 1 * yz.1 + b' 2 * yz.2 + yz.1 * yz.1 + 2 * yz.2 * yz.2 = 0
      have hB_le : B.card ≤ 11 := by
        let γ := 1 + 8 * b' 1 * b' 1 + 4 * b' 2 * b' 2
        let f : ZMod 11 → ZMod 11 × ZMod 11 := fun u =>
          let v := -γ * u⁻¹
          (6 * (u + v) - 6 * b' 1, 2 * (v - u) - 3 * b' 2)
        have hsub : B ⊆ (Finset.univ : Finset (ZMod 11)).image f := by
          intro yz hyz
          have heq := (Finset.mem_filter.mp hyz).2
          have h11 : (11 : ZMod 11) = 0 := by decide
          let u := (yz.1 + 6 * b' 1) - 3 * (yz.2 + 3 * b' 2)
          let v := (yz.1 + 6 * b' 1) + 3 * (yz.2 + 3 * b' 2)
          have huv : u * v = -γ := by
            simp only [u, v, γ]
            linear_combination heq + (b' 1 * yz.1 + 4 * b' 1 ^ 2 - 5 * b' 2 * yz.2 - 7 * b' 2 ^ 2 - yz.2 ^ 2) * h11
          have hu_ne : u ≠ 0 := by
            intro hu0; rw [hu0, zero_mul] at huv; exact hγ (neg_eq_zero.mp huv.symm)
          have hv_eq : v = -γ * u⁻¹ := by rw [← huv]; field_simp [hu_ne]
          refine Finset.mem_image.mpr ⟨u, Finset.mem_univ _, ?_⟩
          ext
          · simp only [f, ← hv_eq, u, v]; linear_combination (yz.1 + 6 * b' 1) * h11
          · simp only [f, ← hv_eq, u, v]; linear_combination (yz.2 + 3 * b' 2) * h11
        exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by rw [Finset.card_univ, ZMod.card]))
      refine card_le_111_of_free_x0_base_le_11 R' hno0' B hB_le (fun x hx => ?_)
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have h := hRQ' x hx; rw [diagQuad11_eval] at h
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, hb0, zero_mul, add_zero, one_mul] at h
      linear_combination h
    · rw [hbb_eq] at hRQ'
      obtain ⟨Ts, hTs⟩ := shear_x0_diag (d1 := 1) (d2 := 2) (b1 := b' 1) (b2 := b' 2) hb0
      exact lemmaA_transfer Ts hTs R' hRQ' hno0' fun R1 hR1 hno1 =>
        card_le_111_of_tripleExcessCheck11 0 1 2 1 0 0 22 cert_parab_2 R1
          (by intro x hx; simpa using hR1 x hx) (hno3_of_hno0 hno1)
  -- Helper: reduce (d0, 2, 2) to (d0, 1, 1) using transform_22_to_11!
  have h_d22 : ∀ (d0' : ZMod 11) (b' : Fin 3 → ZMod 11) (R' : Finset (Fin 3 → ZMod 11)),
      (∀ x ∈ R', (diagQuad11 ![d0', 2, 2] b').eval x = 0) →
      (∀ U : Finset (Fin 3 → ZMod 11), U ⊆ R' → U.Nonempty → U.card ≤ 11 → ∑ x ∈ U, x ≠ 0) →
      (∀ (b'' : Fin 3 → ZMod 11) (R'' : Finset (Fin 3 → ZMod 11)),
        (∀ x ∈ R'', (diagQuad11 ![d0', 1, 1] b'').eval x = 0) →
        (∀ U : Finset (Fin 3 → ZMod 11), U ⊆ R'' → U.Nonempty → U.card ≤ 11 → ∑ x ∈ U, x ≠ 0) →
        R''.card ≤ 111) → R'.card ≤ 111 := by
    intro d0' b' R' hRQ' hno0' hgoal
    obtain ⟨M, hM⟩ := transform_22_to_11
    let T : (Fin 3 → ZMod 11) ≃ₗ[ZMod 11] (Fin 3 → ZMod 11) :=
      { toFun := fun x => ![x 0, M ![x 1, x 2] 0, M ![x 1, x 2] 1]
        invFun := fun y => ![y 0, M.symm ![y 1, y 2] 0, M.symm ![y 1, y 2] 1]
        map_add' := fun x y => by
          have hadd : (![x 1 + y 1, x 2 + y 2] : Fin 2 → ZMod 11) = ![x 1, x 2] + ![y 1, y 2] := by
            funext j; fin_cases j <;> simp
          funext i; match i with
          | 0 => simp
          | 1 => simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Pi.add_apply]; rw [hadd, map_add]; rfl
          | 2 => simp only [Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Pi.add_apply]; rw [hadd, map_add]; rfl
        map_smul' := fun c x => by
          have hsm : (![c • x 1, c • x 2] : Fin 2 → ZMod 11) = c • ![x 1, x 2] := by
            funext j; fin_cases j <;> simp
          funext i; match i with
          | 0 => simp
          | 1 => simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Pi.smul_apply, RingHom.id_apply]; rw [hsm, map_smul]; rfl
          | 2 => simp only [Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Pi.smul_apply, RingHom.id_apply]; rw [hsm, map_smul]; rfl
        left_inv := fun x => by
          have heq : ![M ![x 1, x 2] 0, M ![x 1, x 2] 1] = M ![x 1, x 2] := by
            funext j; fin_cases j <;> rfl
          funext i; match i with
          | 0 => simp
          | 1 => simp [heq]
          | 2 => simp [heq]
        right_inv := fun y => by
          have heq : ![M.symm ![y 1, y 2] 0, M.symm ![y 1, y 2] 1] = M.symm ![y 1, y 2] := by
            funext j; fin_cases j <;> rfl
          funext i; match i with
          | 0 => simp
          | 1 => simp [heq]
          | 2 => simp [heq] }
    let b'' : Fin 3 → ZMod 11 := ![b' 0,
      b' 1 * M ![1, 0] 0 + b' 2 * M ![1, 0] 1,
      b' 1 * M ![0, 1] 0 + b' 2 * M ![0, 1] 1]
    apply lemmaA_transfer T _ R' hRQ' hno0' (hgoal b'')
    intro x
    have hlin : M ![x 1, x 2] = x 1 • M ![1, 0] + x 2 • M ![0, 1] := by
      have : (![x 1, x 2] : Fin 2 → ZMod 11) = x 1 • ![1, 0] + x 2 • ![0, 1] := by
        funext j; fin_cases j <;> simp
      rw [this, map_add, map_smul, map_smul]
    have hq := hM (x 1) (x 2)
    simp only [diagQuad11_eval, T, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, b'', one_mul]
    have h0' := congrFun hlin 0; have h1' := congrFun hlin 1
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h0' h1'
    linear_combination hq + b' 1 * h0' + b' 2 * h1'
  -- Helper to permute coordinates of diagQuad11 ![a, b, c] to any permutation σ!
  have hswap01 : ∀ (a c e : ZMod 11) (b' : Fin 3 → ZMod 11) (R' : Finset (Fin 3 → ZMod 11)),
      3 ≤ (diagQuad11 ![a, c, e] b').homogRank →
      (∀ x ∈ R', (diagQuad11 ![a, c, e] b').eval x = 0) →
      (∀ U : Finset (Fin 3 → ZMod 11), U ⊆ R' → U.Nonempty → U.card ≤ 11 → ∑ x ∈ U, x ≠ 0) →
      (∀ (b'' : Fin 3 → ZMod 11) (R'' : Finset (Fin 3 → ZMod 11)),
        3 ≤ (diagQuad11 ![c, a, e] b'').homogRank →
        (∀ x ∈ R'', (diagQuad11 ![c, a, e] b'').eval x = 0) →
        (∀ U : Finset (Fin 3 → ZMod 11), U ⊆ R'' → U.Nonempty → U.card ≤ 11 → ∑ x ∈ U, x ≠ 0) →
        R''.card ≤ 111) → R'.card ≤ 111 := by
    intro a c e b' R' hrk' hRQ' hno0' hgoal
    let T : (Fin 3 → ZMod 11) ≃ₗ[ZMod 11] (Fin 3 → ZMod 11) :=
      { toFun := fun x => ![x 1, x 0, x 2], invFun := fun x => ![x 1, x 0, x 2]
        map_add' := fun x y => by funext i; match i with | 0 => simp | 1 => simp | 2 => simp
        map_smul' := fun s x => by funext i; match i with | 0 => simp | 1 => simp | 2 => simp
        left_inv := fun x => by funext i; match i with | 0 => simp | 1 => simp | 2 => simp
        right_inv := fun x => by funext i; match i with | 0 => simp | 1 => simp | 2 => simp }
    have hT : ∀ x, (diagQuad11 ![a, c, e] b').eval (T x) = (diagQuad11 ![c, a, e] ![b' 1, b' 0, b' 2]).eval x := by
      intro x; simp [diagQuad11_eval, T]; ring
    exact lemmaA_transfer T hT R' hRQ' hno0' fun R'' hR'' hno'' =>
      hgoal _ R'' (by rw [homogRank_eq_of_eval_comp T hT]; exact hrk') hR'' hno''
  have hswap12 : ∀ (a c e : ZMod 11) (b' : Fin 3 → ZMod 11) (R' : Finset (Fin 3 → ZMod 11)),
      3 ≤ (diagQuad11 ![a, c, e] b').homogRank →
      (∀ x ∈ R', (diagQuad11 ![a, c, e] b').eval x = 0) →
      (∀ U : Finset (Fin 3 → ZMod 11), U ⊆ R' → U.Nonempty → U.card ≤ 11 → ∑ x ∈ U, x ≠ 0) →
      (∀ (b'' : Fin 3 → ZMod 11) (R'' : Finset (Fin 3 → ZMod 11)),
        3 ≤ (diagQuad11 ![a, e, c] b'').homogRank →
        (∀ x ∈ R'', (diagQuad11 ![a, e, c] b'').eval x = 0) →
        (∀ U : Finset (Fin 3 → ZMod 11), U ⊆ R'' → U.Nonempty → U.card ≤ 11 → ∑ x ∈ U, x ≠ 0) →
        R''.card ≤ 111) → R'.card ≤ 111 := by
    intro a c e b' R' hrk' hRQ' hno0' hgoal
    let T : (Fin 3 → ZMod 11) ≃ₗ[ZMod 11] (Fin 3 → ZMod 11) :=
      { toFun := fun x => ![x 0, x 2, x 1], invFun := fun x => ![x 0, x 2, x 1]
        map_add' := fun x y => by funext i; match i with | 0 => simp | 1 => simp | 2 => simp
        map_smul' := fun s x => by funext i; match i with | 0 => simp | 1 => simp | 2 => simp
        left_inv := fun x => by funext i; match i with | 0 => simp | 1 => simp | 2 => simp
        right_inv := fun x => by funext i; match i with | 0 => simp | 1 => simp | 2 => simp }
    have hT : ∀ x, (diagQuad11 ![a, c, e] b').eval (T x) = (diagQuad11 ![a, e, c] ![b' 0, b' 2, b' 1]).eval x := by
      intro x; simp [diagQuad11_eval, T]; ring
    exact lemmaA_transfer T hT R' hRQ' hno0' fun R'' hR'' hno'' =>
      hgoal _ R'' (by rw [homogRank_eq_of_eval_comp T hT]; exact hrk') hR'' hno''
  have hswap02 : ∀ (a c e : ZMod 11) (b' : Fin 3 → ZMod 11) (R' : Finset (Fin 3 → ZMod 11)),
      3 ≤ (diagQuad11 ![a, c, e] b').homogRank →
      (∀ x ∈ R', (diagQuad11 ![a, c, e] b').eval x = 0) →
      (∀ U : Finset (Fin 3 → ZMod 11), U ⊆ R' → U.Nonempty → U.card ≤ 11 → ∑ x ∈ U, x ≠ 0) →
      (∀ (b'' : Fin 3 → ZMod 11) (R'' : Finset (Fin 3 → ZMod 11)),
        3 ≤ (diagQuad11 ![e, c, a] b'').homogRank →
        (∀ x ∈ R'', (diagQuad11 ![e, c, a] b'').eval x = 0) →
        (∀ U : Finset (Fin 3 → ZMod 11), U ⊆ R'' → U.Nonempty → U.card ≤ 11 → ∑ x ∈ U, x ≠ 0) →
        R''.card ≤ 111) → R'.card ≤ 111 := by
    intro a c e b' R' hrk' hRQ' hno0' hgoal
    let T : (Fin 3 → ZMod 11) ≃ₗ[ZMod 11] (Fin 3 → ZMod 11) :=
      { toFun := fun x => ![x 2, x 1, x 0], invFun := fun x => ![x 2, x 1, x 0]
        map_add' := fun x y => by funext i; match i with | 0 => simp | 1 => simp | 2 => simp
        map_smul' := fun s x => by funext i; match i with | 0 => simp | 1 => simp | 2 => simp
        left_inv := fun x => by funext i; match i with | 0 => simp | 1 => simp | 2 => simp
        right_inv := fun x => by funext i; match i with | 0 => simp | 1 => simp | 2 => simp }
    have hT : ∀ x, (diagQuad11 ![a, c, e] b').eval (T x) = (diagQuad11 ![e, c, a] ![b' 2, b' 1, b' 0]).eval x := by
      intro x; simp [diagQuad11_eval, T]; ring
    exact lemmaA_transfer T hT R' hRQ' hno0' fun R'' hR'' hno'' =>
      hgoal _ R'' (by rw [homogRank_eq_of_eval_comp T hT]; exact hrk') hR'' hno''
  -- Dispatch all 27 triples (d0, d1, d2) ∈ {0, 1, 2}^3!
  rcases hd0 with rfl | rfl | rfl <;> rcases hd1 with rfl | rfl | rfl <;> rcases hd2 with rfl | rfl | rfl
  · exact absurd (hrk.trans (homogRank_diag_zero_le_two b)) (by decide)
  · exact h_00d 1 b R hrk hRQ hno0
  · exact h_00d 2 b R hrk hRQ hno0
  · exact hswap12 0 1 0 b R hrk hRQ hno0 fun b' R' hrk' hR' hno' => h_00d 1 b' R' hrk' hR' hno'
  · exact h_011 b R hRQ hno0
  · exact h_012 b R hrk hRQ hno0
  · exact hswap12 0 2 0 b R hrk hRQ hno0 fun b' R' hrk' hR' hno' => h_00d 2 b' R' hrk' hR' hno'
  · exact hswap12 0 2 1 b R hrk hRQ hno0 fun b' R' hrk' hR' hno' => h_012 b' R' hrk' hR' hno'
  · exact h_d22 0 b R hRQ hno0 h_011
  · exact hswap02 1 0 0 b R hrk hRQ hno0 fun b' R' hrk' hR' hno' => h_00d 1 b' R' hrk' hR' hno'
  · exact hswap01 1 0 1 b R hrk hRQ hno0 fun b' R' _ hR' hno' => h_011 b' R' hR' hno'
  · exact hswap01 1 0 2 b R hrk hRQ hno0 fun b' R' hrk' hR' hno' => h_012 b' R' hrk' hR' hno'
  · exact hswap02 1 1 0 b R hrk hRQ hno0 fun b' R' _ hR' hno' => h_011 b' R' hR' hno'
  · exact lemmaA_diag_111 b R hRQ hno0
  · exact lemmaA_diag_112 b R hRQ hno0
  · exact hswap02 1 2 0 b R hrk hRQ hno0 fun b' R' hrk' hR' hno' =>
      hswap12 0 2 1 b' R' hrk' hR' hno' fun b'' R'' hrk'' hR'' hno'' => h_012 b'' R'' hrk'' hR'' hno''
  · exact hswap12 1 2 1 b R hrk hRQ hno0 fun b' R' _ hR' hno' => lemmaA_diag_112 b' R' hR' hno'
  · exact h_d22 1 b R hRQ hno0 lemmaA_diag_111
  · exact hswap02 2 0 0 b R hrk hRQ hno0 fun b' R' hrk' hR' hno' => h_00d 2 b' R' hrk' hR' hno'
  · exact hswap01 2 0 1 b R hrk hRQ hno0 fun b' R' hrk' hR' hno' =>
      hswap12 0 2 1 b' R' hrk' hR' hno' fun b'' R'' hrk'' hR'' hno'' => h_012 b'' R'' hrk'' hR'' hno''
  · exact hswap01 2 0 2 b R hrk hRQ hno0 fun b' R' _ hR' hno' => h_d22 0 b' R' hR' hno' h_011
  · exact hswap02 2 1 0 b R hrk hRQ hno0 fun b' R' hrk' hR' hno' => h_012 b' R' hrk' hR' hno'
  · exact hswap02 2 1 1 b R hrk hRQ hno0 fun b' R' _ hR' hno' => lemmaA_diag_112 b' R' hR' hno'
  · exact hswap01 2 1 2 b R hrk hRQ hno0 fun b' R' _ hR' hno' => h_d22 1 b' R' hR' hno' lemmaA_diag_111
  · exact hswap02 2 2 0 b R hrk hRQ hno0 fun b' R' _ hR' hno' => h_d22 0 b' R' hR' hno' h_011
  · exact hswap02 2 2 1 b R hrk hRQ hno0 fun b' R' _ hR' hno' => h_d22 1 b' R' hR' hno' lemmaA_diag_111
  · exact h_d22 2 b R hRQ hno0 fun b' R' hR' hno' => by
      let T : (Fin 3 → ZMod 11) ≃ₗ[ZMod 11] (Fin 3 → ZMod 11) :=
        { toFun := fun x => ![x 2, x 1, x 0], invFun := fun x => ![x 2, x 1, x 0]
          map_add' := fun x y => by funext i; match i with | 0 => simp | 1 => simp | 2 => simp
          map_smul' := fun s x => by funext i; match i with | 0 => simp | 1 => simp | 2 => simp
          left_inv := fun x => by funext i; match i with | 0 => simp | 1 => simp | 2 => simp
          right_inv := fun x => by funext i; match i with | 0 => simp | 1 => simp | 2 => simp }
      have hT : ∀ x, (diagQuad11 ![2, 1, 1] b').eval (T x) = (diagQuad11 ![1, 1, 2] ![b' 2, b' 1, b' 0]).eval x := by
        intro x; simp [diagQuad11_eval, T]; ring
      exact lemmaA_transfer T hT R' hR' hno' fun R'' hR'' hno'' => lemmaA_diag_112 _ R'' hR'' hno''

/-- **Lemma A over `𝔽_11`:**
Every multiplicity-free subset `R` of a quadric `Q(x) = 0` in `𝔽_11^3` with `Q(0) = 1`
and `homogRank Q ≥ 3` having no nonempty zero-sum subset of size `≤ 11` satisfies `|R| ≤ 111`. -/
theorem lemmaA_eleven_mult_free_le_111
    (Q : QuadForm 11) (hQ0 : Q.q0 = 1) (hrk : 3 ≤ Q.homogRank)
    (R : Finset (Fin 3 → ZMod 11))
    (hRQ : ∀ x ∈ R, Q.eval x = 0)
    (hno0 : ∀ U : Finset (Fin 3 → ZMod 11), U ⊆ R → U.Nonempty → U.card ≤ 11 → ∑ x ∈ U, x ≠ 0) :
    R.card ≤ 111 := by
  -- Step 1: Diagonalize the 3×3 symmetric quadratic part Q.A via exists_diag_basis_symm!
  obtain ⟨Td, d, hTd⟩ := exists_diag_basis_symm (p := 11) (by decide) 3 Q.A Q.symm
  let b1 : Fin 3 → ZMod 11 := fun k => ∑ i : Fin 3, Q.b i * Td (Pi.single k 1) i
  have hQ_Td : ∀ x : Fin 3 → ZMod 11, Q.eval (Td x) = (diagQuad11 d b1).eval x := by
    intro x
    have hx_decomp : x = x 0 • Pi.single 0 1 + x 1 • Pi.single 1 1 + x 2 • Pi.single 2 1 := by
      funext i; match i with | 0 => simp | 1 => simp | 2 => simp
    have hTdx : Td x = x 0 • Td (Pi.single 0 1) + x 1 • Td (Pi.single 1 1) + x 2 • Td (Pi.single 2 1) := by
      conv_lhs => rw [hx_decomp]
      rw [map_add, map_add, map_smul, map_smul, map_smul]
    have hlin : ∑ i : Fin 3, Q.b i * Td x i = ∑ k : Fin 3, b1 k * x k := by
      rw [hTdx]
      simp only [b1, Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hqd : ∑ i : Fin 3, ∑ j : Fin 3, Q.A i j * Td x i * Td x j = ∑ i : Fin 3, d i * x i * x i := hTd x x
    conv_lhs => unfold QuadForm.eval
    rw [hQ0, hlin, hqd, diagQuad11_eval]
    simp only [Fin.sum_univ_three]; ring
  apply lemmaA_transfer Td hQ_Td R hRQ hno0
  intro R1 hR1 hno1
  have hrk1 : 3 ≤ (diagQuad11 d b1).homogRank := by
    rw [homogRank_eq_of_eval_comp Td hQ_Td]; exact hrk
  -- Step 2: Scale each coordinate i by s_i ≠ 0 so d_i * s_i^2 ∈ {0, 1, 2}!
  have hscale_coord : ∀ c : ZMod 11, ∃ s : ZMod 11, s ≠ 0 ∧ (c * s * s = 0 ∨ c * s * s = 1 ∨ c * s * s = 2) := by
    intro c
    rcases zmod11_sq_class c with rfl | ⟨s, hs, h1⟩ | ⟨s, hs, h2⟩
    · exact ⟨1, by decide, Or.inl (by simp)⟩
    · exact ⟨s, hs, Or.inr (Or.inl h1)⟩
    · exact ⟨s, hs, Or.inr (Or.inr h2)⟩
  obtain ⟨s0, hs0, hd0⟩ := hscale_coord (d 0)
  obtain ⟨s1, hs1, hd1⟩ := hscale_coord (d 1)
  obtain ⟨s2, hs2, hd2⟩ := hscale_coord (d 2)
  let Ts : (Fin 3 → ZMod 11) ≃ₗ[ZMod 11] (Fin 3 → ZMod 11) :=
    { toFun := fun x => ![s0 * x 0, s1 * x 1, s2 * x 2]
      invFun := fun y => ![s0⁻¹ * y 0, s1⁻¹ * y 1, s2⁻¹ * y 2]
      map_add' := fun x y => by funext i; match i with | 0 => simp; ring | 1 => simp; ring | 2 => simp; ring
      map_smul' := fun c x => by funext i; match i with | 0 => simp; ring | 1 => simp; ring | 2 => simp; ring
      left_inv := fun x => by
        funext i; match i with
        | 0 => simp [inv_mul_cancel_left₀ hs0]
        | 1 => simp [inv_mul_cancel_left₀ hs1]
        | 2 => simp [inv_mul_cancel_left₀ hs2]
      right_inv := fun y => by
        funext i; match i with
        | 0 => simp [mul_inv_cancel_left₀ hs0]
        | 1 => simp [mul_inv_cancel_left₀ hs1]
        | 2 => simp [mul_inv_cancel_left₀ hs2] }
  let d' : Fin 3 → ZMod 11 := ![d 0 * s0 * s0, d 1 * s1 * s1, d 2 * s2 * s2]
  let b' : Fin 3 → ZMod 11 := ![b1 0 * s0, b1 1 * s1, b1 2 * s2]
  have hTs : ∀ x, (diagQuad11 d b1).eval (Ts x) = (diagQuad11 d' b').eval x := by
    intro x
    simp only [diagQuad11_eval, Ts, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, d', b']
    ring
  apply lemmaA_transfer Ts hTs R1 hR1 hno1
  intro R2 hR2 hno2
  have hrk2 : 3 ≤ (diagQuad11 d' b').homogRank := by
    rw [homogRank_eq_of_eval_comp Ts hTs]; exact hrk1
  exact lemmaA_diag_012 (d 0 * s0 * s0) (d 1 * s1 * s1) (d 2 * s2 * s2) hd0 hd1 hd2 b' hrk2 R2 hR2 hno2

end DavenportC53
