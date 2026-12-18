/-
Copyright (c) 2026 Chucheng Xiang. All rights reserved.
Released under MIT license as described in the file LICENSE.
Ported to Lean v4.36.0 module system from xccElephant/davenport-c53-lean (MIT).
-/
module

public import Mathlib
public import DavenportC53.Defs
public import DavenportC53.GroupRingOlson
public import DavenportC53.DoubleDavenport

@[expose] public section

open scoped BigOperators

/-!
# Sharpened Han–Zhang Bound and `J^2`-Factor Interpolation (Lemmas 6 & 6')

This module proves, completely from scratch in `AddMonoidAlgebra (ZMod p) (Fin r → ZMod p)`:
1. `peel_linear_basis` and `peel_many_blocks`: greedy linear-algebraic block peeling over a field.
2. `elemSymm_p_sub_one_mem`: for any rank `r` and `F_0, ..., F_{2p-2}` with `F_j - [a_*] ∈ J^{deg j}`
   and `F_{2p-2} = [a_*]`, the `p`-th elementary symmetric polynomial satisfies `e_p(F) - 1 ∈ J^D`
   where `D = min_{|C|=p, 2p-2 ∉ C} ∑_{j ∈ C} deg j`.
3. `exists_subset_of_prod_coeff_ne_zero`: extracting a disjoint-block choice from a nonzero
   coefficient of a product of block linear combinations in the group algebra.
4. `sConstant_sq_le`: `s(C_p^2) ≤ 6 * p - 5` for every prime `p ≥ 2` (used in the affine-hyperplane
   fallback of Lemma 6').
5. `sConstant_cube_le` & `etaConstant_cube_le` (Lemma 6):
   `s(C_p^3) ≤ 20 * p - 31` and `η(C_p^3) ≤ 19 * p - 30` for every prime `p ≥ 3`.
6. `sLeConstant_j2_interp_le` (Lemma 6'):
   `s_{≤ p + r}(C_p^3) ≤ 19 * p - 30 - 8 * r` for every prime `p ≥ 3` and `0 ≤ r ≤ (p - 3) / 2`.
-/

namespace DavenportC53

section LinearPeeling

/-- Given a nonempty finite set `U` and a map `φ : α → (Fin d → K)` with `φ u ≠ 0` on `U`,
there exists a subset `B ⊆ U` with `1 ≤ B.card ≤ d` such that every `φ u` (`u ∈ U`) is a
`K`-linear combination of `{φ x | x ∈ B}`. -/
lemma peel_linear_basis {K : Type*} [Field K] {α : Type*} [DecidableEq α] {d : ℕ}
    (U : Finset α) (hUne : U.Nonempty) (φ : α → (Fin d → K)) (hφ : ∀ u ∈ U, φ u ≠ 0) :
    ∃ B ⊆ U, 1 ≤ B.card ∧ B.card ≤ d ∧
      ∀ u ∈ U, ∃ c : α → K, ∑ x ∈ B, c x • φ x = φ u := by
  classical
  let S : Finset (Finset α) :=
    U.powerset.filter (fun B => LinearIndependent K (fun x : B => φ x.val))
  have hSne : S.Nonempty := by
    rcases hUne with ⟨u₀, hu₀⟩
    refine ⟨{u₀}, ?_⟩
    simp only [S, Finset.mem_filter, Finset.mem_powerset, Finset.singleton_subset_iff]
    refine ⟨hu₀, ?_⟩
    rw [Fintype.linearIndependent_iff]
    intro g hg x
    have hx : x = ⟨u₀, Finset.mem_singleton_self u₀⟩ := Subtype.ext (Finset.mem_singleton.mp x.property)
    subst hx
    have hsum : ∑ i : ({u₀} : Finset α), g i • φ i.val = g ⟨u₀, Finset.mem_singleton_self u₀⟩ • φ u₀ := by
      rw [Finset.sum_eq_single ⟨u₀, Finset.mem_singleton_self u₀⟩]
      · intro b _ hb
        exfalso; exact hb (Subtype.ext (Finset.mem_singleton.mp b.property))
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum] at hg
    exact (smul_eq_zero.mp hg).resolve_right (hφ u₀ hu₀)
  obtain ⟨B, hBS, hBmax⟩ := Finset.exists_max_image S Finset.card hSne
  simp only [S, Finset.mem_filter, Finset.mem_powerset] at hBS
  rcases hBS with ⟨hBU, hBli⟩
  refine ⟨B, hBU, ?_, ?_, ?_⟩
  · rcases hUne with ⟨u₀, hu₀⟩
    have hsing : ({u₀} : Finset α) ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_powerset, Finset.singleton_subset_iff]
      refine ⟨hu₀, ?_⟩
      rw [Fintype.linearIndependent_iff]
      intro g hg x
      have hx : x = ⟨u₀, Finset.mem_singleton_self u₀⟩ := Subtype.ext (Finset.mem_singleton.mp x.property)
      subst hx
      have hsum : ∑ i : ({u₀} : Finset α), g i • φ i.val = g ⟨u₀, Finset.mem_singleton_self u₀⟩ • φ u₀ := by
        rw [Finset.sum_eq_single ⟨u₀, Finset.mem_singleton_self u₀⟩]
        · intro b _ hb; exfalso; exact hb (Subtype.ext (Finset.mem_singleton.mp b.property))
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hsum] at hg
      exact (smul_eq_zero.mp hg).resolve_right (hφ u₀ hu₀)
    have hle := hBmax {u₀} hsing
    simpa using hle
  · have hle := hBli.fintype_card_le_finrank
    simp only [Fintype.card_coe, Module.finrank_fin_fun] at hle
    exact hle
  · intro u hu
    have hmem : φ u ∈ Submodule.span K (Set.range (fun x : B => φ x.val)) := by
      by_contra hnot
      have huB : u ∉ B := fun huB => hnot (Submodule.subset_span ⟨⟨u, huB⟩, rfl⟩)
      have hins : insert u B ∈ S := by
        simp only [S, Finset.mem_filter, Finset.mem_powerset]
        refine ⟨Finset.insert_subset hu hBU, ?_⟩
        rw [Fintype.linearIndependent_iff]
        intro g hg
        let g₀ : K := g ⟨u, Finset.mem_insert_self u B⟩
        let g' : B → K := fun x => g ⟨x.val, Finset.mem_insert_of_mem x.property⟩
        have hsplit : ∑ i : (insert u B : Finset α), g i • φ i.val =
            g₀ • φ u + ∑ x : B, g' x • φ x.val := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨u, Finset.mem_insert_self u B⟩ : (insert u B : Finset α)))]
          congr 1
          symm
          refine Finset.sum_bij (fun (x : B) _ =>
              (⟨x.val, Finset.mem_insert_of_mem x.property⟩ : (insert u B : Finset α))) ?_ ?_ ?_ ?_
          · intro x _
            rw [Finset.mem_erase]
            exact ⟨fun h => huB (by have := congrArg Subtype.val h; dsimp at this; rw [← this]; exact x.property),
                   Finset.mem_univ _⟩
          · intro a _ b _ h; exact Subtype.ext (by simpa using congrArg Subtype.val h)
          · intro y hy
            rw [Finset.mem_erase] at hy
            have hyB : y.val ∈ B := (Finset.mem_insert.mp y.property).resolve_left
              (fun h => hy.1 (Subtype.ext h))
            exact ⟨⟨y.val, hyB⟩, Finset.mem_univ _, Subtype.ext rfl⟩
          · intro x _; rfl
        rw [hsplit] at hg
        have hg₀ : g₀ = 0 := by
          by_contra hne
          have hφu : φ u = -(g₀⁻¹ • ∑ x : B, g' x • φ x.val) := by
            have h1 : g₀ • φ u = -(∑ x : B, g' x • φ x.val) := eq_neg_of_add_eq_zero_left hg
            calc φ u = g₀⁻¹ • (g₀ • φ u) := by rw [inv_smul_smul₀ hne]
              _ = g₀⁻¹ • (-(∑ x : B, g' x • φ x.val)) := by rw [h1]
              _ = -(g₀⁻¹ • ∑ x : B, g' x • φ x.val) := smul_neg _ _
          rw [hφu] at hnot
          apply hnot
          refine Submodule.neg_mem _ (Submodule.smul_mem _ _ ?_)
          exact Submodule.sum_mem _ fun x _ =>
            Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, rfl⟩)
        rw [hg₀, zero_smul, zero_add] at hg
        have hg' : ∀ x : B, g' x = 0 := (Fintype.linearIndependent_iff.mp hBli) g' hg
        intro y
        by_cases hyu : y.val = u
        · have : y = ⟨u, Finset.mem_insert_self u B⟩ := Subtype.ext hyu
          rw [this]; exact hg₀
        · have hyB : y.val ∈ B := (Finset.mem_insert.mp y.property).resolve_left hyu
          exact hg' ⟨y.val, hyB⟩
      have hle := hBmax (insert u B) hins
      rw [Finset.card_insert_of_notMem huB] at hle
      omega
    rw [Finsupp.mem_span_range_iff_exists_finsupp] at hmem
    rcases hmem with ⟨f, hf⟩
    refine ⟨fun x => if hx : x ∈ B then f ⟨x, hx⟩ else 0, ?_⟩
    rw [← hf, Finsupp.sum_fintype f (fun i a => a • φ i.val) (fun _ => zero_smul _ _)]
    rw [← Finset.sum_attach B (fun x => (if hx : x ∈ B then f ⟨x, hx⟩ else 0) • φ x)]
    refine Finset.sum_congr rfl fun x _ => by simp [x.property]

/-- Greedily peel `m` pairwise disjoint blocks `B_0, ..., B_{m-1} ⊆ U`, each of size `1 ≤ |B_j| ≤ d`,
leaving a remainder `U' ⊆ U` of size `≥ U.card - m * d`, such that every `φ u` (`u ∈ U'`) lies in
the linear span of `{φ x | x ∈ B_j}` for every `j`. -/
lemma peel_many_blocks {K : Type*} [Field K] {α : Type*} [DecidableEq α] {d : ℕ}
    (m : ℕ) (U : Finset α) (hU : m * d < U.card) (φ : α → (Fin d → K)) (hφ : ∀ u ∈ U, φ u ≠ 0) :
    ∃ (B : Fin m → Finset α) (U' : Finset α),
      (∀ j, B j ⊆ U) ∧
      U' ⊆ U ∧
      (∀ j, Disjoint (B j) U') ∧
      Pairwise (fun i j => Disjoint (B i) (B j)) ∧
      U.card - m * d ≤ U'.card ∧
      (∀ j, 1 ≤ (B j).card ∧ (B j).card ≤ d) ∧
      (∀ j, ∀ u ∈ U', ∃ c : α → K, ∑ x ∈ B j, c x • φ x = φ u) := by
  induction m generalizing U with
  | zero =>
    refine ⟨Fin.elim0, U, fun j => j.elim0, Finset.Subset.rfl, fun j => j.elim0,
      fun i => i.elim0, by simp, fun j => j.elim0, fun j => j.elim0⟩
  | succ m ih =>
    have hUne : U.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨B₀, hB₀U, hB₀ge, hB₀le, hB₀span⟩ := peel_linear_basis U hUne φ hφ
    let U₁ := U \ B₀
    have hU₁card : U.card - d ≤ U₁.card := by
      rw [Finset.card_sdiff_of_subset hB₀U]; omega
    have hU₁gt : m * d < U₁.card := by
      have : (m + 1) * d = m * d + d := by ring
      omega
    obtain ⟨B, U', hBU₁, hU'U₁, hBU', hBdisj, hU'card, hBcard, hBspan⟩ :=
      ih U₁ hU₁gt (fun u hu => hφ u (Finset.sdiff_subset hu))
    let B' : Fin (m + 1) → Finset α := Fin.cons B₀ B
    refine ⟨B', U', ?_, hU'U₁.trans Finset.sdiff_subset, ?_, ?_, ?_, ?_, ?_⟩
    · intro j
      refine Fin.cases ?_ ?_ j
      · simpa [B'] using hB₀U
      · intro i; simpa [B'] using (hBU₁ i).trans Finset.sdiff_subset
    · intro j
      refine Fin.cases ?_ ?_ j
      · simp only [B', Fin.cons_zero]
        exact Finset.disjoint_sdiff.mono_right hU'U₁
      · intro i; simpa [B'] using hBU' i
    · intro i j hij
      revert hij
      refine Fin.cases ?_ ?_ i
      · refine Fin.cases (fun h => absurd rfl h) ?_ j
        intro b _
        simp only [B', Fin.cons_zero, Fin.cons_succ]
        exact Finset.disjoint_sdiff.mono_right (hBU₁ b)
      · intro a
        refine Fin.cases ?_ ?_ j
        · intro _
          simp only [B', Fin.cons_zero, Fin.cons_succ]
          exact (Finset.disjoint_sdiff.mono_right (hBU₁ a)).symm
        · intro b hab
          have hab' : a ≠ b := fun h => hab (by rw [h])
          simpa [B'] using hBdisj hab'
    · have : (m + 1) * d = m * d + d := by ring
      omega
    · intro j
      refine Fin.cases (by simpa [B'] using And.intro hB₀ge hB₀le) (fun i => by simpa [B'] using hBcard i) j
    · intro j u hu
      refine Fin.cases ?_ ?_ j
      · simpa [B'] using hB₀span u (Finset.sdiff_subset (hU'U₁ hu))
      · intro i; simpa [B'] using hBspan i u hu

end LinearPeeling

section GroupRingHelpers

/-- Left multiplication by `single h c` shifts coefficients by `-h` and scales by `c`. -/
lemma coeff_single_mul {G k : Type*} [AddCommGroup G] [CommRing k]
    (h g : G) (c : k) (f : AddMonoidAlgebra k G) :
    (AddMonoidAlgebra.single h c * f).coeff g = c * f.coeff (g - h) := by
  classical
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f₁ f₂ ih₁ ih₂ =>
    rw [mul_add, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add,
        Finsupp.add_apply, Finsupp.add_apply, ih₁, ih₂, mul_add]
  | single a b =>
    rw [AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.coeff_single,
        AddMonoidAlgebra.coeff_single, Finsupp.single_apply, Finsupp.single_apply]
    by_cases hga : h + a = g
    · have ha : a = g - h := eq_sub_of_add_eq' hga
      simp [ha]
    · have ha : a ≠ g - h := fun h' => hga (by rw [h', add_sub_cancel])
      simp [hga, ha]

/-- Left multiplication by `single h 1` shifts coefficients by `-h`. -/
lemma coeff_single_one_mul {G k : Type*} [AddCommGroup G] [CommRing k]
    (h g : G) (f : AddMonoidAlgebra k G) :
    (AddMonoidAlgebra.single h (1 : k) * f).coeff g = f.coeff (g - h) := by
  rw [coeff_single_mul, one_mul]

/-- If `∏ j ∈ A, (∑ x ∈ B j, c j x • [S x])` has a nonzero coefficient at `g`, and the blocks
`B j` (`j ∈ A`) are pairwise disjoint, then there exists a subset `I` of size `|A|` formed by
picking one element from each `B j` (`j ∈ A`) whose `S`-sum equals `g`. -/
lemma exists_subset_of_prod_coeff_ne_zero {ι α G k : Type*} [DecidableEq ι] [DecidableEq α]
    [DecidableEq G] [AddCommGroup G] [CommRing k]
    (B : ι → Finset α) (c : ι → α → k) (S : α → G)
    (A : Finset ι) (hdisj : Pairwise (fun i j => Disjoint (B i) (B j))) :
    ∀ g : G,
      (∏ j ∈ A, ∑ x ∈ B j, c j x • AddMonoidAlgebra.single (S x) (1 : k)).coeff g ≠ 0 →
      ∃ I : Finset α, I.card = A.card ∧ (∀ x ∈ I, ∃ j ∈ A, x ∈ B j) ∧ ∑ x ∈ I, S x = g := by
  induction A using Finset.induction_on with
  | empty =>
    intro g hg
    rw [Finset.prod_empty, AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single,
        Finsupp.single_apply] at hg
    have hg0 : g = 0 := by
      by_contra hne
      simp [Ne.symm hne] at hg
    exact ⟨∅, rfl, fun _ hx => absurd hx (Finset.notMem_empty _), by simp [hg0]⟩
  | @insert a s ha ih =>
    intro g hg
    rw [Finset.prod_insert ha, Finset.sum_mul] at hg
    rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply] at hg
    obtain ⟨x, hxBa, hxne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hg
    rw [smul_mul_assoc, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul] at hxne
    have hmul_ne : (AddMonoidAlgebra.single (S x) (1 : k) *
        ∏ j ∈ s, ∑ y ∈ B j, c j y • AddMonoidAlgebra.single (S y) (1 : k)).coeff g ≠ 0 :=
      right_ne_zero_of_mul hxne
    rw [coeff_single_one_mul] at hmul_ne
    obtain ⟨I₀, hI₀card, hI₀mem, hI₀sum⟩ := ih (g - S x) hmul_ne
    have hx_not : x ∉ I₀ := by
      intro hxI₀
      rcases hI₀mem x hxI₀ with ⟨j, hjs, hxBj⟩
      have haj : a ≠ j := fun h => ha (h ▸ hjs)
      exact Finset.disjoint_left.mp (hdisj haj) hxBa hxBj
    refine ⟨insert x I₀, ?_, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hx_not, Finset.card_insert_of_notMem ha, hI₀card]
    · intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy₀
      · exact ⟨a, Finset.mem_insert_self a s, hxBa⟩
      · rcases hI₀mem y hy₀ with ⟨j, hjs, hyBj⟩
        exact ⟨j, Finset.mem_insert_of_mem hjs, hyBj⟩
    · rw [Finset.sum_insert hx_not, hI₀sum, add_sub_cancel]

/-- Scalar multiplication by `c : ZMod p` preserves ideals of `AddMonoidAlgebra (ZMod p) G`. -/
lemma smul_mem_ideal_alg {p : ℕ} {G : Type*} [AddCommGroup G]
    (I : Ideal (AddMonoidAlgebra (ZMod p) G)) (c : ZMod p)
    {x : AddMonoidAlgebra (ZMod p) G} (hx : x ∈ I) :
    c • x ∈ I := by
  have h : c • x = AddMonoidAlgebra.single 0 c * x := by
    ext g
    rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul, coeff_single_mul, sub_zero]
  rw [h]
  exact Ideal.mul_mem_left _ _ hx

end GroupRingHelpers

section ElemSymm

/-- The `p`-th elementary symmetric polynomial `e_p(F_0, ..., F_{m-1})` in a commutative ring. -/
def elemSymm {R : Type*} [CommRing R] {m : ℕ} (p : ℕ) (F : Fin m → R) : R :=
  ∑ A ∈ (Finset.univ : Finset (Fin m)).powersetCard p, ∏ j ∈ A, F j

lemma choose_two_p_sub_one_zmod (p : ℕ) [Fact p.Prime] :
    (Nat.choose (2 * p - 1) p : ZMod p) = 1 := by
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  rw [lucas_zmod p (2 * p - 1) p]
  have hmod1 : (2 * p - 1) % p = p - 1 := by
    have : 2 * p - 1 = (p - 1) + p * 1 := by omega
    rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have hdiv1 : (2 * p - 1) / p = 1 := by
    have : 2 * p - 1 = (p - 1) + p * 1 := by omega
    rw [this, Nat.add_mul_div_left _ _ (Fact.out : p.Prime).pos, Nat.div_eq_of_lt (by omega), zero_add]
  rw [hmod1, hdiv1, Nat.mod_self, Nat.div_self (Fact.out : p.Prime).pos]
  simp

lemma choose_two_p_sub_one_sub_k_zmod (p k : ℕ) [Fact p.Prime] (hk1 : 1 ≤ k) (hkp : k ≤ p - 1) :
    (Nat.choose (2 * p - 1 - k) (p - k) : ZMod p) = 0 := by
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  rw [lucas_zmod p (2 * p - 1 - k) (p - k)]
  have hmod1 : (2 * p - 1 - k) % p = p - 1 - k := by
    have : 2 * p - 1 - k = (p - 1 - k) + p * 1 := by omega
    rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have hmod2 : (p - k) % p = p - k := Nat.mod_eq_of_lt (by omega)
  rw [hmod1, hmod2, Nat.choose_eq_zero_of_lt (by omega)]
  simp

lemma card_powersetCard_superset_fin {m p : ℕ} (C : Finset (Fin m)) (hC : C.card ≤ p) :
    (((Finset.univ : Finset (Fin m)).powersetCard p).filter (fun A => C ⊆ A)).card =
      Nat.choose (m - C.card) (p - C.card) := by
  have hbij :
      (((Finset.univ : Finset (Fin m)).powersetCard p).filter (fun A => C ⊆ A)).card =
      ((Finset.univ \ C).powersetCard (p - C.card)).card := by
    refine Finset.card_bij (fun A _ => A \ C) ?_ ?_ ?_
    · intro A hA
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hA ⊢
      refine ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ A) Finset.Subset.rfl, ?_⟩
      rw [Finset.card_sdiff_of_subset hA.2, hA.1]
    · intro A₁ hA₁ A₂ hA₂ heq
      simp only [Finset.mem_filter] at hA₁ hA₂
      rw [← Finset.sdiff_union_of_subset hA₁.2, ← Finset.sdiff_union_of_subset hA₂.2, heq]
    · intro T hT
      rw [Finset.mem_powersetCard] at hT
      have hdisj : Disjoint T C := by
        rw [Finset.disjoint_left]
        intro x hxT hxC
        exact (Finset.mem_sdiff.mp (hT.1 hxT)).2 hxC
      refine ⟨T ∪ C, ?_, Finset.union_sdiff_cancel_right hdisj⟩
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
      refine ⟨?_, Finset.subset_union_right⟩
      rw [Finset.card_union_of_disjoint hdisj, hT.2]
      omega
  rw [hbij, Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ C),
      Finset.card_univ, Fintype.card_fin]

lemma prod_mem_ideal_pow_sum {R : Type*} [CommRing R] {ι : Type*} (J : Ideal R)
    (C : Finset ι) (η : ι → R) (deg : ι → ℕ) (h : ∀ j ∈ C, η j ∈ J ^ deg j) :
    ∏ j ∈ C, η j ∈ J ^ (∑ j ∈ C, deg j) := by
  classical
  induction C using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, pow_add]
    exact Ideal.mul_mem_mul (h a (Finset.mem_insert_self a s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- **Core Han–Zhang Ideal Identity**:
In `R = AddMonoidAlgebra (ZMod p) (Fin r → ZMod p)` (prime `p`), let `F : Fin (2 * p - 1) → R`,
`X = single a_* 1`, `η j = F j - X`. If `η j ∈ J ^ (deg j)` for all `j`, `η (last) = 0`, and
every `p`-subset `C` avoiding `last` has `∑ j ∈ C, deg j ≥ D`, then `elemSymm p F - 1 ∈ J ^ D`. -/
theorem elemSymm_p_sub_one_mem {p r D : ℕ} [Fact p.Prime]
    (a_star : Fin r → ZMod p) (F : Fin (2 * p - 1) → AddMonoidAlgebra (ZMod p) (Fin r → ZMod p))
    (deg : Fin (2 * p - 1) → ℕ)
    (hη : ∀ j, F j - AddMonoidAlgebra.single a_star 1 ∈ (augIdeal p p r) ^ deg j)
    (hlast : F ⟨2 * p - 2, by have := (Fact.out : p.Prime).two_le; omega⟩ =
      AddMonoidAlgebra.single a_star 1)
    (hD : ∀ C : Finset (Fin (2 * p - 1)), C.card = p →
      ⟨2 * p - 2, by have := (Fact.out : p.Prime).two_le; omega⟩ ∉ C →
      D ≤ ∑ j ∈ C, deg j) :
    elemSymm p F - 1 ∈ (augIdeal p p r) ^ D := by
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  set X : AddMonoidAlgebra (ZMod p) (Fin r → ZMod p) := AddMonoidAlgebra.single a_star 1
  set η : Fin (2 * p - 1) → AddMonoidAlgebra (ZMod p) (Fin r → ZMod p) := fun j => F j - X
  have hF : ∀ j, F j = η j + X := fun j => by dsimp [η]; ring
  have hexpand : elemSymm p F =
      ∑ C ∈ (Finset.univ : Finset (Finset (Fin (2 * p - 1)))).filter (fun C => C.card ≤ p),
        (Nat.choose (2 * p - 1 - C.card) (p - C.card) : ZMod p) •
          (X ^ (p - C.card) * ∏ j ∈ C, η j) := by
    unfold elemSymm
    have h1 : ∀ A ∈ (Finset.univ : Finset (Fin (2 * p - 1))).powersetCard p,
        ∏ j ∈ A, F j = ∑ C ∈ A.powerset, X ^ (p - C.card) * ∏ j ∈ C, η j := by
      intro A hA
      rw [Finset.mem_powersetCard] at hA
      simp_rw [hF]
      rw [Finset.prod_add]
      refine Finset.sum_congr rfl fun C hC => ?_
      rw [Finset.mem_powerset] at hC
      rw [Finset.prod_const, Finset.card_sdiff_of_subset hC, hA.2, mul_comm]
    rw [Finset.sum_congr rfl h1]
    have h2 :
        ∑ A ∈ (Finset.univ : Finset (Fin (2 * p - 1))).powersetCard p,
          ∑ C ∈ A.powerset, X ^ (p - C.card) * ∏ j ∈ C, η j =
        ∑ A ∈ (Finset.univ : Finset (Fin (2 * p - 1))).powersetCard p,
          ∑ C ∈ (Finset.univ : Finset (Finset (Fin (2 * p - 1)))).filter (fun C => C.card ≤ p),
            if C ⊆ A then X ^ (p - C.card) * ∏ j ∈ C, η j else 0 := by
      refine Finset.sum_congr rfl fun A hA => ?_
      rw [Finset.mem_powersetCard] at hA
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext C
      simp only [Finset.mem_powerset, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun hCA => ⟨(Finset.card_le_card hCA).trans_eq hA.2, hCA⟩, And.right⟩
    rw [h2, Finset.sum_comm]
    refine Finset.sum_congr rfl fun C hC => ?_
    rw [Finset.mem_filter] at hC
    rw [← Finset.sum_filter, Finset.sum_const, card_powersetCard_superset_fin C hC.2]
    have hnsmul : ∀ (k : ℕ) (x : AddMonoidAlgebra (ZMod p) (Fin r → ZMod p)),
        k • x = (k : ZMod p) • x := by
      intro k x
      induction k with
      | zero => simp
      | succ k ih => rw [succ_nsmul, Nat.cast_succ, add_smul, one_smul, ih]
    exact hnsmul _ _
  have hXp : X ^ p = 1 := by
    dsimp [X]
    rw [single_one_pow]
    have h0 : p • a_star = 0 := by ext i; simp [nsmul_eq_mul]
    rw [h0, AddMonoidAlgebra.one_def]
  have hempty_mem : (∅ : Finset (Fin (2 * p - 1))) ∈
      (Finset.univ : Finset (Finset (Fin (2 * p - 1)))).filter (fun C => C.card ≤ p) := by
    simp
  rw [hexpand, ← Finset.add_sum_erase _ _ hempty_mem]
  have hempty_term :
      (Nat.choose (2 * p - 1 - (∅ : Finset (Fin (2 * p - 1))).card)
        (p - (∅ : Finset (Fin (2 * p - 1))).card) : ZMod p) •
        (X ^ (p - (∅ : Finset (Fin (2 * p - 1))).card) * ∏ j ∈ (∅ : Finset (Fin (2 * p - 1))), η j) = 1 := by
    simp only [Finset.card_empty, Nat.sub_zero, Finset.prod_empty, mul_one,
      choose_two_p_sub_one_zmod p, hXp, one_smul]
  rw [hempty_term, add_sub_cancel_left]
  refine Submodule.sum_mem _ fun C hC => ?_
  rw [Finset.mem_erase, Finset.mem_filter] at hC
  have hCne : C.card ≠ 0 := fun h => hC.1 (Finset.card_eq_zero.mp h)
  by_cases hCp : C.card = p
  · by_cases hmem_last : ⟨2 * p - 2, by omega⟩ ∈ C
    · have hη_last : η ⟨2 * p - 2, by omega⟩ = 0 := by simp [η, hlast]
      rw [Finset.prod_eq_zero hmem_last hη_last, mul_zero, smul_zero]
      exact Submodule.zero_mem _
    · have hprod_mem : ∏ j ∈ C, η j ∈ (augIdeal p p r) ^ (∑ j ∈ C, deg j) :=
        prod_mem_ideal_pow_sum (augIdeal p p r) C η deg (fun j _ => hη j)
      have hmemD : ∏ j ∈ C, η j ∈ (augIdeal p p r) ^ D :=
        (Ideal.pow_le_pow_right (hD C hCp hmem_last)) hprod_mem
      exact smul_mem_ideal_alg _ _ (Ideal.mul_mem_left _ _ hmemD)
  · rw [choose_two_p_sub_one_sub_k_zmod p C.card (by omega) (by omega), zero_smul]
    exact Submodule.zero_mem _

end ElemSymm

section Rank2HanZhang

/-- Coefficient `(C(a₀, d₀) * C(a₁, d₁) : ZMod p)` for rank 2. -/
def coeff2 (p : ℕ) [NeZero p] (a : Fin 2 → ZMod p) (d : ℕ × ℕ) : ZMod p :=
  ((Nat.choose (a 0).val d.1 * Nat.choose (a 1).val d.2 : ℕ) : ZMod p)

/-- Monomial `t₀^{d₀} * t₁^{d₁}` in `AddMonoidAlgebra (ZMod p) (Fin 2 → ZMod p)`. -/
noncomputable def monom2 (p : ℕ) (d : ℕ × ℕ) : AddMonoidAlgebra (ZMod p) (Fin 2 → ZMod p) :=
  augGen p p 2 0 ^ d.1 * augGen p p 2 1 ^ d.2

/-- Degree `< 2` exponent pairs for rank 2 (size 3). -/
def degLt2_2 : Finset (ℕ × ℕ) := {(0, 0), (1, 0), (0, 1)}

/-- For rank 2, `[a] - ∑_{d ∈ degLt2_2} coeff2 p a d • monom2 p d ∈ J^2`. -/
lemma single_sub_trunc2_mem_pow2 (p : ℕ) [Fact p.Prime] (a : Fin 2 → ZMod p) :
    AddMonoidAlgebra.single a (1 : ZMod p) -
      ∑ d ∈ degLt2_2, coeff2 p a d • monom2 p d ∈ (augIdeal p p 2) ^ 2 := by
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  rw [single_eq_prod_one_add_augGen p p 2 a, Fin.prod_univ_two]
  have hpow : ∀ (x : AddMonoidAlgebra (ZMod p) (Fin 2 → ZMod p)) (m : ℕ), m < p →
      (1 + x) ^ m = ∑ k ∈ Finset.range (p + 2), (Nat.choose m k : ZMod p) • x ^ k := by
    intro x m hm
    rw [add_comm, add_pow]
    rw [Finset.sum_subset (Finset.range_mono (by omega : m + 1 ≤ p + 2))]
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [one_pow, mul_one]
      have hnsmul : ∀ (n : ℕ) (y : AddMonoidAlgebra (ZMod p) (Fin 2 → ZMod p)),
          y * (n : AddMonoidAlgebra (ZMod p) (Fin 2 → ZMod p)) = (n : ZMod p) • y := by
        intro n y
        induction n with
        | zero => simp
        | succ n ih => rw [Nat.cast_succ, Nat.cast_succ, mul_add, mul_one, add_smul, one_smul, ih]
      exact hnsmul _ _
    · intro k _ hk
      rw [Finset.mem_range] at hk
      rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero]
  rw [hpow _ _ (a 0).val_lt, hpow _ _ (a 1).val_lt, Finset.sum_mul_sum, ← Finset.sum_product']
  let box := Finset.range (p + 2) ×ˢ Finset.range (p + 2)
  have hsub : degLt2_2 ⊆ box := by
    intro d hd
    simp only [degLt2_2, Finset.mem_insert, Finset.mem_singleton] at hd
    simp only [box, Finset.mem_product, Finset.mem_range]
    rcases hd with rfl | rfl | rfl <;> omega
  have hterm : ∀ d ∈ box,
      ((Nat.choose (a 0).val d.1 : ZMod p) • augGen p p 2 0 ^ d.1) *
      ((Nat.choose (a 1).val d.2 : ZMod p) • augGen p p 2 1 ^ d.2) =
      coeff2 p a d • monom2 p d := by
    intro d _
    simp only [coeff2, monom2, Nat.cast_mul, mul_smul_comm, smul_smul, mul_comm]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_sdiff hsub, add_sub_cancel_right]
  refine Submodule.sum_mem _ fun d hd => ?_
  rw [Finset.mem_sdiff] at hd
  have hdeg : 2 ≤ d.1 + d.2 := by
    by_contra hlt
    apply hd.2
    simp only [degLt2_2, Finset.mem_insert, Finset.mem_singleton]
    rcases d with ⟨d1, d2⟩
    dsimp at hlt ⊢
    have hle : d1 ≤ 1 ∧ d2 ≤ 1 := by omega
    rcases hle with ⟨h1, h2⟩
    interval_cases d1 <;> interval_cases d2 <;> simp_all
  have hm0 : augGen p p 2 0 ^ d.1 ∈ (augIdeal p p 2) ^ d.1 :=
    Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_range_self (0 : Fin 2))) d.1
  have hm1 : augGen p p 2 1 ^ d.2 ∈ (augIdeal p p 2) ^ d.2 :=
    Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_range_self (1 : Fin 2))) d.2
  have hprod : monom2 p d ∈ (augIdeal p p 2) ^ (d.1 + d.2) := by
    rw [pow_add]; exact Ideal.mul_mem_mul hm0 hm1
  exact smul_mem_ideal_alg _ _ ((Ideal.pow_le_pow_right hdeg) hprod)

/-- **Rank-2 Han–Zhang Bound**: `s(C_p^2) ≤ 6 * p - 5` for every prime `p ≥ 2`. -/
theorem sConstant_sq_le (p : ℕ) [Fact p.Prime] :
    sConstant p (Fin 2 → ZMod p) ≤ 6 * p - 5 := by
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  apply sConstant_le_of_forall
  intro S
  let φ : Fin (6 * p - 5) → (Fin 3 → ZMod p) := fun x =>
    ![coeff2 p (S x) (0, 0), coeff2 p (S x) (1, 0), coeff2 p (S x) (0, 1)]
  have hφ : ∀ x ∈ (Finset.univ : Finset (Fin (6 * p - 5))), φ x ≠ 0 := by
    intro x _ h0
    have := congrArg (fun v : Fin 3 → ZMod p => v 0) h0
    simp [φ, coeff2] at this
  have hcard : (2 * p - 2) * 3 < (Finset.univ : Finset (Fin (6 * p - 5))).card := by
    simp only [Finset.card_univ, Fintype.card_fin]; omega
  obtain ⟨B, U', _, _, hBU', hBdisj, hU'card, _, hBspan⟩ :=
    peel_many_blocks (2 * p - 2) Finset.univ hcard φ hφ
  have hU'ne : U'.Nonempty := Finset.card_pos.mp (by
    simp only [Finset.card_univ, Fintype.card_fin] at hU'card; omega)
  obtain ⟨x_star, hx_star⟩ := hU'ne
  let B' : Fin (2 * p - 1) → Finset (Fin (6 * p - 5)) := fun j =>
    if hj : j.val < 2 * p - 2 then B ⟨j.val, hj⟩ else {x_star}
  have hB'_disj : Pairwise (fun i j => Disjoint (B' i) (B' j)) := by
    intro i j hij
    by_cases hi : i.val < 2 * p - 2 <;> by_cases hj : j.val < 2 * p - 2 <;> simp only [B', hi, hj, ↓reduceDIte]
    · exact hBdisj (fun h => hij (Fin.ext (by simpa using congrArg Fin.val h)))
    · exact Finset.disjoint_singleton_right.mpr (Finset.disjoint_right.mp (hBU' ⟨i.val, hi⟩) hx_star)
    · exact Finset.disjoint_singleton_left.mpr (Finset.disjoint_right.mp (hBU' ⟨j.val, hj⟩) hx_star)
    · exfalso; exact hij (Fin.ext (by omega))
  have hcoeffs : ∀ j : Fin (2 * p - 1),
      ∃ c : Fin (6 * p - 5) → ZMod p,
        (j.val < 2 * p - 2 →
          ∀ d ∈ degLt2_2, ∑ x ∈ B' j, c x * coeff2 p (S x) d = coeff2 p (S x_star) d) ∧
        (¬ j.val < 2 * p - 2 →
          ∑ x ∈ B' j, c x • AddMonoidAlgebra.single (S x) (1 : ZMod p) =
            AddMonoidAlgebra.single (S x_star) 1) := by
    intro j
    by_cases hj : j.val < 2 * p - 2
    · obtain ⟨c, hc⟩ := hBspan ⟨j.val, hj⟩ x_star hx_star
      refine ⟨c, fun _ d hd => ?_, fun h => absurd hj h⟩
      simp only [B', hj, ↓reduceDIte]
      simp only [degLt2_2, Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl | rfl
      · have h0 := congrArg (fun v : Fin 3 → ZMod p => v 0) hc
        simpa [φ, Finset.sum_apply, smul_eq_mul] using h0
      · have h1 := congrArg (fun v : Fin 3 → ZMod p => v 1) hc
        simpa [φ, Finset.sum_apply, smul_eq_mul] using h1
      · have h2 := congrArg (fun v : Fin 3 → ZMod p => v 2) hc
        simpa [φ, Finset.sum_apply, smul_eq_mul] using h2
    · refine ⟨fun _ => 1, fun h => absurd h hj, fun _ => ?_⟩
      simp [B', hj]
  choose c hc_lt hc_last using hcoeffs
  let F : Fin (2 * p - 1) → AddMonoidAlgebra (ZMod p) (Fin 2 → ZMod p) := fun j =>
    ∑ x ∈ B' j, c j x • AddMonoidAlgebra.single (S x) (1 : ZMod p)
  have hη : ∀ j : Fin (2 * p - 1),
      F j - AddMonoidAlgebra.single (S x_star) 1 ∈ (augIdeal p p 2) ^ 2 := by
    intro j
    by_cases hj : j.val < 2 * p - 2
    · have htrunc_eq :
          ∑ x ∈ B' j, c j x • (∑ d ∈ degLt2_2, coeff2 p (S x) d • monom2 p d) =
          ∑ d ∈ degLt2_2, coeff2 p (S x_star) d • monom2 p d := by
        simp_rw [Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun d hd => ?_
        rw [← Finset.sum_smul, hc_lt j hj d hd]
      have hdecomp :
          F j - AddMonoidAlgebra.single (S x_star) 1 =
          (∑ x ∈ B' j, c j x • (AddMonoidAlgebra.single (S x) 1 -
              ∑ d ∈ degLt2_2, coeff2 p (S x) d • monom2 p d)) -
          (AddMonoidAlgebra.single (S x_star) 1 -
              ∑ d ∈ degLt2_2, coeff2 p (S x_star) d • monom2 p d) := by
        simp only [F, smul_sub, Finset.sum_sub_distrib, htrunc_eq]
        abel
      rw [hdecomp]
      refine Submodule.sub_mem _ ?_ (single_sub_trunc2_mem_pow2 p (S x_star))
      exact Submodule.sum_mem _ fun x _ => smul_mem_ideal_alg _ _ (single_sub_trunc2_mem_pow2 p (S x))
    · dsimp only [F]; rw [hc_last j hj, sub_self]; exact Submodule.zero_mem _
  have hmem := elemSymm_p_sub_one_mem (r := 2) (D := 2 * p - 1) (S x_star) F (fun _ => 2)
    hη (hc_last ⟨2 * p - 2, by omega⟩ (by simp))
    (fun C hC _ => by rw [Finset.sum_const, hC, smul_eq_mul]; omega)
  have hbot : (augIdeal p p 2) ^ (2 * p - 1) = ⊥ := by
    have h := augIdeal_pow_eq_bot p 1 2
    rw [pow_one] at h
    have heq : 2 * (p - 1) + 1 = 2 * p - 1 := by omega
    rwa [heq] at h
  rw [hbot, Ideal.mem_bot, sub_eq_zero] at hmem
  have h10 : (elemSymm p F).coeff 0 ≠ 0 := by
    rw [hmem, AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]
    exact one_ne_zero
  unfold elemSymm at h10
  rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply] at h10
  obtain ⟨A, hA, hAne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h10
  rw [Finset.mem_powersetCard] at hA
  obtain ⟨I, hIcard, _, hIsum⟩ := exists_subset_of_prod_coeff_ne_zero B' c S A hB'_disj 0 hAne
  exact ⟨I, hIcard.trans hA.2, hIsum⟩

end Rank2HanZhang

section Rank3Truncations

/-- Coefficient `(C(a₀, d₀) * C(a₁, d₁) * C(a₂, d₂) : ZMod p)` for rank 3. -/
def coeff3 (p : ℕ) [NeZero p] (a : Fin 3 → ZMod p) (d : ℕ × ℕ × ℕ) : ZMod p :=
  ((Nat.choose (a 0).val d.1 * Nat.choose (a 1).val d.2.1 * Nat.choose (a 2).val d.2.2 : ℕ) : ZMod p)

/-- Monomial `t₀^{d₀} * t₁^{d₁} * t₂^{d₂}` in `AddMonoidAlgebra (ZMod p) (Fin 3 → ZMod p)`. -/
noncomputable def monom3 (p : ℕ) (d : ℕ × ℕ × ℕ) : AddMonoidAlgebra (ZMod p) (Fin 3 → ZMod p) :=
  augGen p p 3 0 ^ d.1 * augGen p p 3 1 ^ d.2.1 * augGen p p 3 2 ^ d.2.2

/-- Degree `< 2` exponent triples for rank 3 (size 4). -/
def degLt3_2 : Finset (ℕ × ℕ × ℕ) :=
  {(0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1)}

/-- Degree `< 3` exponent triples for rank 3 (size 10). -/
def degLt3_3 : Finset (ℕ × ℕ × ℕ) :=
  {(0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1),
   (2, 0, 0), (0, 2, 0), (0, 0, 2), (1, 1, 0), (1, 0, 1), (0, 1, 1)}

/-- Unified rank-3 truncation lemma: for `S_deg ⊆ box` containing all triples with `d₀+d₁+d₂ < k`,
`[a] - ∑_{d ∈ S_deg} coeff3 p a d • monom3 p d ∈ J ^ k`. -/
lemma single_sub_trunc3_mem_pow (p k : ℕ) [Fact p.Prime] (S_deg : Finset (ℕ × ℕ × ℕ))
    (hS : ∀ d : ℕ × ℕ × ℕ, d.1 + d.2.1 + d.2.2 < k → d ∈ S_deg)
    (hS_bound : ∀ d ∈ S_deg, d.1 < p + k ∧ d.2.1 < p + k ∧ d.2.2 < p + k)
    (a : Fin 3 → ZMod p) :
    AddMonoidAlgebra.single a (1 : ZMod p) -
      ∑ d ∈ S_deg, coeff3 p a d • monom3 p d ∈ (augIdeal p p 3) ^ k := by
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  rw [single_eq_prod_one_add_augGen p p 3 a, Fin.prod_univ_three]
  have hpow : ∀ (x : AddMonoidAlgebra (ZMod p) (Fin 3 → ZMod p)) (m : ℕ), m < p →
      (1 + x) ^ m = ∑ j ∈ Finset.range (p + k), (Nat.choose m j : ZMod p) • x ^ j := by
    intro x m hm
    rw [add_comm, add_pow]
    rw [Finset.sum_subset (Finset.range_mono (by omega : m + 1 ≤ p + k))]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [one_pow, mul_one]
      have hnsmul : ∀ (n : ℕ) (y : AddMonoidAlgebra (ZMod p) (Fin 3 → ZMod p)),
          y * (n : AddMonoidAlgebra (ZMod p) (Fin 3 → ZMod p)) = (n : ZMod p) • y := by
        intro n y
        induction n with
        | zero => simp
        | succ n ih => rw [Nat.cast_succ, Nat.cast_succ, mul_add, mul_one, add_smul, one_smul, ih]
      exact hnsmul _ _
    · intro j _ hj
      rw [Finset.mem_range] at hj
      rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero]
  rw [hpow _ _ (a 0).val_lt, hpow _ _ (a 1).val_lt, hpow _ _ (a 2).val_lt]
  let R := Finset.range (p + k)
  let box : Finset (ℕ × ℕ × ℕ) := R ×ˢ (R ×ˢ R)
  have hexp :
      (∑ d₀ ∈ R, (Nat.choose (a 0).val d₀ : ZMod p) • augGen p p 3 0 ^ d₀) *
      (∑ d₁ ∈ R, (Nat.choose (a 1).val d₁ : ZMod p) • augGen p p 3 1 ^ d₁) *
      (∑ d₂ ∈ R, (Nat.choose (a 2).val d₂ : ZMod p) • augGen p p 3 2 ^ d₂) =
      ∑ d ∈ box, coeff3 p a d • monom3 p d := by
    rw [mul_assoc, Finset.sum_mul_sum, ← Finset.sum_product']
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_congr rfl fun d _ => ?_
    simp only [coeff3, monom3, Nat.cast_mul, smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc]
    congr 1; ring
  rw [hexp]
  have hsub : S_deg ⊆ box := by
    intro d hd
    obtain ⟨h1, h2, h3⟩ := hS_bound d hd
    simp only [box, R, Finset.mem_product, Finset.mem_range]
    exact ⟨h1, h2, h3⟩
  rw [← Finset.sum_sdiff hsub, add_sub_cancel_right]
  refine Submodule.sum_mem _ fun d hd => ?_
  rw [Finset.mem_sdiff] at hd
  have hdeg : k ≤ d.1 + d.2.1 + d.2.2 := by
    by_contra hlt; exact hd.2 (hS d (by omega))
  have hm0 : augGen p p 3 0 ^ d.1 ∈ (augIdeal p p 3) ^ d.1 :=
    Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_range_self (0 : Fin 3))) d.1
  have hm1 : augGen p p 3 1 ^ d.2.1 ∈ (augIdeal p p 3) ^ d.2.1 :=
    Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_range_self (1 : Fin 3))) d.2.1
  have hm2 : augGen p p 3 2 ^ d.2.2 ∈ (augIdeal p p 3) ^ d.2.2 :=
    Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_range_self (2 : Fin 3))) d.2.2
  have hprod : monom3 p d ∈ (augIdeal p p 3) ^ (d.1 + d.2.1 + d.2.2) := by
    dsimp [monom3]
    rw [pow_add, pow_add]
    exact Ideal.mul_mem_mul (Ideal.mul_mem_mul hm0 hm1) hm2
  exact smul_mem_ideal_alg _ _ ((Ideal.pow_le_pow_right hdeg) hprod)

lemma single_sub_trunc3_mem_pow2 (p : ℕ) [Fact p.Prime] (a : Fin 3 → ZMod p) :
    AddMonoidAlgebra.single a (1 : ZMod p) -
      ∑ d ∈ degLt3_2, coeff3 p a d • monom3 p d ∈ (augIdeal p p 3) ^ 2 := by
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  refine single_sub_trunc3_mem_pow p 2 degLt3_2 ?_ ?_ a
  · rintro ⟨d1, d2, d3⟩ hlt
    dsimp only at hlt
    simp only [degLt3_2, Finset.mem_insert, Finset.mem_singleton]
    have : d1 ≤ 1 ∧ d2 ≤ 1 ∧ d3 ≤ 1 := by omega
    rcases this with ⟨h1, h2, h3⟩
    interval_cases d1 <;> interval_cases d2 <;> interval_cases d3 <;> simp_all
  · intro d hd
    simp only [degLt3_2, Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> dsimp only <;> omega

lemma single_sub_trunc3_mem_pow3 (p : ℕ) [Fact p.Prime] (a : Fin 3 → ZMod p) :
    AddMonoidAlgebra.single a (1 : ZMod p) -
      ∑ d ∈ degLt3_3, coeff3 p a d • monom3 p d ∈ (augIdeal p p 3) ^ 3 := by
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  refine single_sub_trunc3_mem_pow p 3 degLt3_3 ?_ ?_ a
  · rintro ⟨d1, d2, d3⟩ hlt
    dsimp only at hlt
    simp only [degLt3_3, Finset.mem_insert, Finset.mem_singleton]
    have : d1 ≤ 2 ∧ d2 ≤ 2 ∧ d3 ≤ 2 := by omega
    rcases this with ⟨h1, h2, h3⟩
    interval_cases d1 <;> interval_cases d2 <;> interval_cases d3 <;> simp_all
  · intro d hd
    simp only [degLt3_3, Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> omega

/-- Linear-combination difference lemma for rank 3 (for both `degLt3_2` / `J^2` and `degLt3_3` / `J^3`). -/
lemma block_sub_single_mem_pow2 {α : Type*} (p : ℕ) [Fact p.Prime]
    (B : Finset α) (c : α → ZMod p) (S : α → (Fin 3 → ZMod p)) (a_star : Fin 3 → ZMod p)
    (hc : ∀ d ∈ degLt3_2, ∑ x ∈ B, c x * coeff3 p (S x) d = coeff3 p a_star d) :
    (∑ x ∈ B, c x • AddMonoidAlgebra.single (S x) (1 : ZMod p)) -
      AddMonoidAlgebra.single a_star 1 ∈ (augIdeal p p 3) ^ 2 := by
  have htrunc :
      ∑ x ∈ B, c x • (∑ d ∈ degLt3_2, coeff3 p (S x) d • monom3 p d) =
      ∑ d ∈ degLt3_2, coeff3 p a_star d • monom3 p d := by
    simp_rw [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [← Finset.sum_smul, hc d hd]
  have hdecomp :
      (∑ x ∈ B, c x • AddMonoidAlgebra.single (S x) (1 : ZMod p)) - AddMonoidAlgebra.single a_star 1 =
      (∑ x ∈ B, c x • (AddMonoidAlgebra.single (S x) 1 -
          ∑ d ∈ degLt3_2, coeff3 p (S x) d • monom3 p d)) -
      (AddMonoidAlgebra.single a_star 1 - ∑ d ∈ degLt3_2, coeff3 p a_star d • monom3 p d) := by
    simp only [smul_sub, Finset.sum_sub_distrib, htrunc]; abel
  rw [hdecomp]
  refine Submodule.sub_mem _ ?_ (single_sub_trunc3_mem_pow2 p a_star)
  exact Submodule.sum_mem _ fun x _ => smul_mem_ideal_alg _ _ (single_sub_trunc3_mem_pow2 p (S x))

lemma block_sub_single_mem_pow3 {α : Type*} (p : ℕ) [Fact p.Prime]
    (B : Finset α) (c : α → ZMod p) (S : α → (Fin 3 → ZMod p)) (a_star : Fin 3 → ZMod p)
    (hc : ∀ d ∈ degLt3_3, ∑ x ∈ B, c x * coeff3 p (S x) d = coeff3 p a_star d) :
    (∑ x ∈ B, c x • AddMonoidAlgebra.single (S x) (1 : ZMod p)) -
      AddMonoidAlgebra.single a_star 1 ∈ (augIdeal p p 3) ^ 3 := by
  have htrunc :
      ∑ x ∈ B, c x • (∑ d ∈ degLt3_3, coeff3 p (S x) d • monom3 p d) =
      ∑ d ∈ degLt3_3, coeff3 p a_star d • monom3 p d := by
    simp_rw [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [← Finset.sum_smul, hc d hd]
  have hdecomp :
      (∑ x ∈ B, c x • AddMonoidAlgebra.single (S x) (1 : ZMod p)) - AddMonoidAlgebra.single a_star 1 =
      (∑ x ∈ B, c x • (AddMonoidAlgebra.single (S x) 1 -
          ∑ d ∈ degLt3_3, coeff3 p (S x) d • monom3 p d)) -
      (AddMonoidAlgebra.single a_star 1 - ∑ d ∈ degLt3_3, coeff3 p a_star d • monom3 p d) := by
    simp only [smul_sub, Finset.sum_sub_distrib, htrunc]; abel
  rw [hdecomp]
  refine Submodule.sub_mem _ ?_ (single_sub_trunc3_mem_pow3 p a_star)
  exact Submodule.sum_mem _ fun x _ => smul_mem_ideal_alg _ _ (single_sub_trunc3_mem_pow3 p (S x))

/-- 4-vector map `Φ₁` corresponding to `degLt3_2`. -/
def phi1 (p : ℕ) [NeZero p] (a : Fin 3 → ZMod p) : Fin 4 → ZMod p :=
  ![coeff3 p a (0, 0, 0), coeff3 p a (1, 0, 0), coeff3 p a (0, 1, 0), coeff3 p a (0, 0, 1)]

/-- 10-vector map `Φ₂` corresponding to `degLt3_3`. -/
def phi2 (p : ℕ) [NeZero p] (a : Fin 3 → ZMod p) : Fin 10 → ZMod p :=
  ![coeff3 p a (0, 0, 0), coeff3 p a (1, 0, 0), coeff3 p a (0, 1, 0), coeff3 p a (0, 0, 1),
    coeff3 p a (2, 0, 0), coeff3 p a (0, 2, 0), coeff3 p a (0, 0, 2),
    coeff3 p a (1, 1, 0), coeff3 p a (1, 0, 1), coeff3 p a (0, 1, 1)]

lemma phi1_ne_zero (p : ℕ) [Fact p.Prime] (a : Fin 3 → ZMod p) : phi1 p a ≠ 0 := by
  intro h0
  have := congrArg (fun v : Fin 4 → ZMod p => v 0) h0
  simp [phi1, coeff3] at this

lemma phi2_ne_zero (p : ℕ) [Fact p.Prime] (a : Fin 3 → ZMod p) : phi2 p a ≠ 0 := by
  intro h0
  have := congrArg (fun v : Fin 10 → ZMod p => v 0) h0
  simp [phi2, coeff3] at this

lemma phi1_eq_implies_degLt3_2 {α : Type*} (p : ℕ) [NeZero p]
    (B : Finset α) (c : α → ZMod p) (S : α → (Fin 3 → ZMod p)) (a_star : Fin 3 → ZMod p)
    (hc : ∑ x ∈ B, c x • phi1 p (S x) = phi1 p a_star) :
    ∀ d ∈ degLt3_2, ∑ x ∈ B, c x * coeff3 p (S x) d = coeff3 p a_star d := by
  intro d hd
  simp only [degLt3_2, Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl
  · simpa [phi1, Finset.sum_apply, smul_eq_mul] using congrArg (fun v : Fin 4 → ZMod p => v 0) hc
  · simpa [phi1, Finset.sum_apply, smul_eq_mul] using congrArg (fun v : Fin 4 → ZMod p => v 1) hc
  · simpa [phi1, Finset.sum_apply, smul_eq_mul] using congrArg (fun v : Fin 4 → ZMod p => v 2) hc
  · simpa [phi1, Finset.sum_apply, smul_eq_mul] using congrArg (fun v : Fin 4 → ZMod p => v 3) hc

lemma phi2_eq_implies_degLt3_3 {α : Type*} (p : ℕ) [NeZero p]
    (B : Finset α) (c : α → ZMod p) (S : α → (Fin 3 → ZMod p)) (a_star : Fin 3 → ZMod p)
    (hc : ∑ x ∈ B, c x • phi2 p (S x) = phi2 p a_star) :
    ∀ d ∈ degLt3_3, ∑ x ∈ B, c x * coeff3 p (S x) d = coeff3 p a_star d := by
  intro d hd
  simp only [degLt3_3, Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simpa [phi2, Finset.sum_apply, smul_eq_mul] using congrArg (fun v : Fin 10 → ZMod p => v 0) hc
  · simpa [phi2, Finset.sum_apply, smul_eq_mul] using congrArg (fun v : Fin 10 → ZMod p => v 1) hc
  · simpa [phi2, Finset.sum_apply, smul_eq_mul] using congrArg (fun v : Fin 10 → ZMod p => v 2) hc
  · simpa [phi2, Finset.sum_apply, smul_eq_mul] using congrArg (fun v : Fin 10 → ZMod p => v 3) hc
  · simpa [phi2, Finset.sum_apply, smul_eq_mul] using congrArg (fun v : Fin 10 → ZMod p => v 4) hc
  · simpa [phi2, Finset.sum_apply, smul_eq_mul] using congrArg (fun v : Fin 10 → ZMod p => v 5) hc
  · simpa [phi2, Finset.sum_apply, smul_eq_mul] using congrArg (fun v : Fin 10 → ZMod p => v 6) hc
  · simpa [phi2, Finset.sum_apply, smul_eq_mul] using congrArg (fun v : Fin 10 → ZMod p => v 7) hc
  · simpa [phi2, Finset.sum_apply, smul_eq_mul] using congrArg (fun v : Fin 10 → ZMod p => v 8) hc
  · simpa [phi2, Finset.sum_apply, smul_eq_mul] using congrArg (fun v : Fin 10 → ZMod p => v 9) hc

/-- General demoted Han–Zhang construction on a finite set `U` of size `≥ 20 * p - 31 - 12 * r`:
peels `2p - 4 - 2r` `J^3`-blocks, `2r + 2` `J^2`-blocks, and 1 singleton `x_*` inside `U`,
giving `2p - 1` pairwise disjoint blocks `B ⊆ U` and `F_j = ∑_{x ∈ B j} c j x • [S x]`
such that `elemSymm p F - 1 ∈ J ^ (3 * p - 2 * r - 2)`. -/
lemma demoted_han_zhang_blocks {α : Type*} [DecidableEq α] (p r : ℕ) [Fact p.Prime]
    (hp3 : 3 ≤ p) (hr : 2 * r ≤ p - 3) (U : Finset α) (hU : 20 * p - 31 - 12 * r ≤ U.card)
    (S : α → (Fin 3 → ZMod p)) :
    ∃ (B : Fin (2 * p - 1) → Finset α) (c : Fin (2 * p - 1) → α → ZMod p),
      (∀ j, B j ⊆ U) ∧
      Pairwise (fun i j => Disjoint (B i) (B j)) ∧
      elemSymm p (fun j => ∑ x ∈ B j, c j x • AddMonoidAlgebra.single (S x) (1 : ZMod p)) - 1 ∈
        (augIdeal p p 3) ^ (3 * p - 2 * r - 2) := by
  let m₃ : ℕ := 2 * p - 4 - 2 * r
  let m₂ : ℕ := 2 * r + 2
  have hm₃_mul : m₃ * 10 < U.card := by omega
  obtain ⟨B₃, U₁, hB₃U, hU₁U, hB₃U₁, hB₃disj, hU₁card, _, hB₃span⟩ :=
    peel_many_blocks m₃ U hm₃_mul (fun x => phi2 p (S x)) (fun x _ => phi2_ne_zero p (S x))
  have hm₂_mul : m₂ * 4 < U₁.card := by omega
  obtain ⟨B₂, U₂, hB₂U₁, hU₂U₁, hB₂U₂, hB₂disj, hU₂card, _, hB₂span⟩ :=
    peel_many_blocks m₂ U₁ hm₂_mul (fun x => phi1 p (S x)) (fun x _ => phi1_ne_zero p (S x))
  have hU₂ne : U₂.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨x_star, hx_star⟩ := hU₂ne
  have hm_sum : m₃ + m₂ = 2 * p - 2 := by omega
  let B : Fin (2 * p - 1) → Finset α := fun j =>
    if h1 : j.val < m₃ then B₃ ⟨j.val, h1⟩
    else if h2 : j.val < m₃ + m₂ then B₂ ⟨j.val - m₃, by omega⟩
    else {x_star}
  have hBU : ∀ j, B j ⊆ U := by
    intro j; dsimp [B]; split_ifs with h1 h2
    · exact hB₃U _
    · exact (hB₂U₁ _).trans hU₁U
    · exact Finset.singleton_subset_iff.mpr (hU₁U (hU₂U₁ hx_star))
  have hBdisj : Pairwise (fun i j => Disjoint (B i) (B j)) := by
    intro i j hij
    by_cases hi1 : i.val < m₃
    · by_cases hj1 : j.val < m₃
      · simp only [B, hi1, hj1, ↓reduceDIte]
        exact hB₃disj (fun h => hij (Fin.ext (by simpa using congrArg Fin.val h)))
      · by_cases hj2 : j.val < m₃ + m₂
        · simp only [B, hi1, hj1, hj2, ↓reduceDIte]
          exact (hB₃U₁ ⟨i.val, hi1⟩).mono_right (hB₂U₁ ⟨j.val - m₃, by omega⟩)
        · simp only [B, hi1, hj1, hj2, ↓reduceDIte]
          exact Finset.disjoint_singleton_right.mpr
            (Finset.disjoint_right.mp (hB₃U₁ ⟨i.val, hi1⟩) (hU₂U₁ hx_star))
    · by_cases hi2 : i.val < m₃ + m₂
      · by_cases hj1 : j.val < m₃
        · simp only [B, hi1, hi2, hj1, ↓reduceDIte]
          exact ((hB₃U₁ ⟨j.val, hj1⟩).mono_right (hB₂U₁ ⟨i.val - m₃, by omega⟩)).symm
        · by_cases hj2 : j.val < m₃ + m₂
          · simp only [B, hi1, hi2, hj1, hj2, ↓reduceDIte]
            exact hB₂disj (fun h => hij (Fin.ext (by
              have := congrArg Fin.val h; dsimp at this; omega)))
          · simp only [B, hi1, hi2, hj1, hj2, ↓reduceDIte]
            exact Finset.disjoint_singleton_right.mpr
              (Finset.disjoint_right.mp (hB₂U₂ ⟨i.val - m₃, by omega⟩) hx_star)
      · by_cases hj1 : j.val < m₃
        · simp only [B, hi1, hi2, hj1, ↓reduceDIte]
          exact (Finset.disjoint_singleton_right.mpr
            (Finset.disjoint_right.mp (hB₃U₁ ⟨j.val, hj1⟩) (hU₂U₁ hx_star))).symm
        · by_cases hj2 : j.val < m₃ + m₂
          · simp only [B, hi1, hi2, hj1, hj2, ↓reduceDIte]
            exact (Finset.disjoint_singleton_right.mpr
              (Finset.disjoint_right.mp (hB₂U₂ ⟨j.val - m₃, by omega⟩) hx_star)).symm
          · exfalso; exact hij (Fin.ext (by omega))
  -- Choose weights c j
  let deg : Fin (2 * p - 1) → ℕ := fun j =>
    if j.val < m₃ then 3 else if j.val < m₃ + m₂ then 2 else 0
  have hcoeffs : ∀ j : Fin (2 * p - 1),
      ∃ c : α → ZMod p,
        ((∑ x ∈ B j, c x • AddMonoidAlgebra.single (S x) (1 : ZMod p)) -
          AddMonoidAlgebra.single (S x_star) 1 ∈ (augIdeal p p 3) ^ deg j) ∧
        (j.val = 2 * p - 2 →
          ∑ x ∈ B j, c x • AddMonoidAlgebra.single (S x) (1 : ZMod p) =
            AddMonoidAlgebra.single (S x_star) 1) := by
    intro j
    by_cases h1 : j.val < m₃
    · obtain ⟨c, hc⟩ := hB₃span ⟨j.val, h1⟩ x_star (hU₂U₁ hx_star)
      refine ⟨c, ?_, fun h => by omega⟩
      simp only [B, deg, h1, ↓reduceDIte, ↓reduceIte]
      exact block_sub_single_mem_pow3 p _ c S (S x_star) (phi2_eq_implies_degLt3_3 p _ c S _ hc)
    · by_cases h2 : j.val < m₃ + m₂
      · obtain ⟨c, hc⟩ := hB₂span ⟨j.val - m₃, by omega⟩ x_star hx_star
        refine ⟨c, ?_, fun h => by omega⟩
        simp only [B, deg, h1, h2, ↓reduceDIte, ↓reduceIte]
        exact block_sub_single_mem_pow2 p _ c S (S x_star) (phi1_eq_implies_degLt3_2 p _ c S _ hc)
      · refine ⟨fun _ => 1, ?_, ?_⟩
        · simp only [B, deg, h1, h2, ↓reduceDIte, ↓reduceIte, Finset.sum_singleton, one_smul, sub_self]
          exact Submodule.zero_mem _
        · intro _; simp [B, h1, h2]
  choose c hc_η hc_last using hcoeffs
  refine ⟨B, c, hBU, hBdisj, ?_⟩
  refine elemSymm_p_sub_one_mem (r := 3) (D := 3 * p - 2 * r - 2) (S x_star) _ deg hc_η
    (hc_last ⟨2 * p - 2, by omega⟩ rfl) ?_
  intro C hC hnotlast
  -- Split C into C₃ = {j ∈ C | j.val < m₃} and C₂ = {j ∈ C | m₃ ≤ j.val}
  let C₃ := C.filter (fun j : Fin (2 * p - 1) => j.val < m₃)
  let C₂ := C.filter (fun j : Fin (2 * p - 1) => ¬ j.val < m₃)
  have hC₂_card : C₂.card ≤ m₂ := by
    have hsub : C₂ ⊆ Finset.univ.filter (fun j : Fin (2 * p - 1) => m₃ ≤ j.val ∧ j.val < m₃ + m₂) := by
      intro j hj
      rw [Finset.mem_filter] at hj ⊢
      refine ⟨Finset.mem_univ _, by omega, ?_⟩
      have hne : j.val ≠ 2 * p - 2 := fun h => hnotlast (by
        have heq : (⟨2 * p - 2, by omega⟩ : Fin (2 * p - 1)) = j := Fin.ext h.symm
        rw [heq]; exact hj.1)
      have := j.isLt
      omega
    calc C₂.card
        ≤ (Finset.univ.filter (fun j : Fin (2 * p - 1) => m₃ ≤ j.val ∧ j.val < m₃ + m₂)).card :=
          Finset.card_le_card hsub
      _ = (Finset.Ico m₃ (m₃ + m₂)).card := by
          refine Finset.card_bij (fun j _ => j.val) ?_ ?_ ?_
          · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico] at hj ⊢; exact hj
          · intro a _ b _ h; exact Fin.ext h
          · intro b hb
            rw [Finset.mem_Ico] at hb
            exact ⟨⟨b, by omega⟩, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hb, rfl⟩
      _ = m₂ := by rw [Nat.card_Ico]; omega
  have hpart : C₃.card + C₂.card = p := by
    have h1 := Finset.card_filter_add_card_filter_not (s := C) (p := fun j : Fin (2 * p - 1) => j.val < m₃)
    dsimp only [C₃, C₂]
    omega
  have hsum : ∑ j ∈ C, deg j = 3 * C₃.card + 2 * C₂.card := by
    rw [← Finset.sum_filter_add_sum_filter_not C (fun j : Fin (2 * p - 1) => j.val < m₃)]
    have h3 : ∑ j ∈ C₃, deg j = 3 * C₃.card := by
      have : ∑ j ∈ C₃, deg j = ∑ _j ∈ C₃, 3 := Finset.sum_congr rfl fun j hj => by
        simp [deg, (Finset.mem_filter.mp hj).2]
      rw [this, Finset.sum_const, smul_eq_mul, mul_comm]
    have h2 : ∑ j ∈ C₂, deg j = 2 * C₂.card := by
      have : ∑ j ∈ C₂, deg j = ∑ _j ∈ C₂, 2 := Finset.sum_congr rfl fun j hj => by
        rw [Finset.mem_filter] at hj
        have hne : j.val ≠ 2 * p - 2 := fun h => hnotlast (by
          have heq : (⟨2 * p - 2, by omega⟩ : Fin (2 * p - 1)) = j := Fin.ext h.symm
          rw [heq]; exact hj.1)
        have hlt : j.val < m₃ + m₂ := by have := j.isLt; omega
        simp [deg, hj.2, hlt]
      rw [this, Finset.sum_const, smul_eq_mul, mul_comm]
    rw [h3, h2]
  omega

/-- **Lemma 6 (Sharpened Han–Zhang Bound for `r = 3`)**:
For every prime `p ≥ 3`, `s(C_p^3) ≤ 20 * p - 31`. -/
theorem sConstant_cube_le (p : ℕ) [Fact p.Prime] (hp3 : 3 ≤ p) :
    sConstant p (Fin 3 → ZMod p) ≤ 20 * p - 31 := by
  apply sConstant_le_of_forall
  intro S
  obtain ⟨B, c, _, hBdisj, hmem⟩ := demoted_han_zhang_blocks p 0 hp3 (by omega)
    (Finset.univ : Finset (Fin (20 * p - 31))) (by simp) S
  have heq : 3 * p - 2 * 0 - 2 = 3 * p - 2 := by omega
  rw [heq, augIdeal_cube_pow_eq_bot p, Ideal.mem_bot, sub_eq_zero] at hmem
  have h10 : (elemSymm p (fun j => ∑ x ∈ B j, c j x • AddMonoidAlgebra.single (S x) (1 : ZMod p))).coeff 0 ≠ 0 := by
    rw [hmem, AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]
    exact one_ne_zero
  unfold elemSymm at h10
  rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply] at h10
  obtain ⟨A, hA, hAne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h10
  rw [Finset.mem_powersetCard] at hA
  obtain ⟨I, hIcard, _, hIsum⟩ := exists_subset_of_prod_coeff_ne_zero B c S A hBdisj 0 hAne
  exact ⟨I, hIcard.trans hA.2, hIsum⟩

/-- **Lemma 6 Corollary**: For every prime `p ≥ 3`, `η(C_p^3) ≤ 19 * p - 30`. -/
theorem etaConstant_cube_le (p : ℕ) [Fact p.Prime] (hp3 : 3 ≤ p) :
    etaConstant p (Fin 3 → ZMod p) ≤ 19 * p - 30 := by
  have hS : ∀ S : Fin (20 * p - 31) → (Fin 3 → ZMod p), HasExactZeroSum p S := by
    have hle := sConstant_cube_le p hp3
    -- Directly apply the proof of sConstant_cube_le via Nat.sInf_mem
    have hne : {l : ℕ | ∀ S : Fin l → (Fin 3 → ZMod p), HasExactZeroSum p S}.Nonempty := by
      -- We already proved `sConstant_cube_le` by `sConstant_le_of_forall`, let's just reuse `demoted_han_zhang_blocks`!
      refine ⟨20 * p - 31, fun S => ?_⟩
      obtain ⟨B, c, _, hBdisj, hmem⟩ := demoted_han_zhang_blocks p 0 hp3 (by omega)
        (Finset.univ : Finset (Fin (20 * p - 31))) (by simp) S
      have heq : 3 * p - 2 * 0 - 2 = 3 * p - 2 := by omega
      rw [heq, augIdeal_cube_pow_eq_bot p, Ideal.mem_bot, sub_eq_zero] at hmem
      have h10 : (elemSymm p (fun j => ∑ x ∈ B j, c j x • AddMonoidAlgebra.single (S x) (1 : ZMod p))).coeff 0 ≠ 0 := by
        rw [hmem, AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]
        exact one_ne_zero
      unfold elemSymm at h10
      rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply] at h10
      obtain ⟨A, hA, hAne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h10
      rw [Finset.mem_powersetCard] at hA
      obtain ⟨I, hIcard, _, hIsum⟩ := exists_subset_of_prod_coeff_ne_zero B c S A hBdisj 0 hAne
      exact ⟨I, hIcard.trans hA.2, hIsum⟩
    exact hne.choose_spec |> fun _ => by
      have hmem := Nat.sInf_mem hne
      intro S
      exact hasExactZeroSum_mono hle (hmem (fun i => S (Fin.castLE hle i)))
  have h := sLeConstant_le_of_hasExactZeroSum (G := Fin 3 → ZMod p) (L := p) (B := 20 * p - 31)
    (by omega) (by omega) hS
  have heq : 20 * p - 31 - (p - 1) = 19 * p - 30 := by omega
  rwa [heq] at h

end Rank3Truncations

section J2Interpolation

/-- Affine-hyperplane fallback: if `phi1 p 0 ∉ span {phi1 p (S x) | x ∈ U}` and `|U| ≥ 6 * p - 5`,
then `U` contains a `p`-term zero-sum subsequence of `S`. -/
lemma exists_p_zeroSum_of_notMem_aff {α : Type*} [DecidableEq α] (p : ℕ) [Fact p.Prime]
    (U : Finset α) (hU : 6 * p - 5 ≤ U.card) (S : α → (Fin 3 → ZMod p))
    (hnot : phi1 p 0 ∉ Submodule.span (ZMod p) (Set.range (fun x : U => phi1 p (S x.val)))) :
    ∃ I ⊆ U, I.card = p ∧ ∑ x ∈ I, S x = 0 := by
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  set W := Submodule.span (ZMod p) (Set.range (fun x : U => phi1 p (S x.val)))
  obtain ⟨ψ, hψ0, hψW⟩ := W.exists_dual_map_eq_bot_of_notMem hnot inferInstance
  -- Define functional f(v) = -(ψ (phi1 p 0))⁻¹ * ψ (0, v₀, v₁, v₂), so f(S x) = 1 for all x ∈ U!
  have hψ_vanish : ∀ x ∈ U, ψ (phi1 p (S x)) = 0 := by
    intro x hx
    have hmem : ψ (phi1 p (S x)) ∈ W.map ψ :=
      Submodule.mem_map.mpr ⟨phi1 p (S x), Submodule.subset_span ⟨⟨x, hx⟩, rfl⟩, rfl⟩
    rw [hψW, Submodule.mem_bot] at hmem
    exact hmem
  let a : ZMod p := ψ (phi1 p 0)
  let v : Fin 3 → ZMod p := fun i =>
    -a⁻¹ * ψ (Pi.single (Fin.succ i) 1)
  have hdot : ∀ x ∈ U, ∑ i : Fin 3, v i * S x i = 1 := by
    intro x hx
    -- Expand phi1 p (S x) = phi1 p 0 + S x 0 • e₁ + S x 1 • e₂ + S x 2 • e₃
    have hdecomp : phi1 p (S x) =
        phi1 p 0 + S x 0 • Pi.single (1 : Fin 4) 1 + S x 1 • Pi.single (2 : Fin 4) 1 +
          S x 2 • Pi.single (3 : Fin 4) 1 := by
      ext j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      fin_cases j <;> simp [phi1, coeff3]
    have h0 := hψ_vanish x hx
    rw [hdecomp, map_add, map_add, map_add, map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
        smul_eq_mul] at h0
    have hsum : ∑ i : Fin 3, v i * S x i =
        -a⁻¹ * (S x 0 * ψ (Pi.single 1 1) + S x 1 * ψ (Pi.single 2 1) + S x 2 * ψ (Pi.single 3 1)) := by
      rw [Fin.sum_univ_three]
      dsimp [v]
      ring
    rw [hsum]
    have hlin : S x 0 * ψ (Pi.single 1 1) + S x 1 * ψ (Pi.single 2 1) + S x 2 * ψ (Pi.single 3 1) = -a := by
      dsimp [a]
      linear_combination h0
    rw [hlin, mul_neg, neg_mul, neg_neg, inv_mul_cancel₀ hψ0]
  -- Since U is nonempty (6p - 5 ≥ 7 > 0), some coordinate k : Fin 3 has v k ≠ 0
  have hUne : U.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨u₀, hu₀⟩ := hUne
  have hv_ne : ∃ k : Fin 3, v k ≠ 0 := by
    by_contra hall
    push Not at hall
    have h1 := hdot u₀ hu₀
    simp [hall] at h1
  obtain ⟨k, hvk⟩ := hv_ne
  -- Drop coordinate k to project Fin 3 → ZMod p to Fin 2 → ZMod p
  let proj : (Fin 3 → ZMod p) → (Fin 2 → ZMod p) := fun g i => g (k.succAbove i)
  -- Pick a subset of U of size 6p - 5 and apply sConstant_sq_le!
  obtain ⟨U₀, hU₀U, hU₀card⟩ := Finset.exists_subset_card_eq hU
  let e : Fin (6 * p - 5) ≃ U₀ := (Fintype.equivFinOfCardEq (by simp [hU₀card])).symm
  have hsq : ∀ T : Fin (6 * p - 5) → (Fin 2 → ZMod p), HasExactZeroSum p T := by
    have hle := sConstant_sq_le p
    have hne : {l : ℕ | ∀ T : Fin l → (Fin 2 → ZMod p), HasExactZeroSum p T}.Nonempty := by
      refine ⟨(p - 1) * Fintype.card (Fin 2 → ZMod p) + 1, fun T => ?_⟩
      have hcard : Fintype.card (Fin 2 → ZMod p) * (p - 1) <
          Fintype.card (Fin ((p - 1) * Fintype.card (Fin 2 → ZMod p) + 1)) := by
        simp only [Fintype.card_fin]; nlinarith
      obtain ⟨g, hg⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card T hcard
      have hge : p ≤ (Finset.univ.filter (fun i => T i = g)).card := by omega
      obtain ⟨I, hIsub, hIcard⟩ := Finset.exists_subset_card_eq hge
      refine ⟨I, hIcard, ?_⟩
      have : ∑ i ∈ I, T i = ∑ _i ∈ I, g := Finset.sum_congr rfl fun i hi => (Finset.mem_filter.mp (hIsub hi)).2
      rw [this, Finset.sum_const, hIcard]
      ext j; simp [nsmul_eq_mul]
    have hmem := Nat.sInf_mem hne
    intro T
    exact hasExactZeroSum_mono hle (hmem (fun i => T (Fin.castLE hle i)))
  obtain ⟨J, hJcard, hJsum⟩ := hsq (fun i => proj (S (e i).val))
  let emb : Fin (6 * p - 5) ↪ α := ⟨fun i => (e i).val, fun a b h => e.injective (Subtype.ext h)⟩
  let I : Finset α := J.map emb
  have hIU : I ⊆ U := by
    intro x hx
    rcases Finset.mem_map.mp hx with ⟨i, _, rfl⟩
    exact hU₀U (e i).property
  have hIcard : I.card = p := by simpa [I] using hJcard
  refine ⟨I, hIU, hIcard, ?_⟩
  -- For every j ≠ k, ∑_{x ∈ I} S x j = 0 directly from hJsum; and then coordinate k follows from v·S = 1!
  have hother : ∀ j : Fin 3, j ≠ k → ∑ x ∈ I, S x j = 0 := by
    intro j hjk
    obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hjk
    have hi := congrArg (fun g : Fin 2 → ZMod p => g i) hJsum
    simp only [Finset.sum_apply, proj, Pi.zero_apply] at hi
    rw [Finset.sum_map]
    exact hi
  have hk_sum : ∑ x ∈ I, S x k = 0 := by
    have hdot_sum : ∑ x ∈ I, ∑ j : Fin 3, v j * S x j = (p : ZMod p) := by
      have : ∑ x ∈ I, ∑ j : Fin 3, v j * S x j = ∑ _x ∈ I, (1 : ZMod p) :=
        Finset.sum_congr rfl fun x hx => hdot x (hIU hx)
      rw [this, Finset.sum_const, hIcard, nsmul_eq_mul, mul_one]
    rw [ZMod.natCast_self, Finset.sum_comm] at hdot_sum
    rw [Finset.sum_eq_single k] at hdot_sum
    · rw [← Finset.mul_sum] at hdot_sum
      exact (mul_eq_zero.mp hdot_sum).resolve_left hvk
    · intro j _ hjk
      rw [← Finset.mul_sum, hother j hjk, mul_zero]
    · intro hk'; exact absurd (Finset.mem_univ k) hk'
  ext j
  rw [Finset.sum_apply, Pi.zero_apply]
  by_cases hjk : j = k
  · rwa [hjk]
  · exact hother j hjk

/-- Minimal spanning subset for `phi1 p 0`: if `phi1 p 0 ∈ span {phi1 p (S x) | x ∈ U}`, then
there exists `C ⊆ U` with `1 ≤ C.card ≤ 4` and weights `μ : α → ZMod p` such that
`∑ x ∈ C, μ x • phi1 p (S x) = phi1 p 0` (hence `1 - ∑ x ∈ C, μ x • [S x] ∈ J^2`). -/
lemma peel_one_zero_aff_block {α : Type*} [DecidableEq α] (p : ℕ) [Fact p.Prime]
    (U : Finset α) (hUne : U.Nonempty) (S : α → (Fin 3 → ZMod p))
    (hmem : phi1 p 0 ∈ Submodule.span (ZMod p) (Set.range (fun x : U => phi1 p (S x.val)))) :
    ∃ (C : Finset α) (μ : α → ZMod p),
      C ⊆ U ∧ C.card ≤ 4 ∧
      (1 - ∑ x ∈ C, μ x • AddMonoidAlgebra.single (S x) (1 : ZMod p)) ∈ (augIdeal p p 3) ^ 2 := by
  obtain ⟨B, hBU, _, hBle, hBspan⟩ :=
    peel_linear_basis U hUne (fun x => phi1 p (S x)) (fun x _ => phi1_ne_zero p (S x))
  -- Since every φ(u) (u ∈ U) is in span(φ '' B), span(φ '' U) ≤ span(φ '' B), so phi1 p 0 ∈ span(φ '' B)!
  have hsub : Submodule.span (ZMod p) (Set.range (fun x : U => phi1 p (S x.val))) ≤
      Submodule.span (ZMod p) (Set.range (fun x : B => phi1 p (S x.val))) := by
    rw [Submodule.span_le]
    rintro _ ⟨⟨u, hu⟩, rfl⟩
    obtain ⟨c, hc⟩ := hBspan u hu
    change phi1 p (S u) ∈ _
    rw [← hc]
    exact Submodule.sum_mem _ fun x hx =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨x, hx⟩, rfl⟩)
  have hmemB := hsub hmem
  rw [Finsupp.mem_span_range_iff_exists_finsupp] at hmemB
  rcases hmemB with ⟨f, hf⟩
  let μ : α → ZMod p := fun x => if hx : x ∈ B then f ⟨x, hx⟩ else 0
  have hμ : ∑ x ∈ B, μ x • phi1 p (S x) = phi1 p 0 := by
    rw [← hf, Finsupp.sum_fintype f (fun i a => a • phi1 p (S i.val)) (fun _ => zero_smul _ _)]
    rw [← Finset.sum_attach B (fun x => μ x • phi1 p (S x))]
    refine Finset.sum_congr rfl fun x _ => by simp [μ, x.property]
  refine ⟨B, μ, hBU, hBle, ?_⟩
  have h2 := block_sub_single_mem_pow2 p B μ S 0 (phi1_eq_implies_degLt3_2 p B μ S 0 hμ)
  have hneg := ((augIdeal p p 3) ^ 2).neg_mem h2
  have heq : -((∑ x ∈ B, μ x • AddMonoidAlgebra.single (S x) (1 : ZMod p)) -
      AddMonoidAlgebra.single (0 : Fin 3 → ZMod p) (1 : ZMod p)) =
      1 - ∑ x ∈ B, μ x • AddMonoidAlgebra.single (S x) (1 : ZMod p) := by
    rw [AddMonoidAlgebra.one_def]; abel
  rwa [heq] at hneg

/-- Extract `r` disjoint `J^2`-blocks around `0` (size `≤ 4` each), or find a `p`-term zero-sum
subsequence via the affine-hyperplane fallback. -/
lemma peel_r_zero_blocks_or_zeroSum {α : Type*} [DecidableEq α] (p : ℕ) [Fact p.Prime]
    (r : ℕ) (U : Finset α) (hU : 6 * p - 5 + 4 * r ≤ U.card) (S : α → (Fin 3 → ZMod p)) :
    (∃ I ⊆ U, I.card = p ∧ ∑ x ∈ I, S x = 0) ∨
    (∃ (C : Fin r → Finset α) (μ : Fin r → α → ZMod p) (U' : Finset α),
      (∀ i, C i ⊆ U) ∧ U' ⊆ U ∧
      (∀ i, Disjoint (C i) U') ∧
      Pairwise (fun i j => Disjoint (C i) (C j)) ∧
      U.card - 4 * r ≤ U'.card ∧
      (∀ i, 1 - ∑ x ∈ C i, μ i x • AddMonoidAlgebra.single (S x) (1 : ZMod p) ∈ (augIdeal p p 3) ^ 2)) := by
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  induction r generalizing U with
  | zero =>
    right
    exact ⟨Fin.elim0, Fin.elim0, U, fun i => i.elim0, Finset.Subset.rfl, fun i => i.elim0,
      fun i => i.elim0, by simp, fun i => i.elim0⟩
  | succ r ih =>
    by_cases hmem : phi1 p 0 ∈ Submodule.span (ZMod p) (Set.range (fun x : U => phi1 p (S x.val)))
    · have hUne : U.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨C₀, μ₀, hC₀U, hC₀le, hC₀J⟩ := peel_one_zero_aff_block p U hUne S hmem
      let U₁ := U \ C₀
      have hU₁card : U.card - 4 ≤ U₁.card := by
        rw [Finset.card_sdiff_of_subset hC₀U]; omega
      rcases ih U₁ (by omega) with ⟨I, hIU₁, hIcard, hIsum⟩ |
        ⟨C, μ, U', hCU₁, hU'U₁, hCU', hCdisj, hU'card, hCJ⟩
      · left; exact ⟨I, hIU₁.trans Finset.sdiff_subset, hIcard, hIsum⟩
      · right
        refine ⟨Fin.cons C₀ C, Fin.cons μ₀ μ, U', ?_, hU'U₁.trans Finset.sdiff_subset, ?_, ?_, ?_, ?_⟩
        · intro i; refine Fin.cases (by simpa using hC₀U) (fun j => by simpa using (hCU₁ j).trans Finset.sdiff_subset) i
        · intro i
          refine Fin.cases ?_ (fun j => by simpa using hCU' j) i
          simp only [Fin.cons_zero]
          exact Finset.disjoint_sdiff.mono_right hU'U₁
        · intro i j hij
          revert hij
          refine Fin.cases ?_ ?_ i
          · refine Fin.cases (fun h => absurd rfl h) ?_ j
            intro b _; simp only [Fin.cons_zero, Fin.cons_succ]
            exact Finset.disjoint_sdiff.mono_right (hCU₁ b)
          · intro a
            refine Fin.cases ?_ ?_ j
            · intro _; simp only [Fin.cons_zero, Fin.cons_succ]
              exact (Finset.disjoint_sdiff.mono_right (hCU₁ a)).symm
            · intro b hab
              have hab' : a ≠ b := fun h => hab (by rw [h])
              simpa using hCdisj hab'
        · omega
        · intro i; refine Fin.cases (by simpa using hC₀J) (fun j => by simpa using hCJ j) i
    · left
      exact exists_p_zeroSum_of_notMem_aff p U (by omega) S hmem

/-- **Lemma 6' (`J^2`-Factor Polynomial-Ring Interpolation Theorem)**:
For every prime `p ≥ 3` and every `0 ≤ r ≤ (p - 3) / 2`,
`s_{≤ p + r}(C_p^3) ≤ 19 * p - 30 - 8 * r`. -/
theorem sLeConstant_j2_interp_le (p r : ℕ) [Fact p.Prime] (hp3 : 3 ≤ p) (hr : 2 * r ≤ p - 3) :
    sLeConstant (p + r) (Fin 3 → ZMod p) ≤ 19 * p - 30 - 8 * r := by
  apply sLeConstant_le_of_forall
  set N := 19 * p - 30 - 8 * r
  intro S
  have hN_guard : 6 * p - 5 + 4 * r ≤ (Finset.univ : Finset (Fin N)).card := by
    simp only [Finset.card_univ, Fintype.card_fin]; omega
  rcases peel_r_zero_blocks_or_zeroSum p r Finset.univ hN_guard S with
    ⟨I, _, hIcard, hIsum⟩ | ⟨C, μ, U', _, _, hCU', hCdisj, hU'card, hCJ⟩
  · -- Affine-hyperplane fallback yielded a p-term zero-sum directly!
    exact ⟨I, Finset.card_pos.mp (by omega), by omega, hIsum⟩
  · -- Normal branch: pad U' with p - 1 copies of 0 in type `Option` / `Fin N ⊕ Fin (p - 1)`
    by_contra hno
    unfold HasBoundedZeroSum at hno
    push Not at hno
    let α := Fin N ⊕ Fin (p - 1)
    let W : α → (Fin 3 → ZMod p) := Sum.elim S (fun _ => 0)
    let U_pad : Finset α :=
      U'.image Sum.inl ∪ (Finset.univ : Finset (Fin (p - 1))).image Sum.inr
    have hU_pad_card : 20 * p - 31 - 12 * r ≤ U_pad.card := by
      have hdisj_pad : Disjoint (U'.image Sum.inl) ((Finset.univ : Finset (Fin (p - 1))).image Sum.inr) := by
        rw [Finset.disjoint_left]
        intro x h1 h2
        rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩
        exact Sum.inl_ne_inr h.symm
      rw [Finset.card_union_of_disjoint hdisj_pad,
          Finset.card_image_of_injective _ Sum.inl_injective,
          Finset.card_image_of_injective _ Sum.inr_injective,
          Finset.card_univ, Fintype.card_fin]
      simp only [Finset.card_univ, Fintype.card_fin] at hU'card
      omega
    obtain ⟨B, c, hBU_pad, hBdisj, hPmem⟩ :=
      demoted_han_zhang_blocks p r hp3 hr U_pad hU_pad_card W
    let F : Fin (2 * p - 1) → AddMonoidAlgebra (ZMod p) (Fin 3 → ZMod p) := fun j =>
      ∑ x ∈ B j, c j x • AddMonoidAlgebra.single (W x) (1 : ZMod p)
    let G : Fin r → AddMonoidAlgebra (ZMod p) (Fin 3 → ZMod p) := fun i =>
      ∑ x ∈ C i, μ i x • AddMonoidAlgebra.single (S x) (1 : ZMod p)
    let P := elemSymm p F
    let Q := ∏ i : Fin r, (1 - G i)
    have hQmem : Q ∈ (augIdeal p p 3) ^ (2 * r) := by
      have hprod := prod_mem_ideal_pow ((augIdeal p p 3) ^ 2) (Finset.univ : Finset (Fin r))
        (fun i => 1 - G i) (fun i _ => hCJ i)
      rw [Finset.card_univ, Fintype.card_fin, ← pow_mul] at hprod
      exact hprod
    have hPQ : (P - 1) * Q = 0 := by
      have hmem : (P - 1) * Q ∈ (augIdeal p p 3) ^ (3 * p - 2) := by
        have heq : (3 * p - 2 * r - 2) + 2 * r = 3 * p - 2 := by omega
        rw [← heq, pow_add]
        exact Ideal.mul_mem_mul hPmem hQmem
      rw [augIdeal_cube_pow_eq_bot p, Ideal.mem_bot] at hmem
      exact hmem
    have hPQ_eq : P * Q = Q := sub_eq_zero.mp (by rw [sub_mul, one_mul] at hPQ; exact hPQ)
    -- Expand Q = ∑_{I ⊆ Fin r} (-1)^|I| • ∏_{i ∈ I} G i
    have hQ_expand : Q = ∑ I : Finset (Fin r), (-1 : ZMod p) ^ I.card • ∏ i ∈ I, G i := by
      dsimp [Q]
      have h1 : ∀ i : Fin r, (1 : AddMonoidAlgebra (ZMod p) (Fin 3 → ZMod p)) - G i = (-G i) + 1 :=
        fun i => by ring
      simp_rw [h1]
      rw [Finset.prod_add]
      refine Finset.sum_congr rfl fun I _ => ?_
      rw [Finset.prod_const_one, mul_one]
      clear h1
      induction I using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.card_insert_of_notMem ha,
            ih (Finset.mem_univ s), pow_succ', neg_mul, mul_smul_comm, neg_mul, one_mul, neg_smul]
    -- Show Q.coeff 0 = 1!
    have hQ_coeff : Q.coeff 0 = 1 := by
      rw [hQ_expand, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
      rw [Finset.sum_eq_single (∅ : Finset (Fin r))]
      · simp only [Finset.card_empty, pow_zero, Finset.prod_empty, one_smul,
          AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]
      · intro I _ hIne
        rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul]
        suffices h0 : (∏ i ∈ I, G i).coeff 0 = 0 by rw [h0, mul_zero]
        by_contra hne
        obtain ⟨J, hJcard, _, hJsum⟩ :=
          exists_subset_of_prod_coeff_ne_zero C μ S I hCdisj 0 hne
        have hIpos : 0 < I.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hIne)
        have hIle : I.card ≤ r := by have := Finset.card_le_univ I; simpa using this
        exact hno J (Finset.card_pos.mp (by omega)) (by omega) hJsum
      · intro h; exact absurd (Finset.mem_univ _) h
    -- Show (P * Q).coeff 0 = 0!
    have hPQ_coeff : (P * Q).coeff 0 = 0 := by
      dsimp [P, elemSymm]
      rw [hQ_expand, Finset.sum_mul]
      rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
      refine Finset.sum_eq_zero fun A hA => ?_
      rw [Finset.mem_powersetCard] at hA
      rw [Finset.mul_sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
      refine Finset.sum_eq_zero fun I _ => ?_
      rw [mul_smul_comm, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul]
      suffices h0 : ((∏ j ∈ A, F j) * (∏ i ∈ I, G i)).coeff 0 = 0 by rw [h0, mul_zero]
      by_contra hne
      -- Combine blocks B j (in α) and C i.image Sum.inl (in α) as one disjoint family over Fin (2p-1) ⊕ Fin r!
      let B_all : Fin (2 * p - 1) ⊕ Fin r → Finset α :=
        Sum.elim B (fun i => (C i).image Sum.inl)
      let c_all : Fin (2 * p - 1) ⊕ Fin r → α → ZMod p :=
        Sum.elim c (fun i => Sum.elim (μ i) (fun _ => 0))
      have hB_all_disj : Pairwise (fun u v => Disjoint (B_all u) (B_all v)) := by
        intro u v huv
        rcases u with j₁ | i₁ <;> rcases v with j₂ | i₂
        · exact hBdisj (fun h => huv (congrArg Sum.inl h))
        · rw [Finset.disjoint_left]
          intro x hx1 hx2
          rcases Finset.mem_image.mp hx2 with ⟨y, hyC, rfl⟩
          have hxU := hBU_pad j₁ hx1
          simp only [U_pad, Finset.mem_union, Finset.mem_image] at hxU
          rcases hxU with ⟨z, hzU', hzy⟩ | ⟨_, _, h⟩
          · have hyeq : z = y := Sum.inl_injective hzy
            subst hyeq
            exact Finset.disjoint_left.mp (hCU' i₂) hyC hzU'
          · exact Sum.inl_ne_inr h.symm
        · rw [Finset.disjoint_left]
          intro x hx1 hx2
          rcases Finset.mem_image.mp hx1 with ⟨y, hyC, rfl⟩
          have hxU := hBU_pad j₂ hx2
          simp only [U_pad, Finset.mem_union, Finset.mem_image] at hxU
          rcases hxU with ⟨z, hzU', hzy⟩ | ⟨_, _, h⟩
          · have hyeq : z = y := Sum.inl_injective hzy
            subst hyeq
            exact Finset.disjoint_left.mp (hCU' i₁) hyC hzU'
          · exact Sum.inl_ne_inr h.symm
        · have hi : i₁ ≠ i₂ := fun h => huv (congrArg Sum.inr h)
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          rcases Finset.mem_image.mp hx1 with ⟨y₁, hy₁, rfl⟩
          rcases Finset.mem_image.mp hx2 with ⟨y₂, hy₂, heq⟩
          have := Sum.inl_injective heq
          subst this
          exact Finset.disjoint_left.mp (hCdisj hi) hy₁ hy₂
      let AI : Finset (Fin (2 * p - 1) ⊕ Fin r) := A.image Sum.inl ∪ I.image Sum.inr
      have hdisj_AI : Disjoint (A.image Sum.inl) (I.image Sum.inr) := by
        rw [Finset.disjoint_left]
        intro x h1 h2
        rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩
        exact Sum.inl_ne_inr h.symm
      have hprod_eq : (∏ j ∈ A, F j) * (∏ i ∈ I, G i) =
          ∏ u ∈ AI, ∑ x ∈ B_all u, c_all u x • AddMonoidAlgebra.single (W x) (1 : ZMod p) := by
        dsimp [AI]
        rw [Finset.prod_union hdisj_AI,
            Finset.prod_image (fun a _ b _ h => Sum.inl_injective h),
            Finset.prod_image (fun a _ b _ h => Sum.inr_injective h)]
        congr 1
        refine Finset.prod_congr rfl fun i _ => ?_
        dsimp [G, B_all, c_all, W]
        rw [Finset.sum_image (fun a _ b _ h => Sum.inl_injective h)]
        rfl
      rw [hprod_eq] at hne
      obtain ⟨K, hKcard, _, hKsum⟩ :=
        exists_subset_of_prod_coeff_ne_zero B_all c_all W AI hB_all_disj 0 hne
      let K_orig : Finset (Fin N) := Finset.univ.filter (fun x : Fin N => Sum.inl x ∈ K)
      let K_pad : Finset (Fin (p - 1)) := Finset.univ.filter (fun y : Fin (p - 1) => Sum.inr y ∈ K)
      have hK_eq : K = K_orig.image Sum.inl ∪ K_pad.image Sum.inr := by
        ext x
        rcases x with a | b
        · simp [K_orig, Sum.inl_injective.eq_iff]
        · simp [K_pad, Sum.inr_injective.eq_iff]
      have hK_split : K_orig.card + K_pad.card = K.card := by
        have hd : Disjoint (K_orig.image Sum.inl) (K_pad.image Sum.inr) := by
          rw [Finset.disjoint_left]
          intro x h1 h2
          rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
          rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩
          exact Sum.inl_ne_inr h.symm
        conv_rhs => rw [hK_eq, Finset.card_union_of_disjoint hd,
          Finset.card_image_of_injective _ Sum.inl_injective,
          Finset.card_image_of_injective _ Sum.inr_injective]
      have hAI_card : AI.card = p + I.card := by
        dsimp [AI]
        rw [Finset.card_union_of_disjoint hdisj_AI,
            Finset.card_image_of_injective _ Sum.inl_injective,
            Finset.card_image_of_injective _ Sum.inr_injective, hA.2]
      have hpad_le : K_pad.card ≤ p - 1 := by
        have := Finset.card_le_univ K_pad; simpa using this
      have hIle : I.card ≤ r := by
        have := Finset.card_le_univ I; simpa using this
      have hKorig_sum : ∑ x ∈ K_orig, S x = 0 := by
        have hd : Disjoint (K_orig.image Sum.inl) (K_pad.image Sum.inr) := by
          rw [Finset.disjoint_left]
          intro x h1 h2
          rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
          rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩
          exact Sum.inl_ne_inr h.symm
        rw [hK_eq, Finset.sum_union hd,
            Finset.sum_image (fun a _ b _ h => Sum.inl_injective h),
            Finset.sum_image (fun a _ b _ h => Sum.inr_injective h)] at hKsum
        simpa [W] using hKsum
      exact hno K_orig (Finset.card_pos.mp (by omega)) (by omega) hKorig_sum
    rw [hPQ_eq] at hPQ_coeff
    rw [hQ_coeff] at hPQ_coeff
    exact one_ne_zero hPQ_coeff

end J2Interpolation

end DavenportC53
