/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import Mathlib
public import DavenportC53.Defs
public import DavenportC53.GroupRingOlson
public import DavenportC53.FreezeSchmid
public import DavenportC53.DoubleDavenport
public import DavenportC53.HanZhang
public import DavenportC53.SmallPrimes
public import DavenportC53.Telescoping
public import DavenportC53.ReiherSq
public import DavenportC53.TwoPack
public import DavenportC53.SteinitzTwoPack
public import DavenportC53.EtaFive47
public import DavenportC53.MatroidUnion
public import DavenportC53.QuadricGeometry
public import DavenportC53.QuadricLemmaA
public import DavenportC53.EtaSeven94

@[expose] public section

open scoped BigOperators

/-!
# Prime `p = 7` Linear Bound and Global Combination (`C_53 ≤ 461 / 142 < 13 / 4`)

This module proves:
1. Local linear bounds for `p = 7` (`A(7) = 30`), `p = 13` (`A(13) = 69`), and `p = 17` (`A(17) = 94`).
2. The global pointwise theorem `normalizedDavenport_le_461_div_142`: for every integer `n ≥ 2`,
   `(D(C_n^3) - 1) / (n - 1) ≤ 461 / 142`.
3. The supremum bounds `C53_ge_three`, `C53_le_461_div_142`, `C53_lt_13_div_4`, and `C53_le_four`.

## References

- T. Tao, *Optimization Problems — Constant 53a* (`C_53`):
  https://teorth.github.io/optimizationproblems/constants/53a.html
- `google-deepmind/formal-conjectures`, pull request #9075
  (`FormalConjectures/OptimizationConstants/53a.lean`).
- J. E. Olson, *A combinatorial problem on finite Abelian groups, I*, J. Number Theory 1 (1969), 8–10.
- M. Freeze and W. A. Schmid, *Remarks on a generalization of the Davenport constant*,
  Discrete Math. 310 (2010), 3373–3389 (Proposition 3.1(3)), doi:10.1016/j.disc.2010.07.028.
- G. Bhowmik and J.-C. Schlage-Puchta, *Davenport's constant for groups with large exponent*,
  Contemp. Math. 579 (2012), Lemma 2.1 (rank-three case), doi:10.1090/conm/579/11515.
- C. Reiher, *On Kemnitz' conjecture concerning lattice-points in the plane*,
  Ramanujan J. 13 (2007), 333–337.
- D. Han and H. Zhang, *On the Erdős–Ginzburg–Ziv Problem for `ℤ_n^r`*,
  arXiv:2610.40095 (2026), Theorem 1.1 and Proposition 3.1 (polynomial method).
  For the sharper rank-three estimates in `HanZhang.lean`, see Xiang below.
- S. Zhang, *On some zero-sum invariants for abelian groups of rank three*,
  arXiv:2310.05458v1 (2023), Theorem 1.6 (specialize to `p = 3`, `n = 1`).
- L. E. Dickson, *Linear Groups: With an Exposition of the Galois Field Theory* (1901).
- J. Edmonds, *Minimum partition of a matroid into independent subsets*,
  J. Res. Nat. Bur. Standards Sect. B 69B (1965), 67–72.
- C. Xiang, `xccElephant/davenport-c53-lean` (2026, MIT): prior listed bound `C_53 ≤ 56 / 17`.
- L. Eriksson, `lluiseriksson/davenport-c53-steinitz` (2026, MIT): prior listed bound `C_53 ≤ 62 / 19`.
- D. Wright, *A short zero-sum lemma for the rank-three Davenport constant*,
  16 Dec 2026 (Tao entry NW2026-53a, `463 / 142`, starred).
  Wright's `s_{≤ 9}(C_7^3) ≤ 79` is proved here as `sLeConstant_seven_9_le`.
  https://github.com/d3lefts/d3lefts/blob/3f2d5f2d8e8a9808b32c751ff92968b620ca7514/research/optimization-constants/2026-12-16/53a/PROOF.md
- The previous upper bound `231 / 71` was proposed in two contributions dated 17 Dec 2026:
  A. Houlberg, doi:10.5281/zenodo.25334452, https://github.com/teorth/optimizationproblems/pull/1084
  and N. Tiruviluamala, https://github.com/teorth/optimizationproblems/pull/1092.
-/

namespace DavenportC53

private local instance instFactPrimeSevenGlobal : Fact (Nat.Prime 7) := ⟨by decide⟩

/-! ### Part 1: `s_{≤ 9}(C_7^3) ≤ 79` and `s_{≤ 8}(C_7^3) ≤ 87` (Purely Algebraic via `QuadricLemmaA`) -/

private lemma hgeom_dickson_seven {N r M L F : ℕ}
    (S : Fin N → Fin 3 → ZMod 7) (hno : ¬ HasBoundedZeroSum (7 + r) S)
    (R Y : Finset (Fin N)) (w : Fin 10 → ZMod 7) (j : ℕ)
    (_hQ0 : (quadFormOfDual 7 w).q0 = 1) (hrk : 3 ≤ (quadFormOfDual 7 w).homogRank)
    (hRQ : ∀ x ∈ R, (quadFormOfDual 7 w).eval (S x) = 0)
    (hYR : Y ⊆ R) (hhY : hRank 7 S Y = 3) (hjl : j + lRank 7 S Y ≤ 9)
    (hYcard : (Y.card : ℤ) ≥ 3 * (M : ℤ) + (L : ℤ) * (lRank 7 S Y : ℤ) + (F : ℤ) - (j : ℤ))
    (hgt_dickson : 56 < 3 * M + 9 * L + F)
    (hgt_aff : ∀ l : ℕ, 3 ≤ l → l ≤ 4 →
      (24 : ℤ) < 3 * (M : ℤ) + (L : ℤ) * (l : ℤ) + (F : ℤ) - ((9 - l : ℕ) : ℤ))
    (hgt_cubic : ∀ l : ℕ, 5 ≤ l → l ≤ 8 →
      (35 : ℤ) < 3 * (M : ℤ) + (L : ℤ) * (l : ℤ) + (F : ℤ) - ((9 - l : ℕ) : ℤ)) :
    (2 - 1) * (Y.image S).card < Y.card := by
  by_cases hj0 : j = 0
  · have h56 : (Y.image S).card ≤ 7 ^ 2 + 7 :=
      (Finset.card_le_card fun v hv => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        rcases Finset.mem_image.mp hv with ⟨x, hx, rfl⟩
        exact hRQ x (hYR hx)).trans
        (card_quadric_zeros_le_sq_add (p := 7) (by decide) (quadFormOfDual 7 w) hrk)
    have hl3 : 3 ≤ lRank 7 S Y := hhY ▸ hRank_le_lRank S Y
    by_cases hl9 : lRank 7 S Y = 9
    · subst hj0; rw [hl9] at hYcard; omega
    · have hl5 : 5 ≤ lRank 7 S Y := by
        by_contra hlt5; push Not at hlt5
        have hgt24 : 4 * 7 - 4 < Y.card := by
          have h1 := hgt_aff (lRank 7 S Y) hl3 (by omega)
          subst hj0; omega
        have hl5' := lRank_ge_five_of_card_gt_affine_plane (p := 7) S Y hgt24
          (fun v => card_point_le_of_no_zeroSum (r := r) S hno Y v)
          (fun φ c hφ => card_affine_plane_le_of_no_zeroSum (r := r) S hno Y φ c hφ)
        omega
      obtain ⟨Q₂, hYQ₂, hindep⟩ :=
        exists_indep_quadForm_of_lRank_le_eight (p := 7) (by decide) S Y w (fun x hx => hRQ x (hYR hx)) (by omega)
      have h35 : (Y.image S).card ≤ 5 * 7 :=
        card_inter_two_quadrics_le (p := 7) (by decide) (quadFormOfDual 7 w) Q₂ hrk hindep
          (fun v hv => by rcases Finset.mem_image.mp hv with ⟨x, hx, rfl⟩; exact hRQ x (hYR hx))
          (fun v hv => by rcases Finset.mem_image.mp hv with ⟨x, hx, rfl⟩; exact hYQ₂ x hx)
      have hgt35 := hgt_cubic (lRank 7 S Y) hl5 (by omega)
      subst hj0; omega
  · exact hgeom_cubic_of_j_pos (p := 7) (r := r) (z := 2) (by decide) S hno R Y w j hrk hRQ hYR hhY hjl
      (by omega) (by decide) (by simpa using hYcard)
      (fun l hl3 hl4 => by simpa using hgt_aff l hl3 hl4)
      (fun l hl5 hl8 => by simpa using hgt_cubic l hl5 hl8)

/-- **`s_{≤ 9}(C_7^3) ≤ 79`**: purely algebraic via `quadric_reserve_contradiction` + Dickson `≤ 56` + cubic `≤ 35`. -/
theorem sLeConstant_seven_9_le :
    sLeConstant 9 (Fin 3 → ZMod 7) ≤ 79 := by
  apply sLeConstant_le_of_forall
  intro S
  by_contra hno
  -- Step 1: peel 2 type-1 blocks (deg 4, leaving |R| ≥ 71)
  have hpeel2 := peel_r_zero_blocks_or_zeroSum_reiher (p := 7) (t := 2)
    (Finset.univ : Finset (Fin 79)) (by simp) S
  rcases hpeel2 with ⟨I, _, hIcard, hIsum⟩ | ⟨P_blk, P_μ, R, _, _, hPR_disj, hP_disj, hR_sum, hP_J2⟩
  · exact hno ⟨I, Finset.card_pos.mp (by omega), by omega, hIsum⟩
  have hR_ge71 : 71 ≤ R.card := by simp at hR_sum; omega
  have hPmem : ∏ i : Fin 2,
      (1 - ∑ x ∈ P_blk i, P_μ i x • AddMonoidAlgebra.single (S x) (1 : ZMod 7)) ∈
      (augIdeal 7 7 3) ^ 4 := by
    have h := prod_mem_ideal_pow_deg (augIdeal 7 7 3) (Finset.univ : Finset (Fin 2))
      (fun i => 1 - ∑ x ∈ P_blk i, P_μ i x • AddMonoidAlgebra.single (S x) (1 : ZMod 7))
      (fun _ => 2) (fun i _ => hP_J2 i)
    simpa using h
  by_cases hphi2_R : phi2 7 0 ∈ Submodule.span (ZMod 7) (Set.range fun x : R => phi2 7 (S x.val))
  · -- Peel 1 type-2 block Q_blk (deg 3, size ≤ 10), then 6 more type-1 blocks (deg 12): 2+1+6=9 blocks, deg 19!
    obtain ⟨b, hb_le, Q_blk, Q_lam, U, hQR, hUR, hQU_disj, hQ_disj, _, hU_card, hQ_lam, _, hQ_stop⟩ :=
      peel_phi2_zero_upto 7 1 R S
    have hb1 : b = 1 := by
      by_contra hne
      have hb0 : b = 0 := by omega
      subst hb0
      have hUR_eq : U = R := Finset.eq_of_subset_of_card_le hUR (by omega)
      exact hQ_stop (by omega) (hUR_eq ▸ hphi2_R)
    subst hb1
    have hU_ge61 : 61 ≤ U.card := by omega
    have hpeel6 := peel_r_zero_blocks_or_zeroSum_reiher (p := 7) (t := 6) U (by omega) S
    rcases hpeel6 with ⟨I, _, hIcard, hIsum⟩ | ⟨C_blk, C_μ, _, hCU, _, _, hC_disj, _, hC_J2⟩
    · exact hno ⟨I, Finset.card_pos.mp (by omega), by omega, hIsum⟩
    have hQ_J3 : ∀ j : Fin 1,
        1 - ∑ x ∈ Q_blk j, Q_lam j x • AddMonoidAlgebra.single (S x) (1 : ZMod 7) ∈ (augIdeal 7 7 3) ^ 3 :=
      fun j => by
        have h := block_sub_single_mem_pow3 7 (Q_blk j) (Q_lam j) S 0
          (phi2_eq_implies_degLt3_3 7 (Q_blk j) (Q_lam j) S 0 (hQ_lam j))
        have hneg := ((augIdeal 7 7 3) ^ 3).neg_mem h
        have heq : -((∑ x ∈ Q_blk j, Q_lam j x • AddMonoidAlgebra.single (S x) (1 : ZMod 7)) -
            AddMonoidAlgebra.single (0 : Fin 3 → ZMod 7) (1 : ZMod 7)) =
            1 - ∑ x ∈ Q_blk j, Q_lam j x • AddMonoidAlgebra.single (S x) (1 : ZMod 7) := by
          rw [AddMonoidAlgebra.one_def]; abel
        rwa [heq] at hneg
    have hPC_disj : ∀ i j, Disjoint (P_blk i) (C_blk j) := fun i j =>
      Disjoint.mono_right ((hCU j).trans hUR) (hPR_disj i)
    let PC_blk := Fin.append P_blk C_blk
    let PC_μ := Fin.append P_μ C_μ
    have hPC_J2 : ∀ j : Fin (2 + 6),
        1 - ∑ x ∈ PC_blk j, PC_μ j x • AddMonoidAlgebra.single (S x) (1 : ZMod 7) ∈ (augIdeal 7 7 3) ^ 2 := by
      intro j; refine Fin.addCases (fun i => ?_) (fun i => ?_) j
      · simpa [PC_blk, PC_μ] using hP_J2 i
      · simpa [PC_blk, PC_μ] using hC_J2 i
    have hPCQ_disj : ∀ i j, Disjoint (PC_blk i) (Q_blk j) := fun i j => by
      refine Fin.addCases (fun i' => ?_) (fun i' => ?_) i
      · simp only [PC_blk, Fin.append_left]; exact Disjoint.mono_right (hQR j) (hPR_disj i')
      · simp only [PC_blk, Fin.append_right]; exact (Disjoint.mono_right (hCU i') (hQU_disj j)).symm
    exact direct_product_contradiction (p := 7) (r := 2) (tot := (2 + 6) + 1) S hno (by omega)
      (Fin.append PC_blk Q_blk) (Fin.append PC_μ Q_lam)
      (pairwise_disjoint_append (pairwise_disjoint_append hP_disj hC_disj hPC_disj) hQ_disj hPCQ_disj)
      (by simpa using prod_blocks_mem_augIdeal_pow S PC_blk PC_μ Q_blk Q_lam hPC_J2 hQ_J3)
  · exact quadric_reserve_contradiction (p := 7) (r := 2) (d := 4)
      (M := 6) (L := 5) (z := 2) (F := 8) (by decide) S hno
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      P_blk P_μ hP_disj hPmem R (fun i => (hPR_disj i).symm) hphi2_R (by omega) (by omega)
      (fun w Y j hQ0 hrk hRQ hYR hhY hjl hYcard =>
        hgeom_dickson_seven (r := 2) (M := 6) (L := 5) (F := 8) S hno R Y w j hQ0 hrk hRQ hYR hhY hjl
          (by simpa using hYcard) (by decide) (fun l hl3 hl4 => by omega) (fun l hl5 hl8 => by omega))

/-- **`s_{≤ 8}(C_7^3) ≤ 87`**: purely algebraic via `quadric_reserve_contradiction` + pre-packed `Phi₂`-basis. -/
theorem sLeConstant_seven_8_le :
    sLeConstant 8 (Fin 3 → ZMod 7) ≤ 87 := by
  apply sLeConstant_le_of_forall
  intro S
  by_contra hno
  -- Case 0: phi2 7 0 ∉ span(phi2 '' univ) -> peel 1 type-1 block (d=2, |R| ≥ 83), M=4, L=7, z=2, F=8!
  by_cases hphi2_all : phi2 7 0 ∈ Submodule.span (ZMod 7)
      (Set.range fun x : (Finset.univ : Finset (Fin 87)) => phi2 7 (S x.val))
  · -- Peel 1 type-2 block A₁ (deg 3, size ≤ 10), leaving S₁ (|S₁| ≥ 77)!
    obtain ⟨b, hb_le, A_blk, A_lam, S₁, _, _, hAS₁, hA_disj, _, hS₁_card, hA_lam, _, hA_stop⟩ :=
      peel_phi2_zero_upto 7 1 (Finset.univ : Finset (Fin 87)) S
    have hb1 : b = 1 := by
      by_contra hne
      have hb0 : b = 0 := by omega
      subst hb0
      have hS₁_eq : S₁ = Finset.univ := Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simp at hS₁_card ⊢; omega)
      exact hA_stop (by omega) (hS₁_eq ▸ hphi2_all)
    subst hb1
    have hS₁_ge77 : 77 ≤ S₁.card := by simp at hS₁_card; omega
    have hA_J3 : ∀ j : Fin 1,
        1 - ∑ x ∈ A_blk j, A_lam j x • AddMonoidAlgebra.single (S x) (1 : ZMod 7) ∈ (augIdeal 7 7 3) ^ 3 :=
      fun j => by
        have h := block_sub_single_mem_pow3 7 (A_blk j) (A_lam j) S 0
          (phi2_eq_implies_degLt3_3 7 (A_blk j) (A_lam j) S 0 (hA_lam j))
        have hneg := ((augIdeal 7 7 3) ^ 3).neg_mem h
        have heq : -((∑ x ∈ A_blk j, A_lam j x • AddMonoidAlgebra.single (S x) (1 : ZMod 7)) -
            AddMonoidAlgebra.single (0 : Fin 3 → ZMod 7) (1 : ZMod 7)) =
            1 - ∑ x ∈ A_blk j, A_lam j x • AddMonoidAlgebra.single (S x) (1 : ZMod 7) := by
          rw [AddMonoidAlgebra.one_def]; abel
        rwa [heq] at hneg
    have hAmem : ∏ i : Fin 1,
        (1 - ∑ x ∈ A_blk i, A_lam i x • AddMonoidAlgebra.single (S x) (1 : ZMod 7)) ∈
        (augIdeal 7 7 3) ^ 3 := by simpa using hA_J3 0
    by_cases hphi2_S1 : phi2 7 0 ∈ Submodule.span (ZMod 7) (Set.range fun x : S₁ => phi2 7 (S x.val))
    · -- Peel a FULL Phi₂-basis B₁ of S₁ (size ≤ 10), leaving S₂ := S₁ \ B₁ (|S₂| ≥ 67)!
      have hS₁_ne : S₁.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨B₁, hB₁S₁, _, hB₁_le10, hB₁_span⟩ :=
        peel_linear_basis S₁ hS₁_ne (fun x => phi2 7 (S x)) (fun x _ => phi2_ne_zero 7 (S x))
      have hB₁_le10' : B₁.card ≤ 10 := by simpa [Module.finrank_fin_fun] using hB₁_le10
      let S₂ := S₁ \ B₁
      have hS₂_ge67 : 67 ≤ S₂.card := by
        have := Finset.card_sdiff_add_card_eq_card hB₁S₁; dsimp only [S₂]; omega
      have hB₁_span_all : ∀ v ∈ Submodule.span (ZMod 7) (Set.range fun x : S₁ => phi2 7 (S x.val)),
          v ∈ Submodule.span (ZMod 7) ((fun x => phi2 7 (S x)) '' (B₁ : Set (Fin 87))) := by
        intro v hv
        refine Submodule.span_le.mpr ?_ hv
        rintro _ ⟨⟨u, hu⟩, rfl⟩
        obtain ⟨c, hc⟩ := hB₁_span u hu
        change phi2 7 (S u) ∈ _; rw [← hc]
        exact Submodule.sum_mem _ fun x hx =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, hx, rfl⟩)
      by_cases hphi2_S2 : phi2 7 0 ∈ Submodule.span (ZMod 7) (Set.range fun x : S₂ => phi2 7 (S x.val))
      · -- Subcase 1b-i: peel a 3rd type-2 block A₃ from S₂ (|S₃| ≥ 57), plus 5 type-1 blocks -> 3+5=8 blocks, deg 19!
        obtain ⟨b3, hb3_le, A3_blk, A3_lam, S₃, hA3S2, hS3S2, hA3S3, hA3_disj, _, hS₃_card, hA3_lam, _, hA3_stop⟩ :=
          peel_phi2_zero_upto 7 1 S₂ S
        have hb3_1 : b3 = 1 := by
          by_contra hne
          have hb0 : b3 = 0 := by omega
          subst hb0
          have hEq : S₃ = S₂ := Finset.eq_of_subset_of_card_le hS3S2 (by omega)
          exact hA3_stop (by omega) (hEq ▸ hphi2_S2)
        subst hb3_1
        have hS₃_ge57 : 57 ≤ S₃.card := by omega
        have hpeel5 := peel_r_zero_blocks_or_zeroSum_reiher (p := 7) (t := 5) S₃ (by omega) S
        rcases hpeel5 with ⟨I, _, hIcard, hIsum⟩ | ⟨C_blk, C_μ, _, hCS3, _, _, hC_disj, _, hC_J2⟩
        · exact hno ⟨I, Finset.card_pos.mp (by omega), by omega, hIsum⟩
        -- Build B₁'s degree-3 coefficients from hB₁_span_all (phi2 7 0)
        obtain ⟨cB, hcB⟩ := mem_span_image_iff_exists_sum.mp (hB₁_span_all _ hphi2_S1)
        have hB₁_J3 : 1 - ∑ x ∈ B₁, cB x • AddMonoidAlgebra.single (S x) (1 : ZMod 7) ∈ (augIdeal 7 7 3) ^ 3 := by
          have h := block_sub_single_mem_pow3 7 B₁ cB S 0 (phi2_eq_implies_degLt3_3 7 B₁ cB S 0 hcB)
          have hneg := ((augIdeal 7 7 3) ^ 3).neg_mem h
          have heq : -((∑ x ∈ B₁, cB x • AddMonoidAlgebra.single (S x) (1 : ZMod 7)) -
              AddMonoidAlgebra.single (0 : Fin 3 → ZMod 7) (1 : ZMod 7)) =
              1 - ∑ x ∈ B₁, cB x • AddMonoidAlgebra.single (S x) (1 : ZMod 7) := by
            rw [AddMonoidAlgebra.one_def]; abel
          rwa [heq] at hneg
        have hA3_J3 : 1 - ∑ x ∈ A3_blk 0, A3_lam 0 x • AddMonoidAlgebra.single (S x) (1 : ZMod 7) ∈ (augIdeal 7 7 3) ^ 3 := by
          have h := block_sub_single_mem_pow3 7 (A3_blk 0) (A3_lam 0) S 0
            (phi2_eq_implies_degLt3_3 7 (A3_blk 0) (A3_lam 0) S 0 (hA3_lam 0))
          have hneg := ((augIdeal 7 7 3) ^ 3).neg_mem h
          have heq : -((∑ x ∈ A3_blk 0, A3_lam 0 x • AddMonoidAlgebra.single (S x) (1 : ZMod 7)) -
              AddMonoidAlgebra.single (0 : Fin 3 → ZMod 7) (1 : ZMod 7)) =
              1 - ∑ x ∈ A3_blk 0, A3_lam 0 x • AddMonoidAlgebra.single (S x) (1 : ZMod 7) := by
            rw [AddMonoidAlgebra.one_def]; abel
          rwa [heq] at hneg
        let Q3_blk : Fin 3 → Finset (Fin 87) := ![A_blk 0, B₁, A3_blk 0]
        let Q3_lam : Fin 3 → Fin 87 → ZMod 7 := ![A_lam 0, cB, A3_lam 0]
        have hQ3_J3 : ∀ j : Fin 3,
            1 - ∑ x ∈ Q3_blk j, Q3_lam j x • AddMonoidAlgebra.single (S x) (1 : ZMod 7) ∈ (augIdeal 7 7 3) ^ 3 := by
          intro j; fin_cases j
          · exact hA_J3 0
          · exact hB₁_J3
          · exact hA3_J3
        have hA1_B1 : Disjoint (A_blk 0) B₁ := Disjoint.mono_right hB₁S₁ (hAS₁ 0)
        have hA1_A3 : Disjoint (A_blk 0) (A3_blk 0) :=
          Disjoint.mono_right ((hA3S2 0).trans Finset.sdiff_subset) (hAS₁ 0)
        have hB1_A3 : Disjoint B₁ (A3_blk 0) :=
          Disjoint.mono_right (hA3S2 0) disjoint_sdiff_self_right
        have hQ3_disj : Pairwise (fun i j => Disjoint (Q3_blk i) (Q3_blk j)) := by
          intro i j hij; fin_cases i <;> fin_cases j
          · exact absurd rfl hij
          · exact hA1_B1
          · exact hA1_A3
          · exact hA1_B1.symm
          · exact absurd rfl hij
          · exact hB1_A3
          · exact hA1_A3.symm
          · exact hB1_A3.symm
          · exact absurd rfl hij
        have hCQ3_disj : ∀ i j, Disjoint (C_blk i) (Q3_blk j) := by
          intro i j; fin_cases j
          · exact (Disjoint.mono_right ((hCS3 i).trans (hS3S2.trans Finset.sdiff_subset)) (hAS₁ 0)).symm
          · exact (Disjoint.mono_right ((hCS3 i).trans hS3S2) disjoint_sdiff_self_right).symm
          · exact (Disjoint.mono_right (hCS3 i) (hA3S3 0)).symm
        exact direct_product_contradiction (p := 7) (r := 1) (tot := 5 + 3) S hno (by omega)
          (Fin.append C_blk Q3_blk) (Fin.append C_μ Q3_lam)
          (pairwise_disjoint_append hC_disj hQ3_disj hCQ3_disj)
          (by simpa using prod_blocks_mem_augIdeal_pow S C_blk C_μ Q3_blk Q3_lam hC_J2 hQ3_J3)
      · -- Subcase 1b-ii: phi2 7 0 ∉ span(phi2 '' S₂), |S₂| ≥ 67!
        -- Run reserve_descent_exists_packing on S₂ with M=5, L'=5, z=2, F=7, then prepend B₁ to I_quad!
        obtain ⟨hlS₂, w, hQ0, hS₂Q⟩ := exists_dual_quadForm_of_not_mem_phi2 (p := 7) (by decide) S S₂ hphi2_S2
        have hrk : 3 ≤ (quadFormOfDual 7 w).homogRank := by
          by_contra hlt; push Not at hlt
          have hle := card_le_two_affine_planes_of_homogRank_le_two (p := 7) (by decide)
            (quadFormOfDual 7 w) hQ0 (by omega) S S₂ hS₂Q
            (fun φ c hφ => card_affine_plane_le_of_no_zeroSum (r := 1) S hno S₂ φ c hφ)
          omega
        have hF_def : (7 : ℤ) ≤ deficiency 7 5 5 S S₂ := by
          unfold deficiency
          have hhR : hRank 7 S S₂ ≤ 3 := matroidRank_le_dim S S₂
          have hM3 : (5 : ℤ) * (hRank 7 S S₂ : ℤ) ≤ 15 := by
            have : (hRank 7 S S₂ : ℤ) ≤ 3 := by exact_mod_cast hhR
            nlinarith
          have hL9 : (5 : ℤ) * (lRank 7 S S₂ : ℤ) ≤ 45 := by
            have : (lRank 7 S S₂ : ℤ) ≤ 9 := by exact_mod_cast hlS₂
            nlinarith
          omega
        have hlow_S2 : ∀ X ⊆ S₂, hRank 7 S X < 3 → deficiency 7 5 5 S X ≤ 0 := by
          intro X _ hhX
          unfold deficiency
          have hhl : hRank 7 S X ≤ lRank 7 S X := hRank_le_lRank S X
          by_cases h2 : hRank 7 S X = 2
          · have hXle : X.card ≤ 18 := by
              let W := Submodule.span (ZMod 7) (S '' (X : Set (Fin 87)))
              have hW2 : Module.finrank (ZMod 7) W = 2 := h2
              have hq_dim : 0 < Module.finrank (ZMod 7) ((Fin 3 → ZMod 7) ⧸ W) := by
                have := Submodule.finrank_quotient_add_finrank W
                rw [Module.finrank_fin_fun] at this; omega
              let bQ := Module.finBasis (ZMod 7) ((Fin 3 → ZMod 7) ⧸ W)
              let idx0 : Fin (Module.finrank (ZMod 7) ((Fin 3 → ZMod 7) ⧸ W)) := ⟨0, hq_dim⟩
              let ψ : ((Fin 3 → ZMod 7) ⧸ W) →ₗ[ZMod 7] ZMod 7 :=
                (LinearMap.proj idx0).comp bQ.equivFun.toLinearMap
              let φ : (Fin 3 → ZMod 7) →ₗ[ZMod 7] ZMod 7 := ψ.comp W.mkQ
              have hφ : φ ≠ 0 := by
                intro h0
                obtain ⟨u, hu⟩ := Submodule.mkQ_surjective W (bQ idx0)
                have h1 : φ u = 0 := by rw [h0]; rfl
                have h2' : ψ (bQ idx0) = 1 := by simp [ψ, bQ.equivFun_self]
                rw [show φ u = ψ (bQ idx0) from by simp [φ, hu]] at h1
                exact one_ne_zero (h2'.symm.trans h1)
              exact card_linear_plane_le_of_no_zeroSum (r := 1) S hno X φ hφ fun x hx => by
                have hmem : S x ∈ W := Submodule.subset_span ⟨x, hx, rfl⟩
                simp [φ, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero W).mpr hmem]
            have hL2 : (10 : ℤ) ≤ 5 * (lRank 7 S X : ℤ) := by
              have : (2 : ℤ) ≤ (lRank 7 S X : ℤ) := by exact_mod_cast (h2 ▸ hhl)
              nlinarith
            omega
          · by_cases hX0 : X = ∅
            · subst hX0; simp only [Finset.card_empty, Nat.cast_zero]; omega
            · obtain ⟨x₀, hx₀⟩ := Finset.nonempty_iff_ne_empty.mpr hX0
              have hx₀_ne : S x₀ ≠ 0 := fun h0 => hno ⟨{x₀}, ⟨x₀, Finset.mem_singleton_self _⟩, by simp, by simpa using h0⟩
              have h1_le : 1 ≤ hRank 7 S X := by
                have hsub : Submodule.span (ZMod 7) ({S x₀} : Set (Fin 3 → ZMod 7)) ≤
                    Submodule.span (ZMod 7) (S '' (X : Set (Fin 87))) := by
                  rw [Submodule.span_le]; rintro _ rfl; exact Submodule.subset_span ⟨x₀, hx₀, rfl⟩
                have := Submodule.finrank_mono hsub
                rw [finrank_span_singleton hx₀_ne] at this; exact this
              have hXle := card_line_le_of_no_zeroSum (r := 1) S hno X (by omega)
              have hL1 : (5 : ℤ) ≤ 5 * (lRank 7 S X : ℤ) := by
                have : (1 : ℤ) ≤ (lRank 7 S X : ℤ) := by exact_mod_cast (h1_le.trans hhl)
                nlinarith
              omega
        obtain ⟨B, a, I_lin, I_quad', hBS₂, hBcard, hBa, hIlin_sub, hIquad'_sub, hIlin_disj,
            hIquad'_disj, hI_cross, hspan_lin, hspan_quad'⟩ :=
          reserve_descent_exists_packing (p := 7) (M := 5) (L := 5) (z := 2) (F := 7) S S₂
            (by decide) (by decide) hlS₂ hF_def hlow_S2 (by decide)
            (fun Y j hYS₂ hhY hjl hYcard =>
              exists_repeated_of_card_gt_supp S Y
                (hgeom_dickson_seven (r := 1) (M := 5) (L := 5) (F := 7) S hno S₂ Y w j hQ0 hrk hS₂Q
                  hYS₂ hhY hjl (by simpa using hYcard) (by decide)
                  (fun l hl3 hl4 => by omega) (fun l hl5 hl8 => by omega)))
        -- Prepend B₁ to I_quad' inside R' := B₁ ∪ S₂ = S₁!
        have hB₁_disj_S₂ : Disjoint B₁ S₂ := disjoint_sdiff_self_right
        have hB_ne : B.Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨b₀, hb₀B⟩ := hB_ne
        have hb₀S₁ : b₀ ∈ S₁ := Finset.sdiff_subset (hBS₂ hb₀B)
        have ha_span_B₁ : phi2 7 a ∈ Submodule.span (ZMod 7) ((fun x => phi2 7 (S x)) '' (B₁ : Set (Fin 87))) := by
          rw [← hBa b₀ hb₀B]
          exact hB₁_span_all _ (Submodule.subset_span ⟨⟨b₀, hb₀S₁⟩, rfl⟩)
        let I_quad : Fin 6 → Finset (Fin 87) := Fin.cons B₁ I_quad'
        have hB_S₁ : B ⊆ S₁ := hBS₂.trans Finset.sdiff_subset
        exact reserve_ep_contradiction (p := 7) (r := 1) (d := 3) (M := 5) (L := 6) (z := 2)
          S hno (by decide) (by decide) (by decide) A_blk A_lam hA_disj hAmem
          S₁ B a (fun i => (hAS₁ i).symm) hB_S₁ hBcard hBa I_lin I_quad
          (fun m => (hIlin_sub m).trans (Finset.sdiff_subset_sdiff Finset.sdiff_subset subset_rfl))
          (fun l => Fin.cases
            (Finset.subset_sdiff.mpr ⟨hB₁S₁, Disjoint.mono_right hBS₂ hB₁_disj_S₂⟩)
            (fun l' => (hIquad'_sub l').trans (Finset.sdiff_subset_sdiff Finset.sdiff_subset subset_rfl)) l)
          hIlin_disj
          (fun l₁ l₂ hne => by
            revert hne
            refine Fin.cases ?_ (fun l₁' => ?_) l₁ <;> refine Fin.cases ?_ (fun l₂' => ?_) l₂ <;> intro hne
            · exact absurd rfl hne
            · simp only [I_quad, Fin.cons_zero, Fin.cons_succ]
              exact Disjoint.mono_right ((hIquad'_sub l₂').trans Finset.sdiff_subset) hB₁_disj_S₂
            · simp only [I_quad, Fin.cons_zero, Fin.cons_succ]
              exact (Disjoint.mono_right ((hIquad'_sub l₁').trans Finset.sdiff_subset) hB₁_disj_S₂).symm
            · simp only [I_quad, Fin.cons_succ]
              exact hIquad'_disj (fun h => hne (congrArg Fin.succ h)))
          (fun m l => Fin.cases
            (Disjoint.mono_left ((hIlin_sub m).trans Finset.sdiff_subset) hB₁_disj_S₂.symm)
            (fun l' => hI_cross m l') l)
          hspan_lin
          (fun l => Fin.cases ha_span_B₁ hspan_quad' l)
    · -- Subcase 1a: phi2 7 0 ∉ span(phi2 '' S₁), |S₁| ≥ 77! M=5, L=6, z=2, F=8!
      exact quadric_reserve_contradiction (p := 7) (r := 1) (d := 3)
        (M := 5) (L := 6) (z := 2) (F := 8) (by decide) S hno
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        A_blk A_lam hA_disj hAmem S₁ (fun i => (hAS₁ i).symm) hphi2_S1 (by omega) (by omega)
        (fun w Y j hQ0 hrk hRQ hYR hhY hjl hYcard =>
          hgeom_dickson_seven (r := 1) (M := 5) (L := 6) (F := 8) S hno S₁ Y w j hQ0 hrk hRQ hYR hhY hjl
            (by simpa using hYcard) (by decide) (fun l hl3 hl4 => by omega) (fun l hl5 hl8 => by omega))
  · -- Case 0: phi2 7 0 ∉ span(phi2 '' univ) -> peel 1 type-1 block (d=2, |R| ≥ 83), M=4, L=7, z=2, F=8!
    have hpeel1 := peel_r_zero_blocks_or_zeroSum_reiher (p := 7) (t := 1)
      (Finset.univ : Finset (Fin 87)) (by simp) S
    rcases hpeel1 with ⟨I, _, hIcard, hIsum⟩ | ⟨P_blk, P_μ, R, _, _, hPR_disj, hP_disj, hR_sum, hP_J2⟩
    · exact hno ⟨I, Finset.card_pos.mp (by omega), by omega, hIsum⟩
    have hR_ge83 : 83 ≤ R.card := by simp at hR_sum; omega
    have hPmem : ∏ i : Fin 1,
        (1 - ∑ x ∈ P_blk i, P_μ i x • AddMonoidAlgebra.single (S x) (1 : ZMod 7)) ∈
        (augIdeal 7 7 3) ^ 2 := by simpa using hP_J2 0
    have hphi2_R : phi2 7 0 ∉ Submodule.span (ZMod 7) (Set.range fun x : R => phi2 7 (S x.val)) := by
      intro hmem
      have hsub : Submodule.span (ZMod 7) (Set.range fun x : R => phi2 7 (S x.val)) ≤
          Submodule.span (ZMod 7) (Set.range fun x : (Finset.univ : Finset (Fin 87)) => phi2 7 (S x.val)) := by
        rw [Submodule.span_le]; rintro _ ⟨⟨x, _⟩, rfl⟩
        exact Submodule.subset_span ⟨⟨x, Finset.mem_univ _⟩, rfl⟩
      exact hphi2_all (hsub hmem)
    exact quadric_reserve_contradiction (p := 7) (r := 1) (d := 2)
      (M := 4) (L := 7) (z := 2) (F := 8) (by decide) S hno
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      P_blk P_μ hP_disj hPmem R (fun i => (hPR_disj i).symm) hphi2_R (by omega) (by omega)
      (fun w Y j hQ0 hrk hRQ hYR hhY hjl hYcard =>
        hgeom_dickson_seven (r := 1) (M := 4) (L := 7) (F := 8) S hno R Y w j hQ0 hrk hRQ hYR hhY hjl
          (by simpa using hYcard) (by decide) (fun l hl3 hl4 => by omega) (fun l hl5 hl8 => by omega))

/-! ### Part 2: Linear Multiwise Davenport Bounds for `p = 7, 13, 17` -/

/-- **`p = 7` (`A(7) = 30, c(7) = 18`)**: `D_k(C_7^3) ≤ 7 * k + 30` for all `k ≥ 8`. -/
theorem kDavenport_seven_linear_30 :
    ∀ k : ℕ, 8 ≤ k → kDavenport k (Fin 3 → ZMod 7) ≤ 7 * k + 30 := by
  have hD6 : kDavenport 6 (Fin 3 → ZMod 7) ≤ 69 := by
    have h := kDavenport_bsp_iter 7 (by omega) 4; norm_num at h; exact h
  have hD7 : kDavenport 7 (Fin 3 → ZMod 7) ≤ 78 := by
    have h := kDavenport_succ_le_of_sLe_le (G := Fin 3 → ZMod 7) (k := 6) (L := 9) (B := 79)
      (sLeConstant_set_nonempty_zmod_cube (by omega)) sLeConstant_seven_9_le
    exact h.trans (by omega)
  have hD8 : kDavenport 8 (Fin 3 → ZMod 7) ≤ 86 := by
    have h := kDavenport_succ_le_of_sLe_le (G := Fin 3 → ZMod 7) (k := 7) (L := 8) (B := 87)
      (sLeConstant_set_nonempty_zmod_cube (by omega)) sLeConstant_seven_8_le
    exact h.trans (by omega)
  exact kDavenport_linear_of_base (G := Fin 3 → ZMod 7) (k₀ := 8) (p := 7) (A := 30) (B := 94)
    (sLeConstant_set_nonempty_zmod_cube le_rfl) hD8 etaConstant_seven_cube_le_94 (by omega)

/-- **`p = 13` (`A(13) = 69, c(13) = 45`)**: `D_k(C_{13}^3) ≤ 13 * k + 69` for all `k ≥ 10`. -/
theorem kDavenport_thirteen_linear_69 :
    ∀ k : ℕ, 10 ≤ k → kDavenport k (Fin 3 → ZMod 13) ≤ 13 * k + 69 := by
  have : Fact (Nat.Prime 13) := ⟨by decide⟩
  have hD7 : kDavenport 7 (Fin 3 → ZMod 13) ≤ 151 := by
    have h := kDavenport_bsp_iter 13 (by omega) 5; norm_num at h; exact h
  have hs18 : sLeConstant 18 (Fin 3 → ZMod 13) ≤ 165 := by
    have h := sLeConstant_steinitz_le 13 5 (by omega) (by omega); norm_num at h; exact h
  have hD8 : kDavenport 8 (Fin 3 → ZMod 13) ≤ 169 := by
    have h := kDavenport_succ_le_of_sLe_le (G := Fin 3 → ZMod 13) (k := 7) (L := 18) (B := 165)
      (sLeConstant_set_nonempty_zmod_cube (by omega)) hs18
    exact h.trans (by omega)
  have hs16 : sLeConstant 16 (Fin 3 → ZMod 13) ≤ 181 := by
    have h := sLeConstant_steinitz_le 13 3 (by omega) (by omega); norm_num at h; exact h
  have hD9 : kDavenport 9 (Fin 3 → ZMod 13) ≤ 185 := by
    have h := kDavenport_succ_le_of_sLe_le (G := Fin 3 → ZMod 13) (k := 8) (L := 16) (B := 181)
      (sLeConstant_set_nonempty_zmod_cube (by omega)) hs16
    exact h.trans (by omega)
  have hs14 : sLeConstant 14 (Fin 3 → ZMod 13) ≤ 197 := by
    have h := sLeConstant_steinitz_le 13 1 (by omega) (by omega); norm_num at h; exact h
  have hD10 : kDavenport 10 (Fin 3 → ZMod 13) ≤ 199 := by
    have h := kDavenport_succ_le_of_sLe_le (G := Fin 3 → ZMod 13) (k := 9) (L := 14) (B := 197)
      (sLeConstant_set_nonempty_zmod_cube (by omega)) hs14
    exact h.trans (by omega)
  have hη : sLeConstant 13 (Fin 3 → ZMod 13) ≤ 211 := by
    have h := sLeConstant_steinitz_le 13 0 (by omega) (by omega); norm_num at h; exact h
  exact kDavenport_linear_of_base (G := Fin 3 → ZMod 13) (k₀ := 10) (p := 13) (A := 69) (B := 211)
    (sLeConstant_set_nonempty_zmod_cube le_rfl) hD10 hη (by omega)

/-- **`p = 17` (`A(17) = 94, c(17) = 62`)**: `D_k(C_{17}^3) ≤ 17 * k + 94` for all `k ≥ 11`. -/
theorem kDavenport_seventeen_linear_94 :
    ∀ k : ℕ, 11 ≤ k → kDavenport k (Fin 3 → ZMod 17) ≤ 17 * k + 94 := by
  have : Fact (Nat.Prime 17) := ⟨by decide⟩
  have hD7 : kDavenport 7 (Fin 3 → ZMod 17) ≤ 199 := by
    have h := kDavenport_bsp_iter 17 (by omega) 5; norm_num at h; exact h
  have hs24 : sLeConstant 24 (Fin 3 → ZMod 17) ≤ 221 := by
    have h := sLeConstant_steinitz_le 17 7 (by omega) (by omega); norm_num at h; exact h
  have hD8 : kDavenport 8 (Fin 3 → ZMod 17) ≤ 223 := by
    have h := kDavenport_succ_le_of_sLe_le (G := Fin 3 → ZMod 17) (k := 7) (L := 24) (B := 221)
      (sLeConstant_set_nonempty_zmod_cube (by omega)) hs24
    exact h.trans (by omega)
  have hs21 : sLeConstant 21 (Fin 3 → ZMod 17) ≤ 245 := by
    have h := sLeConstant_steinitz_le 17 4 (by omega) (by omega); norm_num at h; exact h
  have hD9 : kDavenport 9 (Fin 3 → ZMod 17) ≤ 244 := by
    have h := kDavenport_succ_le_of_sLe_le (G := Fin 3 → ZMod 17) (k := 8) (L := 21) (B := 245)
      (sLeConstant_set_nonempty_zmod_cube (by omega)) hs21
    exact h.trans (by omega)
  have hs19 : sLeConstant 19 (Fin 3 → ZMod 17) ≤ 261 := by
    have h := sLeConstant_steinitz_le 17 2 (by omega) (by omega); norm_num at h; exact h
  have hD10 : kDavenport 10 (Fin 3 → ZMod 17) ≤ 263 := by
    have h := kDavenport_succ_le_of_sLe_le (G := Fin 3 → ZMod 17) (k := 9) (L := 19) (B := 261)
      (sLeConstant_set_nonempty_zmod_cube (by omega)) hs19
    exact h.trans (by omega)
  have hs18 : sLeConstant 18 (Fin 3 → ZMod 17) ≤ 270 := by
    have h := sLeConstant_steinitz_le 17 1 (by omega) (by omega); norm_num at h; exact h
  have hD11 : kDavenport 11 (Fin 3 → ZMod 17) ≤ 281 := by
    have h := kDavenport_succ_le_of_sLe_le (G := Fin 3 → ZMod 17) (k := 10) (L := 18) (B := 270)
      (sLeConstant_set_nonempty_zmod_cube (by omega)) hs18
    exact h.trans (by omega)
  have hη : sLeConstant 17 (Fin 3 → ZMod 17) ≤ 287 := by
    have h := sLeConstant_steinitz_le 17 0 (by omega) (by omega); norm_num at h; exact h
  exact kDavenport_linear_of_base (G := Fin 3 → ZMod 17) (k₀ := 11) (p := 17) (A := 94) (B := 287)
    (sLeConstant_set_nonempty_zmod_cube le_rfl) hD11 hη (by omega)

/-! ### Part 3: Global Combination (`C_53 ≤ 461 / 142 < 13 / 4` for all `n ≥ 2`) -/

private lemma dav3_universal_peel_step (r m' : ℕ) (hr : r.Prime) (hm' : 5 ≤ m') :
    (dav3 (r * m') : ℝ) ≤ (r : ℝ) * (dav3 m' : ℝ) + (355 / 54 : ℝ) * ((r : ℝ) - 1) := by
  have : Fact r.Prime := ⟨hr⟩
  have hguard : ∀ kmin : ℕ, kmin ≤ 12 → kmin ≤ 3 * m' - 2 := fun kmin hk => by omega
  by_cases h2 : r = 2
  · subst h2
    have h := dav3_mul_le_of_linear (r := 2) (m := m') (A := 3) (kmin := 2) (by omega) (by omega)
      (by omega) kDavenport_two_linear
    have hr_cast : (dav3 (2 * m') : ℝ) ≤ 2 * (dav3 m' : ℝ) + 3 := by exact_mod_cast h
    linarith
  by_cases h3 : r = 3
  · subst h3
    have h := dav3_mul_le_of_linear (r := 3) (m := m') (A := 6) (kmin := 3) (by omega) (by omega)
      (by omega) kDavenport_three_linear
    have hr_cast : (dav3 (3 * m') : ℝ) ≤ 3 * (dav3 m' : ℝ) + 6 := by exact_mod_cast h
    linarith
  by_cases h5 : r = 5
  · subst h5
    have h := dav3_mul_le_of_linear (r := 5) (m := m') (A := 16) (kmin := 1) (by omega) (by omega)
      (by omega) kDavenport_five_linear_16
    have hr_cast : (dav3 (5 * m') : ℝ) ≤ 5 * (dav3 m' : ℝ) + 16 := by exact_mod_cast h
    linarith
  by_cases h7 : r = 7
  · subst h7
    have h := dav3_mul_le_of_linear (r := 7) (m := m') (A := 30) (kmin := 8) (by omega) (by omega)
      (by omega) kDavenport_seven_linear_30
    have hr_cast : (dav3 (7 * m') : ℝ) ≤ 7 * (dav3 m' : ℝ) + 30 := by exact_mod_cast h
    linarith
  by_cases h11 : r = 11
  · subst h11
    have h := dav3_mul_le_of_linear (r := 11) (m := m') (A := 55) (kmin := 10) (by omega) (by omega)
      (by omega) kDavenport_eleven_linear_55
    have hr_cast : (dav3 (11 * m') : ℝ) ≤ 11 * (dav3 m' : ℝ) + 55 := by exact_mod_cast h
    linarith
  by_cases h13 : r = 13
  · subst h13
    have h := dav3_mul_le_of_linear (r := 13) (m := m') (A := 69) (kmin := 10) (by omega) (by omega)
      (by omega) kDavenport_thirteen_linear_69
    have hr_cast : (dav3 (13 * m') : ℝ) ≤ 13 * (dav3 m' : ℝ) + 69 := by exact_mod_cast h
    linarith
  by_cases h17 : r = 17
  · subst h17
    have h := dav3_mul_le_of_linear (r := 17) (m := m') (A := 94) (kmin := 11) (by omega) (by omega)
      (by omega) kDavenport_seventeen_linear_94
    have hr_cast : (dav3 (17 * m') : ℝ) ≤ 17 * (dav3 m' : ℝ) + 94 := by exact_mod_cast h
    linarith
  have hr7 : 7 ≤ r := by
    have := hr.two_le
    have hne4 : r ≠ 4 := fun h => by subst h; exact absurd hr (by decide)
    have hne6 : r ≠ 6 := fun h => by subst h; exact absurd hr (by decide)
    omega
  have h := dav3_mul_le_of_linear (r := r) (m := m') (A := (355 * r - 507) / 54) (kmin := 12)
    (by omega) (by omega) (by omega) (kDavenport_universal_phase2 r hr7)
  have hA_le : (((355 * r - 507) / 54 : ℕ) : ℝ) ≤ (355 / 54 : ℝ) * ((r : ℝ) - 1) := by
    have hnat : 54 * ((355 * r - 507) / 54) ≤ 355 * (r - 1) := by omega
    have hr_sub : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ r)]; simp
    have hreal : (54 : ℝ) * (((355 * r - 507) / 54 : ℕ) : ℝ) ≤ 355 * ((r - 1 : ℕ) : ℝ) := by
      exact_mod_cast hnat
    rw [hr_sub] at hreal; linarith
  have hcast : (dav3 (r * m') : ℝ) ≤ (r : ℝ) * (dav3 m' : ℝ) + (((355 * r - 507) / 54 : ℕ) : ℝ) := by
    exact_mod_cast h
  linarith

/-- Any `n ≥ 2` having a prime-power divisor `p ^ a ∣ n` with `p ^ a ≥ 19` satisfies
`normalizedDavenport n hn ≤ 175 / 54 ≤ 461 / 142`. -/
private lemma normalizedDavenport_le_of_primePow_ge_19 {n p a : ℕ} (hn : 2 ≤ n)
    (hp : p.Prime) (ha : 1 ≤ a) (hQ19 : 19 ≤ p ^ a) (hdvd : p ^ a ∣ n) :
    Constant53.normalizedDavenport n hn ≤ 461 / 142 := by
  have : Fact p.Prime := ⟨hp⟩
  rcases hdvd with ⟨M, rfl⟩
  have hM1 : 1 ≤ M := by
    by_contra h0; push Not at h0
    have : M = 0 := by omega
    rw [this, mul_zero] at hn; omega
  have hss := single_stage_bound (p := p) (a := a) (M := M) ha hM1 (C := 355 / 54) (by norm_num)
    (fun r hr _ m' hm' => dav3_universal_peel_step r m' hr (by omega)) hn
  have hQ19r : (19 : ℝ) ≤ ((p ^ a : ℕ) : ℝ) := by exact_mod_cast hQ19
  have hdiv : (355 / 54 - 2 : ℝ) / ((p ^ a : ℕ) : ℝ) ≤ (355 / 54 - 2 : ℝ) / 19 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hQ19r
  linarith

/-- Additive excess `c(p) = A(p) - 2*(p - 1)` for the 6 small peeled primes `{2, 3, 5, 7, 11, 13}`. -/
def cVal53 : ℕ → ℕ
  | 2 => 1
  | 3 => 2
  | 5 => 8
  | 7 => 18
  | 11 => 35
  | 13 => 45
  | _ => 0

/-- Accumulated additive excess over `3 * n - 2` after peeling the primes in `ps` (head peeled
last): `peelSmallExcess (p :: ps) = p * peelSmallExcess ps + cVal53 p`. -/
def peelSmallExcess : List ℕ → ℕ
  | [] => 0
  | p :: ps => p * peelSmallExcess ps + cVal53 p

/-- Soundness of `peelSmallExcess`: starting from `Q ≥ 5` with `dav3 Q = 3 * Q - 2`,
peeling any list `ps` of primes from `{2, 3, 5, 7, 11, 13}` yields
`dav3 (Q * ps.prod) ≤ 3 * (Q * ps.prod) - 2 + peelSmallExcess ps`. -/
private lemma dav3_peelSmallExcess (Q : ℕ) (hQ : 5 ≤ Q) (hQdav : dav3 Q = 3 * Q - 2) :
    ∀ ps : List ℕ, (∀ p ∈ ps, p ∈ [2, 3, 5, 7, 11, 13]) →
      dav3 (Q * ps.prod) ≤ 3 * (Q * ps.prod) - 2 + peelSmallExcess ps := by
  intro ps
  induction ps with
  | nil => intro _; simp [peelSmallExcess, hQdav]
  | cons p ps ih =>
    intro hps
    have hp_mem : p ∈ [2, 3, 5, 7, 11, 13] := hps p (by simp)
    have hps_tail : ∀ q ∈ ps, q ∈ [2, 3, 5, 7, 11, 13] := fun q hq => hps q (by simp [hq])
    have ih_le := ih hps_tail
    have hprod_pos : 1 ≤ ps.prod := by
      have haux : ∀ l : List ℕ, (∀ q ∈ l, q ∈ [2, 3, 5, 7, 11, 13]) → 1 ≤ l.prod := by
        intro l; induction l with
        | nil => intro _; simp
        | cons q qs ihq =>
          intro hl
          have hq := hl q (by simp)
          have hq2 : 1 ≤ q := by simp at hq; rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
          have hqs := ihq (fun x hx => hl x (by simp [hx]))
          simp only [List.prod_cons]; nlinarith
      exact haux ps hps_tail
    set m := Q * ps.prod
    have hm5 : 5 ≤ m := by dsimp only [m]; nlinarith
    have hmul_eq : Q * (p :: ps).prod = p * m := by simp only [List.prod_cons, m]; ring
    rw [hmul_eq, peelSmallExcess]
    have hstep : dav3 (p * m) ≤ p * dav3 m + (cVal53 p + 2 * (p - 1)) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp_mem
      rcases hp_mem with rfl | rfl | rfl | rfl | rfl | rfl
      · exact dav3_mul_le_of_linear (r := 2) (m := m) (A := 3) (kmin := 2) (by omega) (by omega) (by omega) kDavenport_two_linear
      · exact dav3_mul_le_of_linear (r := 3) (m := m) (A := 6) (kmin := 3) (by omega) (by omega) (by omega) kDavenport_three_linear
      · exact dav3_mul_le_of_linear (r := 5) (m := m) (A := 16) (kmin := 1) (by omega) (by omega) (by omega) kDavenport_five_linear_16
      · exact dav3_mul_le_of_linear (r := 7) (m := m) (A := 30) (kmin := 8) (by omega) (by omega) (by omega) kDavenport_seven_linear_30
      · exact dav3_mul_le_of_linear (r := 11) (m := m) (A := 55) (kmin := 10) (by omega) (by omega) (by omega) kDavenport_eleven_linear_55
      · exact dav3_mul_le_of_linear (r := 13) (m := m) (A := 69) (kmin := 10) (by omega) (by omega) (by omega) kDavenport_thirteen_linear_69
    have hp2 : 2 ≤ p := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp_mem
      rcases hp_mem with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    have h1 : p * dav3 m ≤ p * (3 * m - 2 + peelSmallExcess ps) := Nat.mul_le_mul_left p ih_le
    have h2 : p * (3 * m - 2 + peelSmallExcess ps) + (cVal53 p + 2 * (p - 1)) =
        3 * (p * m) - 2 + (p * peelSmallExcess ps + cVal53 p) := by
      zify [show 2 ≤ 3 * m by omega, show 2 ≤ 3 * (p * m) by nlinarith, show 1 ≤ p by omega]; ring
    omega

/-- The small primes peeled off the base `Q`, with multiplicity, largest prime at the head:
`13^c13, 11^c11, 7^c7, 5^c5, 3^b, 2^a`. Since
`peelSmallExcess (p :: ps) = p * peelSmallExcess ps + cVal53 p`, the head of the list is the
outermost (last) peeling step, so the primes are multiplied onto `Q` in increasing order
`2, 3, 5, 7, 11, 13`. -/
def smallRemList (a b c5 c7 c11 c13 : ℕ) : List ℕ :=
  List.replicate c13 13 ++ List.replicate c11 11 ++ List.replicate c7 7 ++
  List.replicate c5 5 ++ List.replicate b 3 ++ List.replicate a 2

/-- Boolean certificate over all `5 * 3 * 31 = 465` divisors `n` of
`2^4 * 3^2 * 5 * 7 * 11 * 13 * 17` that have a prime factor in `{5, 7, 11, 13, 17}`: with `Q` the
largest such prime factor, `ps = smallRemList ...` the remaining primes and
`e = peelSmallExcess ps`, it checks `142 * (3 * n - 3 + e) ≤ 461 * (n - 1)`. -/
def checkAll465Divisors : Bool :=
  (List.range 5).all fun a =>
    (List.range 3).all fun b =>
      ([0, 1]).all fun c5 =>
        ([0, 1]).all fun c7 =>
          ([0, 1]).all fun c11 =>
            ([0, 1]).all fun c13 =>
              ([0, 1]).all fun c17 =>
                let (Q, ps) :=
                  if c17 == 1 then (17, smallRemList a b c5 c7 c11 c13)
                  else if c13 == 1 then (13, smallRemList a b c5 c7 c11 0)
                  else if c11 == 1 then (11, smallRemList a b c5 c7 0 0)
                  else if c7 == 1 then (7, smallRemList a b c5 0 0 0)
                  else if c5 == 1 then (5, smallRemList a b 0 0 0 0)
                  else (1, [])
                if Q == 1 then true
                else
                  let n := Q * ps.prod
                  let e := peelSmallExcess ps
                  142 * (3 * n - 3 + e) ≤ 461 * (n - 1)

/-- The certificate `checkAll465Divisors` holds (kernel `decide`). -/
theorem checkAll465Divisors_ok : checkAll465Divisors = true := by decide

/-- Case analysis and arithmetic proof for all 14 divisors `n = 2^a * 3^b ≥ 2` (`a ≤ 4, b ≤ 2`):
peeling the smaller of `2^a, 3^b` off the larger gives `e = min(2^a, 3^b) - 1` and
`142 * (3 * n - 3 + e) ≤ 461 * (n - 1)`. -/
private lemma dav3_two_pow_mul_three_pow (a b : ℕ) (ha : a ≤ 4) (hb : b ≤ 2) (hge2 : 2 ≤ 2 ^ a * 3 ^ b) :
    Constant53.normalizedDavenport (2 ^ a * 3 ^ b) hge2 ≤ 461 / 142 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hpeel2 : ∀ (k m : ℕ), 2 ≤ m → dav3 m = 3 * m - 2 →
      dav3 (2 ^ k * m) ≤ 3 * (2 ^ k * m) - 2 + (2 ^ k - 1) := by
    intro k; induction k with
    | zero => intro m _ hm; simpa using hm.le
    | succ k ih =>
      intro m hm2 hmd
      have hm1 := ih m hm2 hmd
      have h2k : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by omega)
      have hkm : 2 ≤ 2 ^ k * m := by nlinarith
      have hstep := dav3_mul_le_of_linear (r := 2) (m := 2 ^ k * m) (A := 3) (kmin := 2)
        (by omega) (by omega) (by omega) kDavenport_two_linear
      have heq : 2 ^ (k + 1) * m = 2 * (2 ^ k * m) := by ring
      have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      have h1 : 2 * dav3 (2 ^ k * m) ≤ 2 * (3 * (2 ^ k * m) - 2 + (2 ^ k - 1)) := Nat.mul_le_mul_left 2 hm1
      rw [heq, hpow]; omega
  have hpeel3 : ∀ (k m : ℕ), 2 ≤ m → dav3 m = 3 * m - 2 →
      dav3 (3 ^ k * m) ≤ 3 * (3 ^ k * m) - 2 + (3 ^ k - 1) := by
    intro k; induction k with
    | zero => intro m _ hm; simpa using hm.le
    | succ k ih =>
      intro m hm2 hmd
      have hm1 := ih m hm2 hmd
      have h3k : 1 ≤ 3 ^ k := Nat.one_le_pow _ _ (by omega)
      have hkm : 2 ≤ 3 ^ k * m := by nlinarith
      have hstep := dav3_mul_le_of_linear (r := 3) (m := 3 ^ k * m) (A := 6) (kmin := 3)
        (by omega) (by omega) (by omega) kDavenport_three_linear
      have heq : 3 ^ (k + 1) * m = 3 * (3 ^ k * m) := by ring
      have hpow : 3 ^ (k + 1) = 3 * 3 ^ k := by ring
      have h1 : 3 * dav3 (3 ^ k * m) ≤ 3 * (3 * (3 ^ k * m) - 2 + (3 ^ k - 1)) := Nat.mul_le_mul_left 3 hm1
      rw [heq, hpow]; omega
  have hD : 142 * (dav3 (2 ^ a * 3 ^ b) - 1) ≤ 461 * (2 ^ a * 3 ^ b - 1) := by
    by_cases ha0 : a = 0
    · subst ha0; rw [pow_zero, one_mul, dav3_eq_prime_pow 3 b]
      have : 2 ≤ 3 ^ b := by simpa using hge2
      omega
    by_cases hb0 : b = 0
    · subst hb0; rw [pow_zero, mul_one, dav3_eq_prime_pow 2 a]
      have : 2 ≤ 2 ^ a := by simpa using hge2
      omega
    have h2a2 : 2 ≤ 2 ^ a := calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ a := Nat.pow_le_pow_right (by omega) (by omega)
    have h3b2 : 2 ≤ 3 ^ b := calc 2 ≤ 3 := by omega
      _ = 3 ^ 1 := by norm_num
      _ ≤ 3 ^ b := Nat.pow_le_pow_right (by omega) (by omega)
    by_cases hle : 2 ^ a ≤ 3 ^ b
    · have h1 := hpeel2 a (3 ^ b) h3b2 (dav3_eq_prime_pow 3 b)
      have h142 : 142 * (3 * (2 ^ a * 3 ^ b) - 2 + (2 ^ a - 1) - 1) ≤ 461 * (2 ^ a * 3 ^ b - 1) := by
        have ha1 : 1 ≤ a := by omega
        have hb1 : 1 ≤ b := by omega
        interval_cases a <;> interval_cases b <;> norm_num at hle <;> norm_num
      omega
    · have h1 := hpeel3 b (2 ^ a) h2a2 (dav3_eq_prime_pow 2 a)
      rw [mul_comm (3 ^ b) (2 ^ a)] at h1
      have h142 : 142 * (3 * (2 ^ a * 3 ^ b) - 2 + (3 ^ b - 1) - 1) ≤ 461 * (2 ^ a * 3 ^ b - 1) := by
        have ha1 : 1 ≤ a := by omega
        have hb1 : 1 ≤ b := by omega
        interval_cases a <;> interval_cases b <;> norm_num at hle <;> norm_num
      omega
  unfold Constant53.normalizedDavenport
  have : NeZero (2 ^ a * 3 ^ b) := ⟨by omega⟩
  rw [← dav3_eq (2 ^ a * 3 ^ b)]
  have hn1 : (0 : ℝ) < ((2 ^ a * 3 ^ b : ℕ) : ℝ) - 1 := by
    have : (2 : ℝ) ≤ ((2 ^ a * 3 ^ b : ℕ) : ℝ) := by exact_mod_cast hge2
    linarith
  rw [div_le_iff₀ hn1]
  have hd_ge1 : 1 ≤ dav3 (2 ^ a * 3 ^ b) := (by omega : 1 ≤ 3 * (2 ^ a * 3 ^ b) - 2).trans (dav3_ge (by omega))
  have hreal : (142 : ℝ) * ((dav3 (2 ^ a * 3 ^ b) - 1 : ℕ) : ℝ) ≤
      (461 : ℝ) * ((2 ^ a * 3 ^ b - 1 : ℕ) : ℝ) := by exact_mod_cast hD
  rw [Nat.cast_sub hd_ge1, Nat.cast_sub (by omega : 1 ≤ 2 ^ a * 3 ^ b)] at hreal
  push_cast at hreal ⊢; linarith

/-- Every `n ≥ 2` either has a prime-power divisor `p ^ a ∣ n` with `19 ≤ p ^ a`, OR
factors as `2^a * 3^b * 5^c5 * 7^c7 * 11^c11 * 13^c13 * 17^c17` with `a ≤ 4, b ≤ 2, c5..c17 ≤ 1`. -/
private lemma factor_or_primePow_ge_19 (n : ℕ) (hn : 2 ≤ n) :
    (∃ p a : ℕ, p.Prime ∧ 1 ≤ a ∧ 19 ≤ p ^ a ∧ p ^ a ∣ n) ∨
    (∃ a b c5 c7 c11 c13 c17 : ℕ,
      a ≤ 4 ∧ b ≤ 2 ∧ c5 ≤ 1 ∧ c7 ≤ 1 ∧ c11 ≤ 1 ∧ c13 ≤ 1 ∧ c17 ≤ 1 ∧
      n = 2 ^ a * 3 ^ b * 5 ^ c5 * 7 ^ c7 * 11 ^ c11 * 13 ^ c13 * 17 ^ c17) := by
  by_cases hex : ∃ p a : ℕ, p.Prime ∧ 1 ≤ a ∧ 19 ≤ p ^ a ∧ p ^ a ∣ n
  · exact Or.inl hex
  right
  push Not at hex
  have hn0 : n ≠ 0 := by omega
  let a := n.factorization 2
  let b := n.factorization 3
  let c5 := n.factorization 5
  let c7 := n.factorization 7
  let c11 := n.factorization 11
  let c13 := n.factorization 13
  let c17 := n.factorization 17
  have hpp_lt : ∀ p : ℕ, p.Prime → p ^ n.factorization p < 19 := by
    intro p hp
    by_cases h0 : n.factorization p = 0
    · simp [h0]
    · by_contra hge; push Not at hge
      exact hex p (n.factorization p) hp (by omega) hge (Nat.ordProj_dvd n p)
  have ha : a ≤ 4 := by
    have h := hpp_lt 2 Nat.prime_two
    by_contra hgt; push Not at hgt
    change 2 ^ a < 19 at h
    have : 32 ≤ 2 ^ a := calc 32 = 2 ^ 5 := by norm_num
      _ ≤ 2 ^ a := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hb : b ≤ 2 := by
    have h := hpp_lt 3 Nat.prime_three
    by_contra hgt; push Not at hgt
    change 3 ^ b < 19 at h
    have : 27 ≤ 3 ^ b := calc 27 = 3 ^ 3 := by norm_num
      _ ≤ 3 ^ b := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hc5 : c5 ≤ 1 := by
    have h := hpp_lt 5 Nat.prime_five
    by_contra hgt; push Not at hgt
    change 5 ^ c5 < 19 at h
    have : 25 ≤ 5 ^ c5 := calc 25 = 5 ^ 2 := by norm_num
      _ ≤ 5 ^ c5 := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hc7 : c7 ≤ 1 := by
    have h := hpp_lt 7 (by decide)
    by_contra hgt; push Not at hgt
    change 7 ^ c7 < 19 at h
    have : 49 ≤ 7 ^ c7 := calc 49 = 7 ^ 2 := by norm_num
      _ ≤ 7 ^ c7 := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hc11 : c11 ≤ 1 := by
    have h := hpp_lt 11 (by decide)
    by_contra hgt; push Not at hgt
    change 11 ^ c11 < 19 at h
    have : 121 ≤ 11 ^ c11 := calc 121 = 11 ^ 2 := by norm_num
      _ ≤ 11 ^ c11 := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hc13 : c13 ≤ 1 := by
    have h := hpp_lt 13 (by decide)
    by_contra hgt; push Not at hgt
    change 13 ^ c13 < 19 at h
    have : 169 ≤ 13 ^ c13 := calc 169 = 13 ^ 2 := by norm_num
      _ ≤ 13 ^ c13 := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hc17 : c17 ≤ 1 := by
    have h := hpp_lt 17 (by decide)
    by_contra hgt; push Not at hgt
    change 17 ^ c17 < 19 at h
    have : 289 ≤ 17 ^ c17 := calc 289 = 17 ^ 2 := by norm_num
      _ ≤ 17 ^ c17 := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hsupp : n.factorization.support ⊆ ({2, 3, 5, 7, 11, 13, 17} : Finset ℕ) := by
    intro p hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp_dvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp
    have hp_lt19 : p < 19 := by
      by_contra hge; push Not at hge
      exact hex p 1 hp_prime le_rfl (by simpa using hge) (by simpa using hp_dvd)
    have hp_cases : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 := by
      have h2 := hp_prime.two_le
      interval_cases p <;> first | decide | (exfalso; exact absurd hp_prime (by norm_num))
    rcases hp_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  refine ⟨a, b, c5, c7, c11, c13, c17, ha, hb, hc5, hc7, hc11, hc13, hc17, ?_⟩
  have hprod := Nat.prod_factorization_pow_eq_self hn0
  rw [Finsupp.prod_of_support_subset _ hsupp _ (fun _ _ => pow_zero _)] at hprod
  rw [← hprod]
  simp [Finset.prod_insert, a, b, c5, c7, c11, c13, c17, mul_assoc]

/-- **Main Pointwise Theorem**: For every integer `n ≥ 2`,
`(D(C_n^3) - 1) / (n - 1) ≤ 461 / 142`. -/
theorem normalizedDavenport_le_461_div_142 (n : ℕ) (hn : 2 ≤ n) :
    Constant53.normalizedDavenport n hn ≤ 461 / 142 := by
  rcases factor_or_primePow_ge_19 n hn with
    ⟨p, a, hp, ha, hQ19, hdvd⟩ |
    ⟨a, b, c5, c7, c11, c13, c17, ha, hb, hc5, hc7, hc11, hc13, hc17, rfl⟩
  · exact normalizedDavenport_le_of_primePow_ge_19 hn hp ha hQ19 hdvd
  · -- Check if all of c5, c7, c11, c13, c17 are 0 -> 2^a * 3^b case!
    by_cases hsmall : c5 = 0 ∧ c7 = 0 ∧ c11 = 0 ∧ c13 = 0 ∧ c17 = 0
    · rcases hsmall with ⟨rfl, rfl, rfl, rfl, rfl⟩
      have hEq : 2 ^ a * 3 ^ b * 5 ^ 0 * 7 ^ 0 * 11 ^ 0 * 13 ^ 0 * 17 ^ 0 = 2 ^ a * 3 ^ b := by ring
      simpa [hEq] using dav3_two_pow_mul_three_pow a b ha hb (by omega)
    · -- Otherwise, pick Q = max prime ∈ {5, 7, 11, 13, 17} and invoke checkAll465Divisors_ok!
      have hchk := checkAll465Divisors_ok
      unfold checkAll465Divisors at hchk
      simp only [List.all_eq_true, List.mem_range] at hchk
      have hc_mem : ∀ c : ℕ, c ≤ 1 → c ∈ ([0, 1] : List ℕ) := fun c hc => by
        have : c = 0 ∨ c = 1 := by omega
        rcases this with rfl | rfl <;> simp
      have hrow := hchk a (by omega) b (by omega) c5 (hc_mem c5 hc5) c7 (hc_mem c7 hc7)
        c11 (hc_mem c11 hc11) c13 (hc_mem c13 hc13) c17 (hc_mem c17 hc17)
      have hrem_prod : ∀ a' b' d5 d7 d11 d13 : ℕ,
          (smallRemList a' b' d5 d7 d11 d13).prod =
            2 ^ a' * 3 ^ b' * 5 ^ d5 * 7 ^ d7 * 11 ^ d11 * 13 ^ d13 := fun a' b' d5 d7 d11 d13 => by
        simp [smallRemList, List.prod_append, List.prod_replicate]; ring
      have hrem_mem : ∀ a' b' d5 d7 d11 d13 : ℕ,
          ∀ p ∈ smallRemList a' b' d5 d7 d11 d13, p ∈ [2, 3, 5, 7, 11, 13] := fun a' b' d5 d7 d11 d13 p hp => by
        simp only [smallRemList, List.mem_append, List.mem_replicate] at hp
        rcases hp with (((((⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩) | ⟨_, rfl⟩) <;> simp
      have finish_Q : ∀ (Q : ℕ) (ps : List ℕ), 5 ≤ Q → dav3 Q = 3 * Q - 2 →
          (∀ p ∈ ps, p ∈ [2, 3, 5, 7, 11, 13]) →
          Q * ps.prod = 2 ^ a * 3 ^ b * 5 ^ c5 * 7 ^ c7 * 11 ^ c11 * 13 ^ c13 * 17 ^ c17 →
          142 * (3 * (Q * ps.prod) - 3 + peelSmallExcess ps) ≤ 461 * (Q * ps.prod - 1) →
          Constant53.normalizedDavenport
            (2 ^ a * 3 ^ b * 5 ^ c5 * 7 ^ c7 * 11 ^ c11 * 13 ^ c13 * 17 ^ c17) hn ≤ 461 / 142 := by
        intro Q ps hQ5 hQdav hps hneq h142
        set m := 2 ^ a * 3 ^ b * 5 ^ c5 * 7 ^ c7 * 11 ^ c11 * 13 ^ c13 * 17 ^ c17
        have hD := dav3_peelSmallExcess Q hQ5 hQdav ps hps
        rw [hneq] at hD h142
        have hD142 : 142 * (dav3 m - 1) ≤ 461 * (m - 1) := by omega
        unfold Constant53.normalizedDavenport
        have : NeZero m := ⟨by omega⟩
        rw [← dav3_eq m]
        have hn1 : (0 : ℝ) < (m : ℝ) - 1 := by
          have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hn
          linarith
        rw [div_le_iff₀ hn1]
        have hd1 : 1 ≤ dav3 m := (by omega : 1 ≤ 3 * m - 2).trans (dav3_ge (by omega))
        have hreal : (142 : ℝ) * ((dav3 m - 1 : ℕ) : ℝ) ≤ (461 : ℝ) * ((m - 1 : ℕ) : ℝ) := by
          exact_mod_cast hD142
        rw [Nat.cast_sub hd1, Nat.cast_sub (by omega : 1 ≤ m)] at hreal
        push_cast at hreal; linarith
      have hQ17_dav : dav3 17 = 3 * 17 - 2 := by
        have : Fact (Nat.Prime 17) := ⟨by decide⟩
        simpa using dav3_eq_prime_pow 17 1
      have hQ13_dav : dav3 13 = 3 * 13 - 2 := by
        have : Fact (Nat.Prime 13) := ⟨by decide⟩
        simpa using dav3_eq_prime_pow 13 1
      have hQ11_dav : dav3 11 = 3 * 11 - 2 := by
        have : Fact (Nat.Prime 11) := ⟨by decide⟩
        simpa using dav3_eq_prime_pow 11 1
      have hQ7_dav : dav3 7 = 3 * 7 - 2 := by
        simpa using dav3_eq_prime_pow 7 1
      have hQ5_dav : dav3 5 = 3 * 5 - 2 := by
        have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
        simpa using dav3_eq_prime_pow 5 1
      by_cases h17 : c17 = 1
      · subst h17; simp only [beq_self_eq_true, ↓reduceIte, show (17 == 1) = false by decide,
          Bool.false_eq_true, decide_eq_true_eq] at hrow
        exact finish_Q 17 (smallRemList a b c5 c7 c11 c13) (by omega) hQ17_dav
          (hrem_mem _ _ _ _ _ _) (by rw [hrem_prod]; ring) hrow
      have h17_0 : c17 = 0 := by omega
      subst h17_0
      by_cases h13 : c13 = 1
      · subst h13; simp only [show (0 == 1) = false by decide, beq_self_eq_true, ↓reduceIte,
          show (13 == 1) = false by decide, Bool.false_eq_true, decide_eq_true_eq] at hrow
        exact finish_Q 13 (smallRemList a b c5 c7 c11 0) (by omega) hQ13_dav
          (hrem_mem _ _ _ _ _ _) (by rw [hrem_prod]; ring) hrow
      have h13_0 : c13 = 0 := by omega
      subst h13_0
      by_cases h11 : c11 = 1
      · subst h11; simp only [show (0 == 1) = false by decide, beq_self_eq_true, ↓reduceIte,
          show (11 == 1) = false by decide, Bool.false_eq_true, decide_eq_true_eq] at hrow
        exact finish_Q 11 (smallRemList a b c5 c7 0 0) (by omega) hQ11_dav
          (hrem_mem _ _ _ _ _ _) (by rw [hrem_prod]; ring) hrow
      have h11_0 : c11 = 0 := by omega
      subst h11_0
      by_cases h7 : c7 = 1
      · subst h7; simp only [show (0 == 1) = false by decide, beq_self_eq_true, ↓reduceIte,
          show (7 == 1) = false by decide, Bool.false_eq_true, decide_eq_true_eq] at hrow
        exact finish_Q 7 (smallRemList a b c5 0 0 0) (by omega) hQ7_dav
          (hrem_mem _ _ _ _ _ _) (by rw [hrem_prod]; ring) hrow
      have h7_0 : c7 = 0 := by omega
      subst h7_0
      have h5 : c5 = 1 := by omega
      subst h5; simp only [show (0 == 1) = false by decide, beq_self_eq_true, ↓reduceIte,
        show (5 == 1) = false by decide, Bool.false_eq_true, decide_eq_true_eq] at hrow
      exact finish_Q 5 (smallRemList a b 0 0 0 0) (by omega) hQ5_dav
        (hrem_mem _ _ _ _ _ _) (by rw [hrem_prod]; ring) hrow

/-- **Lower Bound**: `3 ≤ Constant53.C53`. -/
theorem C53_ge_three : (3 : ℝ) ≤ Constant53.C53 := by
  have hbdd : BddAbove {r : ℝ | ∃ (n : ℕ) (hn : 2 ≤ n), r = Constant53.normalizedDavenport n hn} := by
    refine ⟨461 / 142, ?_⟩
    rintro r ⟨n, hn, rfl⟩
    exact normalizedDavenport_le_461_div_142 n hn
  have hmem : Constant53.normalizedDavenport 2 le_rfl ∈
      {r : ℝ | ∃ (n : ℕ) (hn : 2 ≤ n), r = Constant53.normalizedDavenport n hn} :=
    ⟨2, le_rfl, rfl⟩
  have h2 : (3 : ℝ) ≤ Constant53.normalizedDavenport 2 le_rfl := by
    unfold Constant53.normalizedDavenport
    have hge := davenportConstant_ge_three_mul_sub_two 2
    have hge_r : (4 : ℝ) ≤ (Constant53.davenportConstant (Fin 3 → ZMod 2) : ℝ) := by exact_mod_cast hge
    norm_num; linarith
  exact h2.trans (le_csSup hbdd hmem)

/-- **Main Upper Bound**: `C_53 ≤ 461 / 142`. -/
theorem C53_le_461_div_142 : Constant53.C53 ≤ 461 / 142 := by
  unfold Constant53.C53
  apply csSup_le
  · exact ⟨Constant53.normalizedDavenport 2 le_rfl, 2, le_rfl, rfl⟩
  · rintro r ⟨n, hn, rfl⟩
    exact normalizedDavenport_le_461_div_142 n hn

/-- **Strict Sub-`3.25` Corollary**: `C_53 < 13 / 4 = 3.25`. -/
theorem C53_lt_13_div_4 : Constant53.C53 < 13 / 4 :=
  lt_of_le_of_lt C53_le_461_div_142 (by norm_num)

/-- **Upper Bound `C_53 ≤ 4`** (matches `formal-conjectures#9075`). -/
theorem C53_le_four : Constant53.C53 ≤ 4 :=
  C53_le_461_div_142.trans (by norm_num)

end DavenportC53
