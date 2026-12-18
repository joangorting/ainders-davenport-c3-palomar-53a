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
public import DavenportC53.ReiherSq
public import DavenportC53.TwoPack

@[expose] public section

open scoped BigOperators

/-!
# Unconditional Proof of Eriksson Theorem 3.3: Two-Pack Steinitz-Exchange Interpolation

Proves unconditionally for every prime `p ≥ 5` and every `0 ≤ r` with `2 * r + 3 ≤ p`:
$$s_{\le p + r}(C_p^3) \le \max(18p - 29 - 8r,\; 19p - 36 - 17r).$$

In particular, at `p = 11`:
- `sLeConstant 13 (Fin 3 → ZMod 11) ≤ 153` (`r = 2`)
- `sLeConstant 12 (Fin 3 → ZMod 11) ≤ 161` (`r = 1`)
- `etaConstant 11 (Fin 3 → ZMod 11) ≤ 173` (`r = 0`).

Also exports the generalized multi-singleton elementary symmetric ideal identity
`elemSymm_p_sub_one_mem_multi` and `ep_finish_contradiction` reused by `MatroidUnion.lean`.
-/

namespace DavenportC53

section SharedAlgebraHelpers

/-- Product of elements `f j ∈ I ^ (deg j)` lies in `I ^ (∑ j ∈ s, deg j)`. -/
lemma prod_mem_ideal_pow_deg {R ι : Type*} [CommRing R] [DecidableEq ι]
    (I : Ideal R) (s : Finset ι) (f : ι → R) (deg : ι → ℕ)
    (hf : ∀ j ∈ s, f j ∈ I ^ deg j) :
    ∏ j ∈ s, f j ∈ I ^ (∑ j ∈ s, deg j) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, pow_add]
    exact Ideal.mul_mem_mul (hf a (Finset.mem_insert_self a s))
      (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))

/-- Expansion of `∏ j ∈ s, (1 - H j)` as `∑ A ∈ s.powerset, (-1)^|A| • ∏ j ∈ A, H j`. -/
lemma prod_one_sub_eq_sum_powerset {R ι : Type*} [CommRing R] [DecidableEq ι]
    (s : Finset ι) (H : ι → R) :
    ∏ j ∈ s, (1 - H j) =
      ∑ A ∈ s.powerset, (-1 : R) ^ A.card * ∏ j ∈ A, H j := by
  have h1 : ∀ j, (1 : R) - H j = -H j + 1 := fun j => by ring
  simp_rw [h1, Finset.prod_add]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [Finset.prod_const_one, mul_one, Finset.prod_neg]

/-- Generalized elementary symmetric ideal identity: if `F_j = [a_*] + η_j` with `η_j ∈ J^{deg j}`,
`F_j = [a_*]` for all `j ∈ Z`, and `D ≤ ∑_{j ∈ C} deg j` for every `p`-subset `C` disjoint from `Z`,
then `e_p(F) - 1 ∈ J^D`. -/
theorem elemSymm_p_sub_one_mem_multi {p r D : ℕ} [Fact p.Prime]
    (a_star : Fin r → ZMod p) (F : Fin (2 * p - 1) → AddMonoidAlgebra (ZMod p) (Fin r → ZMod p))
    (deg : Fin (2 * p - 1) → ℕ) (Z : Finset (Fin (2 * p - 1)))
    (hη : ∀ j, F j - AddMonoidAlgebra.single a_star 1 ∈ (augIdeal p p r) ^ deg j)
    (hZ : ∀ j ∈ Z, F j = AddMonoidAlgebra.single a_star 1)
    (hD : ∀ C : Finset (Fin (2 * p - 1)), C.card = p → Disjoint C Z → D ≤ ∑ j ∈ C, deg j) :
    elemSymm p F - 1 ∈ (augIdeal p p r) ^ D := by
  let η : Fin (2 * p - 1) → AddMonoidAlgebra (ZMod p) (Fin r → ZMod p) :=
    fun j => F j - AddMonoidAlgebra.single a_star 1
  have hF_eq : F = fun j => η j + AddMonoidAlgebra.single a_star 1 := by
    ext j; simp [η]
  have hexp : elemSymm p F - 1 = elemSymm p η := by
    rw [hF_eq]
    unfold elemSymm
    have hprod : ∀ I : Finset (Fin (2 * p - 1)),
        ∏ j ∈ I, (η j + AddMonoidAlgebra.single a_star (1 : ZMod p)) =
        ∑ C ∈ I.powerset, (AddMonoidAlgebra.single a_star (1 : ZMod p)) ^ (I.card - C.card) *
          ∏ j ∈ C, η j := by
      intro I
      rw [Finset.prod_add]
      refine Finset.sum_congr rfl fun C hC => ?_
      rw [Finset.mem_powerset] at hC
      rw [Finset.prod_const, Finset.card_sdiff_of_subset hC, mul_comm]
    simp_rw [hprod]
    have hswap :
        ∑ I ∈ (Finset.univ : Finset (Fin (2 * p - 1))).powersetCard p,
          ∑ C ∈ I.powerset, (AddMonoidAlgebra.single a_star (1 : ZMod p)) ^ (I.card - C.card) *
            ∏ j ∈ C, η j =
        ∑ C ∈ (Finset.univ : Finset (Fin (2 * p - 1))).powerset.filter (fun C => C.card ≤ p),
          ((Nat.choose (2 * p - 1 - C.card) (p - C.card) : ℕ) : ZMod p) •
            ((AddMonoidAlgebra.single a_star (1 : ZMod p)) ^ (p - C.card) * ∏ j ∈ C, η j) := by
      have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
      let f : Finset (Fin (2 * p - 1)) → AddMonoidAlgebra (ZMod p) (Fin r → ZMod p) :=
        fun C => (AddMonoidAlgebra.single a_star (1 : ZMod p)) ^ (p - C.card) * ∏ j ∈ C, η j
      have h1 :
          ∑ I ∈ (Finset.univ : Finset (Fin (2 * p - 1))).powersetCard p,
            ∑ C ∈ I.powerset, (AddMonoidAlgebra.single a_star (1 : ZMod p)) ^ (I.card - C.card) *
              ∏ j ∈ C, η j =
          ∑ I ∈ (Finset.univ : Finset (Fin (2 * p - 1))).powersetCard p, ∑ C ∈ I.powerset, f C := by
        refine Finset.sum_congr rfl fun I hI => Finset.sum_congr rfl fun C _ => ?_
        rw [(Finset.mem_powersetCard.mp hI).2]
      rw [h1, Finset.sum_sigma']
      have hbij :
          ∑ x ∈ ((Finset.univ : Finset (Fin (2 * p - 1))).powersetCard p).sigma Finset.powerset, f x.2 =
          ∑ y ∈ ((Finset.univ : Finset (Fin (2 * p - 1))).powerset.filter (fun C => C.card ≤ p)).sigma
            (fun C => (Finset.univ \ C).powersetCard (p - C.card)), f y.1 := by
        refine Finset.sum_bij (fun ⟨I, C⟩ _ => ⟨C, I \ C⟩) ?_ ?_ ?_ ?_
        · rintro ⟨I, C⟩ hIC
          simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.mem_powerset,
            Finset.mem_filter, Finset.subset_univ, true_and] at hIC ⊢
          refine ⟨(Finset.card_le_card hIC.2).trans_eq hIC.1,
            Finset.sdiff_subset_sdiff (Finset.subset_univ _) Finset.Subset.rfl, ?_⟩
          rw [Finset.card_sdiff_of_subset hIC.2, hIC.1]
        · rintro ⟨I₁, C₁⟩ h1 ⟨I₂, C₂⟩ h2 hEq
          simp only [Sigma.mk.inj_iff, heq_eq_eq] at hEq
          rcases hEq with ⟨rfl, hdiff⟩
          simp only [Finset.mem_sigma, Finset.mem_powerset] at h1 h2
          have : I₁ = I₂ := by
            rw [← Finset.sdiff_union_of_subset h1.2, ← Finset.sdiff_union_of_subset h2.2, hdiff]
          subst this; rfl
        · rintro ⟨C, K⟩ hCK
          simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_powerset,
            Finset.mem_powersetCard, Finset.subset_univ, true_and] at hCK ⊢
          have hdisj : Disjoint K C := Finset.sdiff_disjoint.mono_left hCK.2.1
          refine ⟨⟨K ∪ C, C⟩, ⟨?_, Finset.subset_union_right⟩, ?_⟩
          · rw [Finset.card_union_of_disjoint hdisj, hCK.2.2]; omega
          · simp [Finset.union_sdiff_cancel_right hdisj]
        · rintro ⟨I, C⟩ _; rfl
      rw [hbij, Finset.sum_sigma]
      refine Finset.sum_congr rfl fun C _ => ?_
      dsimp only
      rw [Finset.sum_const, Finset.card_powersetCard,
          Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
          ← Nat.cast_smul_eq_nsmul (ZMod p)]
    rw [hswap]
    have hchoose_zero : ∀ C : Finset (Fin (2 * p - 1)), C.card ≤ p → C.card ≠ 0 → C.card ≠ p →
        ((Nat.choose (2 * p - 1 - C.card) (p - C.card) : ℕ) : ZMod p) = 0 := by
      intro C hle hne0 hnep
      have hp : p.Prime := Fact.out
      have hluc := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p)
        (n := 2 * p - 1 - C.card) (k := p - C.card)
      have hn_eq : 2 * p - 1 - C.card = 1 * p + (p - 1 - C.card) := by omega
      have h1 : (2 * p - 1 - C.card) % p = p - 1 - C.card := by
        rw [hn_eq, add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      have h2 : (p - C.card) % p = p - C.card := Nat.mod_eq_of_lt (by omega)
      rw [h1, h2] at hluc
      have hcz : Nat.choose (p - 1 - C.card) (p - C.card) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      rw [hcz, zero_mul] at hluc
      exact (ZMod.natCast_eq_zero_iff _ p).mpr (Nat.dvd_of_mod_eq_zero (by simpa [Nat.ModEq] using hluc))
    have hchoose_top : ((Nat.choose (2 * p - 1) p : ℕ) : ZMod p) = 1 := by
      have hp : p.Prime := Fact.out
      have hp2 : 2 ≤ p := hp.two_le
      have hluc := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p)
        (n := 2 * p - 1) (k := p)
      have hn_eq : 2 * p - 1 = 1 * p + (p - 1) := by omega
      have h1 : (2 * p - 1) % p = p - 1 := by
        rw [hn_eq, add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      have h2 : (2 * p - 1) / p = 1 := by
        rw [hn_eq, add_comm, Nat.add_mul_div_right _ _ hp.pos, Nat.div_eq_of_lt (by omega), zero_add]
      rw [h1, h2, Nat.mod_self, Nat.div_self hp.pos, Nat.choose_zero_right, Nat.choose_self, mul_one] at hluc
      simpa using (ZMod.natCast_eq_natCast_iff _ 1 p).mpr hluc
    have hsplit :
        ∑ C ∈ (Finset.univ : Finset (Fin (2 * p - 1))).powerset.filter (fun C => C.card ≤ p),
          ((Nat.choose (2 * p - 1 - C.card) (p - C.card) : ℕ) : ZMod p) •
            ((AddMonoidAlgebra.single a_star (1 : ZMod p)) ^ (p - C.card) * ∏ j ∈ C, η j) =
        (AddMonoidAlgebra.single a_star (1 : ZMod p)) ^ p +
          ∑ C ∈ (Finset.univ : Finset (Fin (2 * p - 1))).powersetCard p, ∏ j ∈ C, η j := by
      let S_all := (Finset.univ : Finset (Fin (2 * p - 1))).powerset.filter (fun C => C.card ≤ p)
      let S_keep := insert (∅ : Finset (Fin (2 * p - 1)))
        ((Finset.univ : Finset (Fin (2 * p - 1))).powersetCard p)
      have hsub : S_keep ⊆ S_all := by
        intro C hC
        simp only [S_keep, S_all, Finset.mem_insert, Finset.mem_powersetCard,
          Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and] at hC ⊢
        rcases hC with rfl | hCp
        · simp
        · exact le_of_eq hCp
      rw [← Finset.sum_subset hsub]
      · have hnot : (∅ : Finset (Fin (2 * p - 1))) ∉
            (Finset.univ : Finset (Fin (2 * p - 1))).powersetCard p := by
          simp only [Finset.mem_powersetCard, Finset.empty_subset, Finset.card_empty, true_and]
          exact Ne.symm (Fact.out : p.Prime).ne_zero
        rw [Finset.sum_insert hnot]
        congr 1
        · simp [hchoose_top]
        · refine Finset.sum_congr rfl fun C hC => ?_
          rw [Finset.mem_powersetCard] at hC
          simp [hC.2]
      · intro C hC hnot
        simp only [S_all, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and] at hC
        simp only [S_keep, Finset.mem_insert, Finset.mem_powersetCard, Finset.subset_univ,
          true_and, not_or] at hnot
        have hne0 : C.card ≠ 0 := fun h => hnot.1 (Finset.card_eq_zero.mp h)
        rw [hchoose_zero C hC hne0 hnot.2, zero_smul]
    rw [hsplit]
    have hpowp : (AddMonoidAlgebra.single a_star (1 : ZMod p)) ^ p = 1 := by
      rw [single_one_pow]
      have hpa : p • a_star = 0 := by ext i; simp [nsmul_eq_mul]
      rw [hpa, AddMonoidAlgebra.one_def]
    rw [hpowp, add_sub_cancel_left]
  rw [hexp]
  unfold elemSymm
  refine Ideal.sum_mem _ fun C hC => ?_
  rw [Finset.mem_powersetCard] at hC
  by_cases hdisj : Disjoint C Z
  · have hmem : ∏ j ∈ C, η j ∈ (augIdeal p p r) ^ (∑ j ∈ C, deg j) :=
      prod_mem_ideal_pow_deg (augIdeal p p r) C η deg (fun j _ => hη j)
    exact Ideal.pow_le_pow_right (hD C hC.2 hdisj) hmem
  · rw [Finset.not_disjoint_iff] at hdisj
    rcases hdisj with ⟨j₀, hj₀C, hj₀Z⟩
    have h0 : η j₀ = 0 := by simp [η, hZ j₀ hj₀Z]
    rw [Finset.prod_eq_zero hj₀C h0]
    exact Submodule.zero_mem _

/-- **Unified `e_p` Finishing Contradiction** (reused by both `SteinitzTwoPack` and `Reserve143`). -/
theorem ep_finish_contradiction {N p r d D z_pad : ℕ} [Fact p.Prime]
    (S : Fin N → Fin 3 → ZMod p)
    (hno : ¬ HasBoundedZeroSum (p + r) S)
    (hz : z_pad ≤ p - 1) (hdD : 3 * p - 2 ≤ d + D)
    (P_blk : Fin r → Finset (Fin N)) (P_c : Fin r → Fin N → ZMod p)
    (hPdisj : Pairwise (fun i j => Disjoint (P_blk i) (P_blk j)))
    (hPmem : ∏ i : Fin r,
        (1 - ∑ x ∈ P_blk i, P_c i x • AddMonoidAlgebra.single (S x) (1 : ZMod p)) ∈
      (augIdeal p p 3) ^ d)
    (B : Fin (2 * p - 1) → Finset (Fin N ⊕ Fin z_pad))
    (c : Fin (2 * p - 1) → (Fin N ⊕ Fin z_pad) → ZMod p)
    (hBdisj : Pairwise (fun i j => Disjoint (B i) (B j)))
    (hBPdisj : ∀ (j : Fin (2 * p - 1)) (i : Fin r) (x : Fin N),
      Sum.inl x ∈ B j → x ∉ P_blk i)
    (hEmem : elemSymm p (fun j => ∑ y ∈ B j, c j y •
        AddMonoidAlgebra.single (Sum.elim S (fun _ => 0) y) (1 : ZMod p)) - 1 ∈
      (augIdeal p p 3) ^ D) :
    False := by
  let W : Fin N ⊕ Fin z_pad → Fin 3 → ZMod p := Sum.elim S (fun _ => 0)
  let H : Fin r → AddMonoidAlgebra (ZMod p) (Fin 3 → ZMod p) := fun i =>
    ∑ x ∈ P_blk i, P_c i x • AddMonoidAlgebra.single (S x) (1 : ZMod p)
  let PiProd : AddMonoidAlgebra (ZMod p) (Fin 3 → ZMod p) := ∏ i : Fin r, (1 - H i)
  let F : Fin (2 * p - 1) → AddMonoidAlgebra (ZMod p) (Fin 3 → ZMod p) := fun j =>
    ∑ y ∈ B j, c j y • AddMonoidAlgebra.single (W y) (1 : ZMod p)
  have hprod0 : (elemSymm p F - 1) * PiProd = 0 := by
    have hmul : (elemSymm p F - 1) * PiProd ∈ (augIdeal p p 3) ^ (D + d) := by
      rw [pow_add]; exact Ideal.mul_mem_mul hEmem hPmem
    have hbot : (augIdeal p p 3) ^ (D + d) ≤ (augIdeal p p 3) ^ (3 * p - 2) :=
      Ideal.pow_le_pow_right (by omega)
    have hzero : (augIdeal p p 3) ^ (3 * p - 2) = ⊥ := augIdeal_cube_pow_eq_bot p
    exact Ideal.mem_bot.mp (hzero ▸ hbot hmul)
  have heq : elemSymm p F * PiProd = PiProd := sub_eq_zero.mp (by simpa [sub_mul, one_mul] using hprod0)
  have hexp_Pi : PiProd = ∑ A ∈ (Finset.univ : Finset (Fin r)).powerset,
      ((-1 : ZMod p) ^ A.card) • ∏ i ∈ A, H i := by
    rw [show PiProd = ∏ i : Fin r, (1 - H i) from rfl, prod_one_sub_eq_sum_powerset]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [Algebra.smul_def, map_pow, map_neg, map_one]
  have hPi0 : PiProd.coeff 0 = 1 := by
    rw [hexp_Pi, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    rw [Finset.sum_eq_single (∅ : Finset (Fin r))]
    · simp [AddMonoidAlgebra.one_def]
    · intro A _ hAne
      by_contra hnz
      rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul] at hnz
      obtain ⟨I, hIcard, _, hIsum⟩ :=
        exists_subset_of_prod_coeff_ne_zero P_blk P_c S A hPdisj 0 (right_ne_zero_of_mul hnz)
      have hIne : I.Nonempty := Finset.card_pos.mp (hIcard.symm ▸ Finset.card_pos.mpr
        (Finset.nonempty_iff_ne_empty.mpr hAne))
      have hIle : I.card ≤ p + r := by
        have hAr : A.card ≤ r := (Finset.card_le_univ A).trans (by simp)
        omega
      exact hno ⟨I, hIne, hIle, hIsum⟩
    · intro h; exact absurd (Finset.mem_powerset.mpr (Finset.empty_subset _)) h
  have hLHS : (elemSymm p F * PiProd).coeff 0 ≠ 0 := by rw [heq, hPi0]; exact one_ne_zero
  have hexp_all : elemSymm p F * PiProd =
      ∑ C ∈ (Finset.univ : Finset (Fin (2 * p - 1))).powersetCard p,
        ∑ A ∈ (Finset.univ : Finset (Fin r)).powerset,
          ((-1 : ZMod p) ^ A.card) • ((∏ j ∈ C, F j) * (∏ i ∈ A, H i)) := by
    unfold elemSymm
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun C _ => ?_
    rw [hexp_Pi, Finset.mul_sum]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [mul_smul_comm]
  rw [hexp_all, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply] at hLHS
  obtain ⟨C, hCmem, hCnz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hLHS
  rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply] at hCnz
  obtain ⟨A, _, hAnz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hCnz
  rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul] at hAnz
  have hCA_nz : ((∏ j ∈ C, F j) * (∏ i ∈ A, H i)).coeff 0 ≠ 0 := right_ne_zero_of_mul hAnz
  let idx := Fin (2 * p - 1) ⊕ Fin r
  let B_all : idx → Finset (Fin N ⊕ Fin z_pad) :=
    Sum.elim B (fun i => (P_blk i).image Sum.inl)
  let c_all : idx → (Fin N ⊕ Fin z_pad) → ZMod p :=
    Sum.elim c (fun i y => match y with | Sum.inl x => P_c i x | Sum.inr _ => 0)
  have hB_all_disj : Pairwise (fun u v => Disjoint (B_all u) (B_all v)) := by
    intro u v huv
    cases u with
    | inl j₁ =>
      cases v with
      | inl j₂ => exact hBdisj (fun h => huv (congrArg Sum.inl h))
      | inr i₂ =>
        rw [Finset.disjoint_left]
        intro y hy1 hy2
        rcases Finset.mem_image.mp hy2 with ⟨x, hx, rfl⟩
        exact hBPdisj j₁ i₂ x hy1 hx
    | inr i₁ =>
      cases v with
      | inl j₂ =>
        rw [Finset.disjoint_right]
        intro y hy2 hy1
        rcases Finset.mem_image.mp hy1 with ⟨x, hx, rfl⟩
        exact hBPdisj j₂ i₁ x hy2 hx
      | inr i₂ =>
        rw [Finset.disjoint_left]
        intro y hy1 hy2
        rcases Finset.mem_image.mp hy1 with ⟨x₁, hx1, rfl⟩
        rcases Finset.mem_image.mp hy2 with ⟨x₂, hx2, hEq⟩
        cases hEq
        exact Finset.disjoint_left.mp (hPdisj (fun h => huv (congrArg Sum.inr h))) hx1 hx2
  let CA : Finset idx := C.image Sum.inl ∪ A.image Sum.inr
  have hdisj_CA : Disjoint (C.image Sum.inl) (A.image Sum.inr) := by
    rw [Finset.disjoint_left]; intro u h1 h2
    rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩
    exact Sum.inl_ne_inr h.symm
  have hprod_eq : (∏ j ∈ C, F j) * (∏ i ∈ A, H i) =
      ∏ u ∈ CA, ∑ y ∈ B_all u, c_all u y • AddMonoidAlgebra.single (W y) (1 : ZMod p) := by
    rw [Finset.prod_union hdisj_CA,
        Finset.prod_image (fun _ _ _ _ h => Sum.inl.inj h),
        Finset.prod_image (fun _ _ _ _ h => Sum.inr.inj h)]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    dsimp only [H, B_all, c_all, W]
    rw [Sum.elim_inr, Finset.sum_image (fun _ _ _ _ h => Sum.inl.inj h)]
    rfl
  rw [hprod_eq] at hCA_nz
  obtain ⟨J, hJcard, _, hJsum⟩ :=
    exists_subset_of_prod_coeff_ne_zero B_all c_all W CA hB_all_disj 0 hCA_nz
  let I : Finset (Fin N) := Finset.univ.filter (fun x => Sum.inl x ∈ J)
  let Z_used : Finset (Fin z_pad) := Finset.univ.filter (fun t => Sum.inr t ∈ J)
  have hdisj_IZ : Disjoint (I.image Sum.inl) (Z_used.image Sum.inr) := by
    rw [Finset.disjoint_left]; intro y h1 h2
    rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩
    exact Sum.inl_ne_inr h.symm
  have heqJ : J = I.image Sum.inl ∪ Z_used.image Sum.inr := by
    ext y; cases y with
    | inl x => simp [I, Z_used]
    | inr t => simp [I, Z_used]
  have hJ_split : J.card = I.card + Z_used.card := by
    rw [heqJ, Finset.card_union_of_disjoint hdisj_IZ,
        Finset.card_image_of_injective _ Sum.inl_injective,
        Finset.card_image_of_injective _ Sum.inr_injective]
  have hCA_card : CA.card = C.card + A.card := by
    rw [Finset.card_union_of_disjoint hdisj_CA,
        Finset.card_image_of_injective _ Sum.inl_injective,
        Finset.card_image_of_injective _ Sum.inr_injective]
  have hCcard : C.card = p := (Finset.mem_powersetCard.mp hCmem).2
  have hAcard : A.card ≤ r := (Finset.card_le_univ A).trans (by simp)
  have hZcard : Z_used.card ≤ z_pad := (Finset.card_le_univ Z_used).trans (by simp)
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hIne : I.Nonempty := Finset.card_pos.mp (by omega)
  have hIle : I.card ≤ p + r := by omega
  have hIsum : ∑ x ∈ I, S x = 0 := by
    rw [heqJ, Finset.sum_union hdisj_IZ,
        Finset.sum_image (fun _ _ _ _ h => Sum.inl.inj h),
        Finset.sum_image (fun _ _ _ _ h => Sum.inr.inj h)] at hJsum
    simpa [W] using hJsum
  exact hno ⟨I, hIne, hIle, hIsum⟩

end SharedAlgebraHelpers

section SteinitzPeeling

/-- Given a finite set `U` and `φ : α → Fin d → K`, if `Span(φ '' U)` has `finrank ≤ D`,
there exists a subset `B ⊆ U` with `B.card ≤ D` spanning every `φ u` (`u ∈ U`). -/
lemma peel_subspace_basis {K : Type*} [Field K] {α : Type*} [DecidableEq α] {d : ℕ}
    (U : Finset α) (φ : α → Fin d → K) (D : ℕ)
    (hD : Module.finrank K (Submodule.span K (Set.range (fun x : U => φ x.val))) ≤ D) :
    ∃ B ⊆ U, B.card ≤ D ∧
      ∀ u ∈ U, ∃ c : α → K, ∑ x ∈ B, c x • φ x = φ u := by
  classical
  let S : Finset (Finset α) :=
    U.powerset.filter (fun B => LinearIndependent K (fun x : B => φ x.val))
  have hSne : S.Nonempty := ⟨∅, by
    simp only [S, Finset.mem_filter, Finset.mem_powerset, Finset.empty_subset, true_and]
    exact linearIndependent_empty_type⟩
  obtain ⟨B, hBS, hBmax⟩ := Finset.exists_max_image S Finset.card hSne
  simp only [S, Finset.mem_filter, Finset.mem_powerset] at hBS
  rcases hBS with ⟨hBU, hBli⟩
  have hBcard : B.card ≤ D := by
    have hsub : Submodule.span K (Set.range (fun x : B => φ x.val)) ≤
        Submodule.span K (Set.range (fun x : U => φ x.val)) := by
      rw [Submodule.span_le]
      rintro v ⟨x, rfl⟩
      exact Submodule.subset_span ⟨⟨x.val, hBU x.property⟩, rfl⟩
    have hfr := finrank_span_eq_card hBli
    have hle := Submodule.finrank_mono hsub
    rw [hfr, Fintype.card_coe] at hle
    exact hle.trans hD
  refine ⟨B, hBU, hBcard, ?_⟩
  intro u huU
  have hmem : φ u ∈ Submodule.span K (Set.range (fun x : B => φ x.val)) := by
    by_contra hnotmem
    have huB : u ∉ B := fun hu => hnotmem (Submodule.subset_span ⟨⟨u, hu⟩, rfl⟩)
    let B' := insert u B
    have hB'U : B' ⊆ U := Finset.insert_subset huU hBU
    have hB'li : LinearIndependent K (fun x : B' => φ x.val) := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have hgu : g ⟨u, Finset.mem_insert_self u B⟩ = 0 := by
        by_contra hne
        apply hnotmem
        have hsplit := Finset.add_sum_erase (Finset.univ : Finset B')
          (fun x : B' => g x • φ x.val) (Finset.mem_univ ⟨u, Finset.mem_insert_self u B⟩)
        rw [hg] at hsplit
        have hneg : g ⟨u, Finset.mem_insert_self u B⟩ • φ u =
            -(∑ x ∈ (Finset.univ : Finset B').erase ⟨u, Finset.mem_insert_self u B⟩,
              g x • φ x.val) := eq_neg_of_add_eq_zero_left hsplit
        have hsum_eq : φ u = ∑ x ∈ (Finset.univ : Finset B').erase ⟨u, Finset.mem_insert_self u B⟩,
            (-(g ⟨u, Finset.mem_insert_self u B⟩)⁻¹ * g x) • φ x.val := by
          calc φ u = (g ⟨u, Finset.mem_insert_self u B⟩)⁻¹ •
                (g ⟨u, Finset.mem_insert_self u B⟩ • φ u) := by
                  rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
            _ = (g ⟨u, Finset.mem_insert_self u B⟩)⁻¹ •
                (-(∑ x ∈ (Finset.univ : Finset B').erase ⟨u, Finset.mem_insert_self u B⟩,
                  g x • φ x.val)) := by rw [hneg]
            _ = ∑ x ∈ (Finset.univ : Finset B').erase ⟨u, Finset.mem_insert_self u B⟩,
                (-(g ⟨u, Finset.mem_insert_self u B⟩)⁻¹ * g x) • φ x.val := by
                  rw [smul_neg, ← neg_smul, Finset.smul_sum]
                  refine Finset.sum_congr rfl fun x _ => by rw [smul_smul]
        rw [hsum_eq]
        refine Submodule.sum_mem _ fun x hx => ?_
        have hxB : x.val ∈ B := by
          rcases Finset.mem_insert.mp x.property with hEq | hxB
          · exact absurd (Subtype.ext hEq) (Finset.ne_of_mem_erase hx)
          · exact hxB
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨x.val, hxB⟩, rfl⟩)
      intro x
      by_cases hxu : x.val = u
      · exact (show x = ⟨u, Finset.mem_insert_self u B⟩ from Subtype.ext hxu) ▸ hgu
      · have hxB : x.val ∈ B := (Finset.mem_insert.mp x.property).resolve_left hxu
        let gB : B → K := fun y => g ⟨y.val, Finset.mem_insert_of_mem y.property⟩
        have hgB : ∑ y : B, gB y • φ y.val = 0 := by
          rw [← hg]
          rw [← Finset.add_sum_erase (Finset.univ : Finset B') _
            (Finset.mem_univ ⟨u, Finset.mem_insert_self u B⟩), hgu, zero_smul, zero_add]
          refine Finset.sum_bij (fun (y : B) _ => (⟨y.val, Finset.mem_insert_of_mem y.property⟩ : B'))
            ?_ ?_ ?_ ?_
          · intro y _
            refine Finset.mem_erase.mpr ⟨fun h => ?_, Finset.mem_univ _⟩
            have hyu : y.val = u := congrArg Subtype.val h
            exact huB (hyu ▸ y.property)
          · intro y₁ _ y₂ _ hEq
            exact Subtype.ext (Subtype.mk.inj hEq)
          · intro z hz
            have hzu : z.val ≠ u := fun h => (Finset.ne_of_mem_erase hz) (Subtype.ext h)
            exact ⟨⟨z.val, (Finset.mem_insert.mp z.property).resolve_left hzu⟩, Finset.mem_univ _, Subtype.ext rfl⟩
          · intro y _; rfl
        exact Fintype.linearIndependent_iff.mp hBli gB hgB ⟨x.val, hxB⟩
    have hB'S : B' ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hB'U, hB'li⟩
    have hle := hBmax B' hB'S
    rw [Finset.card_insert_of_notMem huB] at hle
    omega
  rw [Submodule.mem_span_range_iff_exists_fun] at hmem
  rcases hmem with ⟨c, hc⟩
  refine ⟨fun x => if h : x ∈ B then c ⟨x, h⟩ else 0, ?_⟩
  rw [← hc, ← Finset.sum_coe_sort B]
  refine Finset.sum_congr rfl fun x _ => by simp [x.property]

/-- If `v₀ ∉ span (φ '' U)` inside `Fin d → K`, then `finrank (span (φ '' U)) ≤ d - 1`. -/
lemma finrank_span_le_pred_of_not_mem {K : Type*} [Field K] {α : Type*} {d : ℕ}
    (U : Finset α) (φ : α → Fin d → K) (v₀ : Fin d → K)
    (hnot : v₀ ∉ Submodule.span K (Set.range (fun x : U => φ x.val))) :
    Module.finrank K (Submodule.span K (Set.range (fun x : U => φ x.val))) ≤ d - 1 := by
  have hne : Submodule.span K (Set.range (fun x : U => φ x.val)) ≠ ⊤ := fun htop =>
    hnot (by rw [htop]; exact Submodule.mem_top)
  have hlt : Module.finrank K (Submodule.span K (Set.range (fun x : U => φ x.val))) <
      Module.finrank K (Fin d → K) := Submodule.finrank_lt hne
  rw [Module.finrank_fin_fun] at hlt
  omega

/-- Peel `m` pairwise disjoint bases from `U` when `finrank (span (φ '' U)) ≤ D`. -/
lemma peel_many_subspace_bases {K : Type*} [Field K] {α : Type*} [DecidableEq α] {d : ℕ}
    (m D : ℕ) (U : Finset α) (φ : α → Fin d → K)
    (hD : Module.finrank K (Submodule.span K (Set.range (fun x : U => φ x.val))) ≤ D) :
    ∃ (B : Fin m → Finset α) (U' : Finset α),
      (∀ j, B j ⊆ U) ∧ U' ⊆ U ∧ (∀ j, Disjoint (B j) U') ∧
      Pairwise (fun i j => Disjoint (B i) (B j)) ∧
      U.card - m * D ≤ U'.card ∧
      (∀ j, ∀ u ∈ U', ∃ c : α → K, ∑ x ∈ B j, c x • φ x = φ u) := by
  induction m generalizing U with
  | zero =>
    exact ⟨Fin.elim0, U, fun j => j.elim0, Finset.Subset.rfl, fun j => j.elim0,
      fun i => i.elim0, by simp, fun j => j.elim0⟩
  | succ m ih =>
    obtain ⟨B₀, hB₀U, hB₀le, hB₀span⟩ := peel_subspace_basis U φ D hD
    let U₁ := U \ B₀
    have hU₁sub : U₁ ⊆ U := Finset.sdiff_subset
    have hD₁ : Module.finrank K (Submodule.span K (Set.range (fun x : U₁ => φ x.val))) ≤ D := by
      refine (Submodule.finrank_mono ?_).trans hD
      rw [Submodule.span_le]
      rintro v ⟨x, rfl⟩
      exact Submodule.subset_span ⟨⟨x.val, hU₁sub x.property⟩, rfl⟩
    obtain ⟨B, U', hBU₁, hU'U₁, hBU', hBdisj, hU'card, hBspan⟩ := ih U₁ hD₁
    refine ⟨Fin.cons B₀ B, U', ?_, hU'U₁.trans hU₁sub, ?_, ?_, ?_, ?_⟩
    · intro j; refine Fin.cases hB₀U (fun i => (hBU₁ i).trans hU₁sub) j
    · intro j; refine Fin.cases (Finset.disjoint_sdiff.mono_right hU'U₁) hBU' j
    · intro i j
      refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j <;> intro hij
      · exact absurd rfl hij
      · simp only [Fin.cons_zero, Fin.cons_succ]
        exact Finset.disjoint_sdiff.mono_right (hBU₁ j')
      · simp only [Fin.cons_zero, Fin.cons_succ]
        exact (Finset.disjoint_sdiff.mono_right (hBU₁ i')).symm
      · simp only [Fin.cons_succ]
        exact hBdisj (fun h => hij (congrArg Fin.succ h))
    · have hU₁card : U.card - D ≤ U₁.card := by rw [Finset.card_sdiff_of_subset hB₀U]; omega
      have : (m + 1) * D = m * D + D := by ring
      omega
    · intro j u hu
      refine Fin.cases (hB₀span u (hU₁sub (hU'U₁ hu))) (fun i => hBspan i u hu) j

/-- Peel up to `s` disjoint `Φ₂`-bases spanning `Φ₂(0)` (size `≤ 10` each), stopping early
if `Φ₂(0)` ceases to be spanned by the remainder. -/
lemma peel_phi2_zero_upto {α : Type*} [DecidableEq α] (p : ℕ) [Fact p.Prime]
    (s : ℕ) (U : Finset α) (S : α → Fin 3 → ZMod p) :
    ∃ (k : ℕ) (_ : k ≤ s) (B : Fin k → Finset α) (lam : Fin k → α → ZMod p) (U' : Finset α),
      (∀ j, B j ⊆ U) ∧ U' ⊆ U ∧ (∀ j, Disjoint (B j) U') ∧
      Pairwise (fun i j => Disjoint (B i) (B j)) ∧
      (∀ j, (B j).card ≤ 10) ∧
      U.card - 10 * k ≤ U'.card ∧
      (∀ j, ∑ x ∈ B j, lam j x • phi2 p (S x) = phi2 p 0) ∧
      (∀ j, ∀ u ∈ U', ∃ c : α → ZMod p, ∑ x ∈ B j, c x • phi2 p (S x) = phi2 p (S u)) ∧
      (k < s → phi2 p 0 ∉ Submodule.span (ZMod p) (Set.range (fun x : U' => phi2 p (S x.val)))) := by
  induction s generalizing U with
  | zero =>
    exact ⟨0, le_rfl, Fin.elim0, Fin.elim0, U, fun j => j.elim0, Finset.Subset.rfl,
      fun j => j.elim0, fun i => i.elim0, fun j => j.elim0, by simp,
      fun j => j.elim0, fun j => j.elim0, fun h => by omega⟩
  | succ s ih =>
    by_cases hmem : phi2 p 0 ∈ Submodule.span (ZMod p) (Set.range (fun x : U => phi2 p (S x.val)))
    · have hD10 : Module.finrank (ZMod p) (Submodule.span (ZMod p) (Set.range (fun x : U => phi2 p (S x.val)))) ≤ 10 := by
        calc _ ≤ Module.finrank (ZMod p) (Fin 10 → ZMod p) := Submodule.finrank_le _
          _ = 10 := Module.finrank_fin_fun _
      obtain ⟨B₀, hB₀U, hB₀le, hB₀span⟩ := peel_subspace_basis U (fun x => phi2 p (S x)) 10 hD10
      have hlam0 : ∃ lam0 : α → ZMod p, ∑ x ∈ B₀, lam0 x • phi2 p (S x) = phi2 p 0 := by
        have hsub : Submodule.span (ZMod p) (Set.range (fun x : U => phi2 p (S x.val))) ≤
            Submodule.span (ZMod p) (Set.range (fun x : B₀ => phi2 p (S x.val))) := by
          rw [Submodule.span_le]
          rintro v ⟨x, rfl⟩
          obtain ⟨c, hc⟩ := hB₀span x.val x.property
          change phi2 p (S x.val) ∈ Submodule.span (ZMod p) (Set.range (fun y : B₀ => phi2 p (S y.val)))
          rw [← hc]
          exact Submodule.sum_mem _ fun y hy => Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨y, hy⟩, rfl⟩)
        have hmem0 := hsub hmem
        rw [Submodule.mem_span_range_iff_exists_fun] at hmem0
        rcases hmem0 with ⟨c, hc⟩
        refine ⟨fun x => if h : x ∈ B₀ then c ⟨x, h⟩ else 0, ?_⟩
        rw [← hc, ← Finset.sum_coe_sort B₀]
        exact Finset.sum_congr rfl fun x _ => by simp [x.property]
      obtain ⟨lam0, hlam0_eq⟩ := hlam0
      let U₁ := U \ B₀
      obtain ⟨k, hks, B, lam, U', hBU₁, hU'U₁, hBU', hBdisj, hBcard, hU'card, hlam_eq, hBspan, hstop⟩ := ih U₁
      refine ⟨k + 1, by omega, Fin.cons B₀ B, Fin.cons lam0 lam, U', ?_, hU'U₁.trans Finset.sdiff_subset,
        ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro j; refine Fin.cases hB₀U (fun i => (hBU₁ i).trans Finset.sdiff_subset) j
      · intro j; refine Fin.cases (Finset.disjoint_sdiff.mono_right hU'U₁) hBU' j
      · intro i j
        refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j <;> intro hij
        · exact absurd rfl hij
        · simp only [Fin.cons_zero, Fin.cons_succ]; exact Finset.disjoint_sdiff.mono_right (hBU₁ j')
        · simp only [Fin.cons_zero, Fin.cons_succ]; exact (Finset.disjoint_sdiff.mono_right (hBU₁ i')).symm
        · simp only [Fin.cons_succ]; exact hBdisj (fun h => hij (congrArg Fin.succ h))
      · intro j; refine Fin.cases hB₀le hBcard j
      · have hU₁c : U.card - 10 ≤ U₁.card := by rw [Finset.card_sdiff_of_subset hB₀U]; omega
        omega
      · intro j; refine Fin.cases hlam0_eq hlam_eq j
      · intro j u hu; refine Fin.cases (hB₀span u (Finset.sdiff_subset (hU'U₁ hu))) (fun i => hBspan i u hu) j
      · intro hlt; exact hstop (by omega)
    · exact ⟨0, Nat.zero_le _, Fin.elim0, Fin.elim0, U, fun j => j.elim0, Finset.Subset.rfl,
        fun j => j.elim0, fun i => i.elim0, fun j => j.elim0, by simp,
        fun j => j.elim0, fun j => j.elim0, fun _ => hmem⟩

/-- **Steinitz Exchange Lemma for `Φ₂`**. -/
lemma steinitz_exchange_phi2 {α : Type*} [DecidableEq α] {p : ℕ} [Fact p.Prime]
    (S : α → Fin 3 → ZMod p) (B : Finset α) (lam : α → ZMod p) (x : α)
    (hxB : x ∈ B) (hlamx : lam x ≠ 0)
    (hsum0 : ∑ y ∈ B, lam y • phi2 p (S y) = phi2 p 0)
    {v : Fin 10 → ZMod p} (c : α → ZMod p) (hc : ∑ y ∈ B, c y • phi2 p (S y) = v) :
    ∃ (c0 : ZMod p) (c' : α → ZMod p),
      c0 • phi2 p 0 + ∑ y ∈ B.erase x, c' y • phi2 p (S y) = v := by
  have hx_eq : phi2 p (S x) = (lam x)⁻¹ • phi2 p 0 -
      ∑ y ∈ B.erase x, ((lam x)⁻¹ * lam y) • phi2 p (S y) := by
    rw [← Finset.add_sum_erase B (fun y => lam y • phi2 p (S y)) hxB] at hsum0
    have h1 : lam x • phi2 p (S x) = phi2 p 0 - ∑ y ∈ B.erase x, lam y • phi2 p (S y) :=
      eq_sub_of_add_eq hsum0
    calc phi2 p (S x) = (lam x)⁻¹ • (lam x • phi2 p (S x)) := by
            rw [smul_smul, inv_mul_cancel₀ hlamx, one_smul]
      _ = (lam x)⁻¹ • (phi2 p 0 - ∑ y ∈ B.erase x, lam y • phi2 p (S y)) := by rw [h1]
      _ = (lam x)⁻¹ • phi2 p 0 - ∑ y ∈ B.erase x, ((lam x)⁻¹ * lam y) • phi2 p (S y) := by
            rw [smul_sub, Finset.smul_sum]
            congr 1; refine Finset.sum_congr rfl fun y _ => by rw [smul_smul]
  refine ⟨c x * (lam x)⁻¹, fun y => c y - c x * (lam x)⁻¹ * lam y, ?_⟩
  rw [← hc, ← Finset.add_sum_erase B (fun y => c y • phi2 p (S y)) hxB, hx_eq]
  rw [smul_sub, smul_smul, Finset.smul_sum]
  simp_rw [smul_smul, sub_smul, Finset.sum_sub_distrib]
  have hassoc : ∑ y ∈ B.erase x, (c x * ((lam x)⁻¹ * lam y)) • phi2 p (S y) =
      ∑ y ∈ B.erase x, (c x * (lam x)⁻¹ * lam y) • phi2 p (S y) :=
    Finset.sum_congr rfl fun y _ => by rw [mul_assoc]
  rw [hassoc]
  abel

/-- **Zero-Seeded `Φ₁` Basis Extension**. -/
lemma peel_zero_seeded_phi1 {α : Type*} [DecidableEq α] {p : ℕ} [Fact p.Prime]
    (S : α → Fin 3 → ZMod p) (P R : Finset α)
    (hPR : Disjoint P R)
    (hP0 : ∀ u ∈ P, S u ≠ 0) (hPle2 : P.card ≤ 2)
    (hPdir : ∀ u ∈ P, ∀ v ∈ P, u ≠ v → projDir (S u) ≠ projDir (S v)) :
    ∃ E ⊆ R, E.card ≤ 3 - P.card ∧
      ∀ u ∈ R, ∃ (c0 : ZMod p) (c : α → ZMod p),
        c0 • phi1 p 0 + ∑ y ∈ P ∪ E, c y • phi1 p (S y) = phi1 p (S u) := by
  classical
  let W : Option α → Fin 3 → ZMod p := fun o => match o with | none => 0 | some a => S a
  let Seed : Finset (Option α) := insert none (P.image some)
  have hSeed_card : Seed.card = 1 + P.card := by
    rw [Finset.card_insert_of_notMem (by simp), Finset.card_image_of_injective _ (Option.some_injective α)]
    omega
  have hSeed_li : LinearIndependent (ZMod p) (fun x : Seed => phi1 p (W x.val)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    let gP : α → ZMod p := fun u =>
      if h : some u ∈ Seed then g ⟨some u, h⟩ else 0
    have hsumP : ∑ u ∈ P, gP u • S u = 0 := by
      have h123 : ∀ k : Fin 3, ∑ x : Seed, g x * (W x.val) k = 0 := by
        intro k
        have hk : (∑ x : Seed, g x • phi1 p (W x.val)) k.succ = 0 := by rw [hg]; rfl
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hk
        have hphi1_succ : ∀ v : Fin 3 → ZMod p, phi1 p v k.succ = v k := fun v => by
          fin_cases k <;> simp [phi1, coeff3_unit_0, coeff3_unit_1, coeff3_unit_2]
        simpa [hphi1_succ] using hk
      ext k
      have hk := h123 k
      rw [← Finset.add_sum_erase (Finset.univ : Finset Seed) _ (Finset.mem_univ ⟨none, Finset.mem_insert_self none _⟩)] at hk
      simp only [W, Pi.zero_apply, mul_zero, zero_add] at hk
      rw [Pi.zero_apply, ← hk, Finset.sum_apply]
      refine Finset.sum_bij (fun u hu => ⟨some u, Finset.mem_insert_of_mem (Finset.mem_image_of_mem some hu)⟩) ?_ ?_ ?_ ?_
      · intro u _; exact Finset.mem_erase.mpr ⟨fun h => Option.some_ne_none u (congrArg Subtype.val h), Finset.mem_univ _⟩
      · intro u₁ _ u₂ _ hEq; exact Option.some.inj (congrArg Subtype.val hEq)
      · intro x hx
        have hxne : x.val ≠ none := fun h => (Finset.ne_of_mem_erase hx) (Subtype.ext h)
        rcases Finset.mem_insert.mp x.property with h0 | h1
        · exact absurd h0 hxne
        · rcases Finset.mem_image.mp h1 with ⟨u, hu, huEq⟩
          exact ⟨u, hu, Subtype.ext huEq⟩
      · intro u hu
        have hmem : some u ∈ Seed := Finset.mem_insert_of_mem (Finset.mem_image_of_mem some hu)
        simp [gP, hmem, smul_eq_mul]
    have hgP0 : ∀ u ∈ P, gP u = 0 := by
      interval_cases hc : P.card
      · intro u hu; rw [Finset.card_eq_zero.mp hc] at hu; exact absurd hu (Finset.notMem_empty u)
      · obtain ⟨u₀, hPeq⟩ := Finset.card_eq_one.mp hc
        intro u hu
        have hu_eq : u = u₀ := Finset.mem_singleton.mp (hPeq ▸ hu)
        subst hu_eq
        rw [hPeq, Finset.sum_singleton] at hsumP
        exact (smul_eq_zero.mp hsumP).resolve_right (hP0 u hu)
      · obtain ⟨u₁, u₂, h12, hPeq⟩ := Finset.card_eq_two.mp hc
        have hu1 : u₁ ∈ P := hPeq ▸ Finset.mem_insert_self u₁ {u₂}
        have hu2 : u₂ ∈ P := hPeq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self u₂)
        have hlin := linearIndependent_pair_of_projDir_ne (hP0 u₁ hu1) (hP0 u₂ hu2) (hPdir u₁ hu1 u₂ hu2 h12)
        rw [hPeq, Finset.sum_pair h12] at hsumP
        have h0 := hlin _ _ hsumP
        intro u hu
        rcases Finset.mem_insert.mp (hPeq ▸ hu) with rfl | hu'
        · exact h0.1
        · rw [Finset.mem_singleton.mp hu']; exact h0.2
    have hgP : ∀ (u : α) (hu : u ∈ P),
        g ⟨some u, Finset.mem_insert_of_mem (Finset.mem_image_of_mem some hu)⟩ = 0 := by
      intro u hu
      have hmem : some u ∈ Seed := Finset.mem_insert_of_mem (Finset.mem_image_of_mem some hu)
      have := hgP0 u hu
      simpa [gP, hmem] using this
    have hg0 : g ⟨none, Finset.mem_insert_self none _⟩ = 0 := by
      have h0 := congrArg (fun v : Fin 4 → ZMod p => v 0) hg
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h0
      rw [← Finset.add_sum_erase (Finset.univ : Finset Seed) _ (Finset.mem_univ ⟨none, Finset.mem_insert_self none _⟩)] at h0
      have hrest : ∑ x ∈ (Finset.univ : Finset Seed).erase ⟨none, Finset.mem_insert_self none _⟩,
          g x * phi1 p (W x.val) 0 = 0 := by
        refine Finset.sum_eq_zero fun x hx => ?_
        have hxne : x.val ≠ none := fun h => (Finset.ne_of_mem_erase hx) (Subtype.ext h)
        rcases Finset.mem_insert.mp x.property with h0' | h1'
        · exact absurd h0' hxne
        · rcases Finset.mem_image.mp h1' with ⟨u, hu, huEq⟩
          have hxg : g x = 0 := by
            have : x = ⟨some u, Finset.mem_insert_of_mem (Finset.mem_image_of_mem some hu)⟩ := Subtype.ext huEq.symm
            rw [this]; exact hgP u hu
          rw [hxg, zero_mul]
      rw [hrest, add_zero] at h0
      simpa [W, phi1, coeff3_zero_zero_zero] using h0
    intro x
    rcases Finset.mem_insert.mp x.property with h0 | h1
    · exact (show x = ⟨none, Finset.mem_insert_self none _⟩ from Subtype.ext h0) ▸ hg0
    · rcases Finset.mem_image.mp h1 with ⟨u, hu, huEq⟩
      have : x = ⟨some u, Finset.mem_insert_of_mem (Finset.mem_image_of_mem some hu)⟩ := Subtype.ext huEq.symm
      rw [this]; exact hgP u hu
  let Cand : Finset (Finset α) :=
    R.powerset.filter (fun E => LinearIndependent (ZMod p)
      (fun x : ↥(Seed ∪ E.image some) => phi1 p (W x.val)))
  have hCne : Cand.Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset R), ?_⟩⟩
    exact hSeed_li.comp (fun x : ↥(Seed ∪ (∅ : Finset α).image some) => (⟨x.val, by simpa using x.property⟩ : Seed))
      (fun x y h => Subtype.ext (Subtype.mk.inj h))
  obtain ⟨E, hEC, hEmax⟩ := Finset.exists_max_image Cand Finset.card hCne
  simp only [Cand, Finset.mem_filter, Finset.mem_powerset] at hEC
  rcases hEC with ⟨hER, hEli⟩
  have hdisj_SE : Disjoint Seed (E.image some) := by
    rw [Finset.disjoint_left]
    intro o hoS hoE
    rcases Finset.mem_image.mp hoE with ⟨a, haE, rfl⟩
    rcases Finset.mem_insert.mp hoS with h0 | h1
    · exact Option.some_ne_none a h0
    · rcases Finset.mem_image.mp h1 with ⟨b, hbP, hba⟩
      cases hba
      exact Finset.disjoint_left.mp hPR hbP (hER haE)
  have hEcard : E.card ≤ 3 - P.card := by
    have hfr := finrank_span_eq_card hEli
    have hle : Module.finrank (ZMod p) (Submodule.span (ZMod p)
        (Set.range (fun x : ↥(Seed ∪ E.image some) => phi1 p (W x.val)))) ≤ 4 := by
      calc _ ≤ Module.finrank (ZMod p) (Fin 4 → ZMod p) := Submodule.finrank_le _
        _ = 4 := Module.finrank_fin_fun _
    rw [hfr, Fintype.card_coe, Finset.card_union_of_disjoint hdisj_SE, hSeed_card,
        Finset.card_image_of_injective _ (Option.some_injective α)] at hle
    omega
  refine ⟨E, hER, hEcard, ?_⟩
  intro u huR
  have hmem : phi1 p (S u) ∈ Submodule.span (ZMod p)
      (Set.range (fun x : ↥(Seed ∪ E.image some) => phi1 p (W x.val))) := by
    by_contra hnotmem
    have huE : u ∉ E := fun hu =>
      hnotmem (Submodule.subset_span ⟨⟨some u, Finset.mem_union_right _ (Finset.mem_image_of_mem some hu)⟩, rfl⟩)
    have hsu_not : (some u : Option α) ∉ Seed ∪ E.image some := by
      intro hmemSE
      rcases Finset.mem_union.mp hmemSE with hS | hE
      · rcases Finset.mem_insert.mp hS with h0 | h1
        · exact Option.some_ne_none u h0
        · rcases Finset.mem_image.mp h1 with ⟨b, hbP, hba⟩
          cases hba; exact Finset.disjoint_left.mp hPR hbP huR
      · rcases Finset.mem_image.mp hE with ⟨b, hbE, hba⟩
        cases hba; exact huE hbE
    let B' := insert (some u) (Seed ∪ E.image some)
    have hB'eq : Seed ∪ (insert u E).image some = B' := by
      ext o; simp only [B', Finset.image_insert, Finset.mem_union, Finset.mem_insert]; tauto
    have hB'li : LinearIndependent (ZMod p) (fun x : ↥(Seed ∪ (insert u E).image some) => phi1 p (W x.val)) := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      let u_pt : ↥(Seed ∪ (insert u E).image some) :=
        ⟨some u, Finset.mem_union_right _ (Finset.mem_image_of_mem some (Finset.mem_insert_self u E))⟩
      have hgu : g u_pt = 0 := by
        by_contra hne
        apply hnotmem
        have hsplit := Finset.add_sum_erase (Finset.univ : Finset ↥(Seed ∪ (insert u E).image some))
          (fun x => g x • phi1 p (W x.val)) (Finset.mem_univ u_pt)
        rw [hg] at hsplit
        have hneg : g u_pt • phi1 p (S u) =
            -(∑ x ∈ Finset.univ.erase u_pt, g x • phi1 p (W x.val)) := eq_neg_of_add_eq_zero_left hsplit
        have hsum_eq : phi1 p (S u) =
            ∑ x ∈ Finset.univ.erase u_pt, (-(g u_pt)⁻¹ * g x) • phi1 p (W x.val) := by
          calc phi1 p (S u) = (g u_pt)⁻¹ • (g u_pt • phi1 p (S u)) := by
                  rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
            _ = (g u_pt)⁻¹ • (-(∑ x ∈ Finset.univ.erase u_pt, g x • phi1 p (W x.val))) := by rw [hneg]
            _ = ∑ x ∈ Finset.univ.erase u_pt, (-(g u_pt)⁻¹ * g x) • phi1 p (W x.val) := by
                  rw [smul_neg, ← neg_smul, Finset.smul_sum]
                  exact Finset.sum_congr rfl fun x _ => by rw [smul_smul]
        rw [hsum_eq]
        refine Submodule.sum_mem _ fun x hx => ?_
        have hxSE : x.val ∈ Seed ∪ E.image some := by
          have hmem' : x.val ∈ B' := hB'eq ▸ x.property
          exact (Finset.mem_insert.mp hmem').resolve_left (fun h => Finset.ne_of_mem_erase hx (Subtype.ext h))
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨x.val, hxSE⟩, rfl⟩)
      intro x
      by_cases hxu : x = u_pt
      · exact hxu ▸ hgu
      · have hxSE : x.val ∈ Seed ∪ E.image some := by
          have hmem' : x.val ∈ B' := hB'eq ▸ x.property
          exact (Finset.mem_insert.mp hmem').resolve_left (fun h => hxu (Subtype.ext h))
        let g0 : ↥(Seed ∪ E.image some) → ZMod p :=
          fun y => g ⟨y.val, hB'eq.symm ▸ Finset.mem_insert_of_mem y.property⟩
        have hg0 : ∑ y : ↥(Seed ∪ E.image some), g0 y • phi1 p (W y.val) = 0 := by
          rw [← hg, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u_pt), hgu, zero_smul, zero_add]
          refine Finset.sum_bij (fun (y : ↥(Seed ∪ E.image some)) _ =>
            (⟨y.val, hB'eq.symm ▸ Finset.mem_insert_of_mem y.property⟩ : ↥(Seed ∪ (insert u E).image some)))
            ?_ ?_ ?_ ?_
          · intro y _
            refine Finset.mem_erase.mpr ⟨fun h => ?_, Finset.mem_univ _⟩
            have hyu : y.val = some u := congrArg Subtype.val h
            exact hsu_not (hyu ▸ y.property)
          · intro y₁ _ y₂ _ hEq
            exact Subtype.ext (Subtype.mk.inj hEq)
          · intro z hz
            have hzB' : z.val ∈ B' := hB'eq ▸ z.property
            have hzSE : z.val ∈ Seed ∪ E.image some :=
              (Finset.mem_insert.mp hzB').resolve_left
                (fun h => Finset.ne_of_mem_erase hz (Subtype.ext h))
            exact ⟨⟨z.val, hzSE⟩, Finset.mem_univ _, Subtype.ext rfl⟩
          · intro y _; rfl
        exact Fintype.linearIndependent_iff.mp hEli g0 hg0 ⟨x.val, hxSE⟩
    have hE'C : insert u E ∈ Cand :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset huR hER), hB'li⟩
    have hle := hEmax (insert u E) hE'C
    rw [Finset.card_insert_of_notMem huE] at hle
    omega
  rw [Submodule.mem_span_range_iff_exists_fun] at hmem
  rcases hmem with ⟨f, hf⟩
  let c0 : ZMod p := f ⟨none, Finset.mem_union_left _ (Finset.mem_insert_self none _)⟩
  let c : α → ZMod p := fun a =>
    if h : some a ∈ Seed ∪ E.image some then f ⟨some a, h⟩ else 0
  refine ⟨c0, c, ?_⟩
  rw [← hf]
  rw [← Finset.add_sum_erase (Finset.univ : Finset ↥(Seed ∪ E.image some)) _
    (Finset.mem_univ ⟨none, Finset.mem_union_left _ (Finset.mem_insert_self none _)⟩)]
  congr 1
  refine Finset.sum_bij (fun y hy => (⟨some y, by
    rcases Finset.mem_union.mp hy with hP | hE
    · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem some hP))
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem some hE)⟩ : ↥(Seed ∪ E.image some))) ?_ ?_ ?_ ?_
  · intro y _; exact Finset.mem_erase.mpr ⟨fun h => Option.some_ne_none y (Subtype.mk.inj h), Finset.mem_univ _⟩
  · intro y₁ _ y₂ _ hEq; exact Option.some.inj (Subtype.mk.inj hEq)
  · intro z hz
    have hzne : z.val ≠ none := fun h => Finset.ne_of_mem_erase hz (Subtype.ext h)
    rcases Finset.mem_union.mp z.property with hS | hE
    · rcases Finset.mem_insert.mp hS with h0 | h1
      · exact absurd h0 hzne
      · rcases Finset.mem_image.mp h1 with ⟨y, hyP, hyEq⟩
        exact ⟨y, Finset.mem_union_left _ hyP, Subtype.ext hyEq⟩
    · rcases Finset.mem_image.mp hE with ⟨y, hyE, hyEq⟩
      exact ⟨y, Finset.mem_union_right _ hyE, Subtype.ext hyEq⟩
  · intro y hy
    have hmem' : some y ∈ Seed ∪ E.image some := by
      rcases Finset.mem_union.mp hy with hP | hE
      · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem some hP))
      · exact Finset.mem_union_right _ (Finset.mem_image_of_mem some hE)
    simp only [c, hmem', ↓reduceDIte, W]

/-- Peel `m₁` pairwise disjoint zero-seeded `Φ₁` extensions `E_t ⊆ R` for seeds `P : Fin m₁ → Finset α`. -/
lemma peel_many_zero_seeded_phi1 {α : Type*} [DecidableEq α] {p : ℕ} [Fact p.Prime]
    (m₁ : ℕ) (S : α → Fin 3 → ZMod p)
    (P : Fin m₁ → Finset α) (R : Finset α)
    (hPR : ∀ t, Disjoint (P t) R)
    (hP0 : ∀ t, ∀ u ∈ P t, S u ≠ 0)
    (hPle2 : ∀ t, (P t).card ≤ 2)
    (hPdir : ∀ t, ∀ u ∈ P t, ∀ v ∈ P t, u ≠ v → projDir (S u) ≠ projDir (S v)) :
    ∃ (E : Fin m₁ → Finset α) (R' : Finset α),
      (∀ t, E t ⊆ R) ∧ R' ⊆ R ∧ (∀ t, Disjoint (E t) R') ∧
      Pairwise (fun t₁ t₂ => Disjoint (E t₁) (E t₂)) ∧
      R.card - ∑ t : Fin m₁, (3 - (P t).card) ≤ R'.card ∧
      (∀ t, ∀ u ∈ R', ∃ (c0 : ZMod p) (c : α → ZMod p),
        c0 • phi1 p 0 + ∑ y ∈ P t ∪ E t, c y • phi1 p (S y) = phi1 p (S u)) := by
  induction m₁ generalizing R with
  | zero =>
    exact ⟨Fin.elim0, R, fun t => t.elim0, Finset.Subset.rfl, fun t => t.elim0,
      fun t => t.elim0, by simp, fun t => t.elim0⟩
  | succ m₁ ih =>
    obtain ⟨E₀, hE₀R, hE₀card, hE₀span⟩ :=
      peel_zero_seeded_phi1 S (P 0) R (hPR 0) (hP0 0) (hPle2 0) (hPdir 0)
    let R₁ := R \ E₀
    obtain ⟨E, R', hER₁, hR'R₁, hER', hEdisj, hR'card, hEspan⟩ :=
      ih (fun t => P t.succ) R₁ (fun t => (hPR t.succ).mono_right Finset.sdiff_subset)
        (fun t => hP0 t.succ) (fun t => hPle2 t.succ) (fun t => hPdir t.succ)
    refine ⟨Fin.cons E₀ E, R', ?_, hR'R₁.trans Finset.sdiff_subset, ?_, ?_, ?_, ?_⟩
    · intro t; refine Fin.cases hE₀R (fun i => (hER₁ i).trans Finset.sdiff_subset) t
    · intro t; refine Fin.cases (Finset.disjoint_sdiff.mono_right hR'R₁) hER' t
    · intro t₁ t₂
      refine Fin.cases ?_ (fun i => ?_) t₁ <;> refine Fin.cases ?_ (fun j => ?_) t₂ <;> intro hne
      · exact absurd rfl hne
      · simp only [Fin.cons_zero, Fin.cons_succ]; exact Finset.disjoint_sdiff.mono_right (hER₁ j)
      · simp only [Fin.cons_zero, Fin.cons_succ]; exact (Finset.disjoint_sdiff.mono_right (hER₁ i)).symm
      · simp only [Fin.cons_succ]; exact hEdisj (fun h => hne (congrArg Fin.succ h))
    · have hR₁c : R.card - (3 - (P 0).card) ≤ R₁.card := by
        rw [Finset.card_sdiff_of_subset hE₀R]; omega
      rw [Fin.sum_univ_succ]
      omega
    · intro t u hu
      refine Fin.cases (hE₀span u (Finset.sdiff_subset (hR'R₁ hu))) (fun i => hEspan i u hu) t

end SteinitzPeeling

section SteinitzBranches

/-- Helper: degree sum lower bound `3*p - m1 ≤ ∑_{j ∈ C} deg j` when `m2` indices have `deg = 3`,
`m1` indices have `deg = 2`, and the last index `2*p - 2` is excluded (`m2 + m1 = 2*p - 2`). -/
lemma deg_sum_ge_three_mul_sub (p m2 m1 : ℕ) (hp2 : 2 ≤ p) (hm : m2 + m1 = 2 * p - 2) (hm1 : m1 ≤ p)
    (C : Finset (Fin (2 * p - 1))) (hC : C.card = p)
    (hnotlast : ⟨2 * p - 2, by omega⟩ ∉ C) :
    3 * p - m1 ≤ ∑ j ∈ C, (if j.val < m2 then 3 else if j.val < m2 + m1 then 2 else 0) := by
  let deg : Fin (2 * p - 1) → ℕ := fun j => if j.val < m2 then 3 else if j.val < m2 + m1 then 2 else 0
  let C3 := C.filter (fun j : Fin (2 * p - 1) => j.val < m2)
  let C2 := C.filter (fun j : Fin (2 * p - 1) => ¬ j.val < m2)
  have hC2_le : C2.card ≤ m1 := by
    have hsub : C2 ⊆ Finset.univ.filter (fun j : Fin (2 * p - 1) => m2 ≤ j.val ∧ j.val < m2 + m1) := by
      intro j hj; rw [Finset.mem_filter] at hj ⊢
      refine ⟨Finset.mem_univ _, by omega, ?_⟩
      have hne : j.val ≠ 2 * p - 2 := fun h => hnotlast (by
        have : (⟨2 * p - 2, by omega⟩ : Fin (2 * p - 1)) = j := Fin.ext h.symm
        rw [this]; exact hj.1)
      have := j.isLt; omega
    calc C2.card ≤ (Finset.univ.filter (fun j : Fin (2 * p - 1) => m2 ≤ j.val ∧ j.val < m2 + m1)).card :=
          Finset.card_le_card hsub
      _ = (Finset.Ico m2 (m2 + m1)).card := by
          refine Finset.card_bij (fun j _ => j.val) ?_ ?_ ?_
          · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico] at hj ⊢; exact hj
          · intro a _ b _ h; exact Fin.ext h
          · intro b hb; rw [Finset.mem_Ico] at hb
            exact ⟨⟨b, by omega⟩, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hb, rfl⟩
      _ = m1 := by rw [Nat.card_Ico]; omega
  have hpart : C3.card + C2.card = p := by
    have := Finset.card_filter_add_card_filter_not (s := C) (p := fun j : Fin (2 * p - 1) => j.val < m2)
    dsimp only [C3, C2]; omega
  have hsum : ∑ j ∈ C, deg j = 3 * C3.card + 2 * C2.card := by
    rw [← Finset.sum_filter_add_sum_filter_not C (fun j : Fin (2 * p - 1) => j.val < m2)]
    have h3 : ∑ j ∈ C3, deg j = 3 * C3.card := by
      have : ∑ j ∈ C3, deg j = ∑ _j ∈ C3, 3 := Finset.sum_congr rfl fun j hj => by
        simp [deg, (Finset.mem_filter.mp hj).2]
      rw [this, Finset.sum_const, smul_eq_mul, mul_comm]
    have h2 : ∑ j ∈ C2, deg j = 2 * C2.card := by
      have : ∑ j ∈ C2, deg j = ∑ _j ∈ C2, 2 := Finset.sum_congr rfl fun j hj => by
        rw [Finset.mem_filter] at hj
        have hne : j.val ≠ 2 * p - 2 := fun h => hnotlast (by
          have : (⟨2 * p - 2, by omega⟩ : Fin (2 * p - 1)) = j := Fin.ext h.symm
          rw [this]; exact hj.1)
        have := j.isLt; simp [deg, hj.2, show j.val < m2 + m1 by omega]
      rw [this, Finset.sum_const, smul_eq_mul, mul_comm]
    rw [h3, h2]
  change 3 * p - m1 ≤ ∑ j ∈ C, deg j
  omega

/-- **Branch 1 (Subcase 1a-ok)**: `dim Φ₂(S') ≤ 9` already after `i < s` blocks. -/
lemma steinitz_branch_dim9 {N p r d m1 m2 : ℕ} [Fact p.Prime]
    (S : Fin N → Fin 3 → ZMod p) (hno : ¬ HasBoundedZeroSum (p + r) S)
    (hm : m2 + m1 = 2 * p - 2) (hm1 : m1 ≤ p - 1) (hd : 3 * p - 2 ≤ d + (3 * p - m1))
    (P_blk : Fin r → Finset (Fin N)) (P_c : Fin r → Fin N → ZMod p)
    (hPdisj : Pairwise (fun i j => Disjoint (P_blk i) (P_blk j)))
    (hPmem : ∏ i : Fin r, (1 - ∑ x ∈ P_blk i, P_c i x • AddMonoidAlgebra.single (S x) (1 : ZMod p)) ∈
      (augIdeal p p 3) ^ d)
    (S' : Finset (Fin N)) (hPS'disj : ∀ t, Disjoint (P_blk t) S')
    (hS'card : 9 * m2 + 3 * m1 + 1 ≤ S'.card)
    (hD9 : Module.finrank (ZMod p) (Submodule.span (ZMod p) (Set.range (fun x : S' => phi2 p (S x.val)))) ≤ 9) :
    False := by
  obtain ⟨B3, R1, hB3S', hR1S', hB3R1, hB3disj, hR1card, hB3span⟩ :=
    peel_many_subspace_bases m2 9 S' (fun x => phi2 p (S x)) hD9
  obtain ⟨E2, R2, hE2R1, hR2R1, hE2R2, hE2disj, hR2card, hE2span⟩ :=
    peel_many_zero_seeded_phi1 m1 S (fun _ => ∅) R1 (fun _ => Finset.disjoint_empty_left _)
      (fun _ _ h => absurd h (Finset.notMem_empty _)) (fun _ => by simp)
      (fun _ _ h => absurd h (Finset.notMem_empty _))
  have hR2ne : R2.Nonempty := by
    have hsum3 : ∑ _t : Fin m1, (3 - (∅ : Finset (Fin N)).card) = 3 * m1 := by
      simp [Finset.sum_const, smul_eq_mul, mul_comm]
    rw [hsum3] at hR2card
    exact Finset.card_pos.mp (by omega)
  obtain ⟨a_star, ha_star⟩ := hR2ne
  let B : Fin (2 * p - 1) → Finset (Fin N ⊕ Fin m1) := fun j =>
    if h1 : j.val < m2 then (B3 ⟨j.val, h1⟩).image Sum.inl
    else if h2 : j.val < m2 + m1 then
      insert (Sum.inr ⟨j.val - m2, by omega⟩) ((E2 ⟨j.val - m2, by omega⟩).image Sum.inl)
    else {Sum.inl a_star}
  have hBdisj : Pairwise (fun j₁ j₂ => Disjoint (B j₁) (B j₂)) := by
    intro j₁ j₂ hne
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    cases y with
    | inr t =>
      have htag : ∀ j : Fin (2 * p - 1), Sum.inr t ∈ B j → m2 ≤ j.val ∧ j.val < m2 + m1 ∧ t.val = j.val - m2 := by
        intro j hj; dsimp only [B] at hj; split_ifs at hj with h1 h2
        · rcases Finset.mem_image.mp hj with ⟨_, _, h0⟩; exact absurd h0 Sum.inl_ne_inr
        · rcases Finset.mem_insert.mp hj with hEq | hj'
          · exact ⟨by omega, h2, congrArg Fin.val (Sum.inr.inj hEq)⟩
          · rcases Finset.mem_image.mp hj' with ⟨_, _, h0⟩; exact absurd h0 Sum.inl_ne_inr
        · rw [Finset.mem_singleton] at hj; exact absurd hj.symm Sum.inl_ne_inr
      have h1 := htag j₁ hy1; have h2 := htag j₂ hy2
      exact hne (Fin.ext (by omega))
    | inl x =>
      have hloc : ∀ j : Fin (2 * p - 1), Sum.inl x ∈ B j →
          (∃ h1 : j.val < m2, x ∈ B3 ⟨j.val, h1⟩) ∨
          (∃ h1 : ¬ j.val < m2, ∃ h2 : j.val < m2 + m1, x ∈ E2 ⟨j.val - m2, by omega⟩) ∨
          (j.val = 2 * p - 2 ∧ x = a_star) := by
        intro j hj; dsimp only [B] at hj; split_ifs at hj with h1 h2
        · rcases Finset.mem_image.mp hj with ⟨a, ha, hEq⟩; cases hEq; exact Or.inl ⟨h1, ha⟩
        · rcases Finset.mem_insert.mp hj with h0 | hj'
          · exact absurd h0 Sum.inl_ne_inr
          · rcases Finset.mem_image.mp hj' with ⟨a, ha, hEq⟩; cases hEq; exact Or.inr (Or.inl ⟨h1, h2, ha⟩)
        · rw [Finset.mem_singleton] at hj; cases hj; exact Or.inr (Or.inr ⟨by have := j.isLt; omega, rfl⟩)
      rcases hloc j₁ hy1 with ⟨h1, hx1⟩ | ⟨_, h2, hx1⟩ | ⟨h1, rfl⟩ <;>
      rcases hloc j₂ hy2 with ⟨h1', hx2⟩ | ⟨_, h2', hx2⟩ | ⟨h2', hx2⟩
      · exact Finset.disjoint_left.mp (hB3disj (fun h => hne (Fin.ext (by simpa using congrArg Fin.val h)))) hx1 hx2
      · exact Finset.disjoint_left.mp (hB3R1 _) hx1 (hE2R1 _ hx2)
      · subst hx2; exact Finset.disjoint_left.mp (hB3R1 _) hx1 (hR2R1 ha_star)
      · exact Finset.disjoint_left.mp (hB3R1 _) hx2 (hE2R1 _ hx1)
      · exact Finset.disjoint_left.mp (hE2disj (fun h => hne (Fin.ext (by
          have := congrArg Fin.val h; dsimp at this; omega)))) hx1 hx2
      · subst hx2; exact Finset.disjoint_left.mp (hE2R2 _) hx1 ha_star
      · exact Finset.disjoint_left.mp (hB3R1 _) hx2 (hR2R1 ha_star)
      · exact Finset.disjoint_left.mp (hE2R2 _) hx2 ha_star
      · exact hne (Fin.ext (by omega))
  have hBPdisj : ∀ (j : Fin (2 * p - 1)) (t : Fin r) (x : Fin N), Sum.inl x ∈ B j → x ∉ P_blk t := by
    intro j t x hx
    have hxS' : x ∈ S' := by
      dsimp only [B] at hx; split_ifs at hx with h1 h2
      · rcases Finset.mem_image.mp hx with ⟨a, ha, hEq⟩; cases hEq; exact hB3S' _ ha
      · rcases Finset.mem_insert.mp hx with h0 | hx'
        · exact absurd h0 Sum.inl_ne_inr
        · rcases Finset.mem_image.mp hx' with ⟨a, ha, hEq⟩; cases hEq; exact hR1S' (hE2R1 _ ha)
      · rw [Finset.mem_singleton] at hx; cases hx; exact hR1S' (hR2R1 ha_star)
    exact Finset.disjoint_right.mp (hPS'disj t) hxS'
  let deg : Fin (2 * p - 1) → ℕ := fun j => if j.val < m2 then 3 else if j.val < m2 + m1 then 2 else 0
  have hcoeffs : ∀ j : Fin (2 * p - 1),
      ∃ cj : (Fin N ⊕ Fin m1) → ZMod p,
        ((∑ y ∈ B j, cj y • AddMonoidAlgebra.single (Sum.elim S (fun _ => 0) y) (1 : ZMod p)) -
          AddMonoidAlgebra.single (S a_star) 1 ∈ (augIdeal p p 3) ^ deg j) ∧
        (j.val = 2 * p - 2 →
          ∑ y ∈ B j, cj y • AddMonoidAlgebra.single (Sum.elim S (fun _ => 0) y) (1 : ZMod p) =
            AddMonoidAlgebra.single (S a_star) 1) := by
    intro j
    by_cases h1 : j.val < m2
    · obtain ⟨cf, hcf⟩ := hB3span ⟨j.val, h1⟩ a_star (hR2R1 ha_star)
      refine ⟨fun y => match y with | Sum.inl x => cf x | Sum.inr _ => 0, ?_, fun h => by omega⟩
      simp only [B, deg, h1, ↓reduceDIte, ↓reduceIte,
        Finset.sum_image (fun _ _ _ _ h => Sum.inl.inj h), Sum.elim_inl]
      exact block_sub_single_mem_pow3 p _ cf S (S a_star) (phi2_eq_implies_degLt3_3 p _ cf S _ hcf)
    · by_cases h2 : j.val < m2 + m1
      · obtain ⟨c0, cf, hcf⟩ := hE2span ⟨j.val - m2, by omega⟩ a_star ha_star
        rw [Finset.empty_union] at hcf
        let cj : (Fin N ⊕ Fin m1) → ZMod p := fun y => match y with | Sum.inl x => cf x | Sum.inr _ => c0
        refine ⟨cj, ?_, fun h => by omega⟩
        simp only [B, deg, h1, h2, ↓reduceDIte, ↓reduceIte]
        have hphi1_eq : ∑ y ∈ insert (Sum.inr ⟨j.val - m2, by omega⟩)
            ((E2 ⟨j.val - m2, by omega⟩).image Sum.inl),
            cj y • phi1 p (Sum.elim S (fun _ => 0) y) = phi1 p (S a_star) := by
          rw [Finset.sum_insert (by simp), Finset.sum_image (fun _ _ _ _ h => Sum.inl.inj h)]
          simpa [cj] using hcf
        exact block_sub_single_mem_pow2 p _ cj (Sum.elim S (fun _ => 0)) (S a_star)
          (phi1_eq_implies_degLt3_2 p _ cj _ _ hphi1_eq)
      · refine ⟨fun _ => 1, ?_, fun _ => by simp [B, h1, h2]⟩
        simp only [B, deg, h1, h2, ↓reduceDIte, ↓reduceIte, Finset.sum_singleton, one_smul,
          Sum.elim_inl, sub_self]
        exact Submodule.zero_mem _
  choose c hc_η hc_last using hcoeffs
  have hEmem : elemSymm p (fun j => ∑ y ∈ B j, c j y •
      AddMonoidAlgebra.single (Sum.elim S (fun _ => 0) y) (1 : ZMod p)) - 1 ∈
      (augIdeal p p 3) ^ (3 * p - m1) :=
    elemSymm_p_sub_one_mem (r := 3) (D := 3 * p - m1) (S a_star) _ deg hc_η
      (hc_last ⟨2 * p - 2, by have := (Fact.out : p.Prime).two_le; omega⟩ rfl)
      (fun C hC hnot => deg_sum_ge_three_mul_sub p m2 m1 (Fact.out : p.Prime).two_le hm (by omega) C hC hnot)
  exact ep_finish_contradiction S hno hm1 hd P_blk P_c hPdisj hPmem B c hBdisj hBPdisj hEmem

/-- **Branch 2 (Direct product `J^{3p-2} = 0`)**: `tot ≤ p + r` pairwise disjoint blocks with
total ideal degree `≥ 3*p - 2` contradict `hno`. -/
lemma direct_product_contradiction {N p r tot : ℕ} [Fact p.Prime]
    (S : Fin N → Fin 3 → ZMod p) (hno : ¬ HasBoundedZeroSum (p + r) S) (htot : tot ≤ p + r)
    (AllBlk : Fin tot → Finset (Fin N)) (AllC : Fin tot → Fin N → ZMod p)
    (hAlldisj : Pairwise (fun i j => Disjoint (AllBlk i) (AllBlk j)))
    (hQmem : ∏ j : Fin tot, (1 - ∑ x ∈ AllBlk j, AllC j x • AddMonoidAlgebra.single (S x) (1 : ZMod p)) ∈
      (augIdeal p p 3) ^ (3 * p - 2)) :
    False := by
  let H_all : Fin tot → AddMonoidAlgebra (ZMod p) (Fin 3 → ZMod p) := fun j =>
    ∑ x ∈ AllBlk j, AllC j x • AddMonoidAlgebra.single (S x) (1 : ZMod p)
  have hQ0 : (∏ j : Fin tot, (1 - H_all j)) = 0 := by
    rw [augIdeal_cube_pow_eq_bot p] at hQmem
    exact Ideal.mem_bot.mp hQmem
  have hexp : ∏ j : Fin tot, (1 - H_all j) = ∑ A ∈ (Finset.univ : Finset (Fin tot)).powerset,
      ((-1 : ZMod p) ^ A.card) • ∏ j ∈ A, H_all j := by
    rw [prod_one_sub_eq_sum_powerset]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [Algebra.smul_def, map_pow, map_neg, map_one]
  have hcoeff0 : (∏ j : Fin tot, (1 - H_all j)).coeff 0 = 1 := by
    rw [hexp, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    rw [Finset.sum_eq_single (∅ : Finset (Fin tot))]
    · simp [AddMonoidAlgebra.one_def]
    · intro A _ hAne
      by_contra hnz
      rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul] at hnz
      obtain ⟨I, hIcard, _, hIsum⟩ :=
        exists_subset_of_prod_coeff_ne_zero AllBlk AllC S A hAlldisj 0 (right_ne_zero_of_mul hnz)
      have hIne : I.Nonempty := Finset.card_pos.mp (hIcard.symm ▸ Finset.card_pos.mpr
        (Finset.nonempty_iff_ne_empty.mpr hAne))
      have hIle : I.card ≤ p + r := by
        have : A.card ≤ tot := (Finset.card_le_univ A).trans (by simp)
        omega
      exact hno ⟨I, hIne, hIle, hIsum⟩
    · intro h; exact absurd (Finset.mem_powerset.mpr (Finset.empty_subset _)) h
  rw [hQ0, AddMonoidAlgebra.coeff_zero] at hcoeff0
  exact zero_ne_one hcoeff0

/-- **Branch 3 (Case B: Steinitz Exchange + Two-Pack)**: given `k < k₀` `Φ₂(0)`-blocks `B_k`
with remainder `R` (`dim Φ₂(R) ≤ 9`), perform Steinitz exchange and Two-Pack to reach contradiction. -/
lemma steinitz_branch_caseB {N p r d m1 m2 k : ℕ} [Fact p.Prime]
    (S : Fin N → Fin 3 → ZMod p) (hno : ¬ HasBoundedZeroSum (p + r) S)
    (hS0 : ∀ x : Fin N, S x ≠ 0)
    (hm : m2 + m1 = 2 * p - 2) (hm1_pos : 1 ≤ m1) (hk_m1 : k + m1 ≤ p - 1) (hk_m2 : k ≤ m2)
    (hd : 3 * p - 2 ≤ d + (3 * p - m1))
    (P_blk : Fin r → Finset (Fin N)) (P_c : Fin r → Fin N → ZMod p)
    (hPdisj : Pairwise (fun i j => Disjoint (P_blk i) (P_blk j)))
    (hPmem : ∏ i : Fin r, (1 - ∑ x ∈ P_blk i, P_c i x • AddMonoidAlgebra.single (S x) (1 : ZMod p)) ∈
      (augIdeal p p 3) ^ d)
    (S' R : Finset (Fin N)) (hPS'disj : ∀ t, Disjoint (P_blk t) S') (hRS' : R ⊆ S')
    (B_k : Fin k → Finset (Fin N)) (lam_k : Fin k → Fin N → ZMod p)
    (hBkS' : ∀ j, B_k j ⊆ S') (hBkR : ∀ j, Disjoint (B_k j) R)
    (hBkdisj : Pairwise (fun i j => Disjoint (B_k i) (B_k j)))
    (hBklam : ∀ j, ∑ x ∈ B_k j, lam_k j x • phi2 p (S x) = phi2 p 0)
    (hBkspan : ∀ j, ∀ u ∈ R, ∃ c : Fin N → ZMod p, ∑ x ∈ B_k j, c x • phi2 p (S x) = phi2 p (S u))
    (hD9 : Module.finrank (ZMod p) (Submodule.span (ZMod p) (Set.range (fun x : R => phi2 p (S x.val)))) ≤ 9)
    (hR_enough : 9 * (m2 - k) + 3 * m1 - min (2 * m1) (k - ((p - 1) / 3 - m1)) + 1 ≤ R.card) :
    False := by
  let U_supp : Fin k → Finset (Fin N) := fun j => (B_k j).filter (fun x => lam_k j x ≠ 0)
  have hU3 : ∀ j, 3 ≤ (U_supp j).card := fun j =>
    phi2_zero_support_ge_three p (B_k j) (lam_k j) S (fun x _ => hS0 x) (hBklam j)
  have hUdisj : Pairwise (fun j₁ j₂ => Disjoint (U_supp j₁) (U_supp j₂)) := fun j₁ j₂ hne =>
    (hBkdisj hne).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hline : ∀ d : Fin 3 → ZMod p, d ≠ 0 →
      ((Finset.univ : Finset (Fin N)).filter (fun a => projDir (S a) = d)).card ≤ p - 1 := by
    intro d0 hd0
    have h := card_on_line_lt_prime p S Finset.univ
      (fun I _ hIne hIle hsum => hno ⟨I, hIne, by omega, hsum⟩) d0 hd0
    have heq : Finset.univ.filter (fun a : Fin N => projDir (S a) = d0) =
        Finset.univ.filter (fun a : Fin N => S a ≠ 0 ∧ projDir (S a) = d0) := by
      ext a; simp [hS0 a]
    rw [heq]; exact h
  obtain ⟨x_sw, P_bkt, hx_sw_mem, hPbkt_sub, hPbkt_disj, hPbkt_le2, hPbkt_dir, hPbkt_sum⟩ :=
    two_pack_buckets p k m1 hm1_pos S Finset.univ (fun a _ => hS0 a) hline
      U_supp (fun _ => Finset.subset_univ _) hUdisj hU3
  obtain ⟨B_rem, R₁, hBremR, hR₁R, hBremR₁, hBremdisj, hR₁card, hBremspan⟩ :=
    peel_many_subspace_bases (m2 - k) 9 R (fun x => phi2 p (S x)) hD9
  have hP_disj_R₁ : ∀ t, Disjoint (P_bkt t) R₁ := by
    intro t; rw [Finset.disjoint_left]
    intro a haP haR₁
    rcases Finset.mem_image.mp (hPbkt_sub t haP) with ⟨j, _, rfl⟩
    exact Finset.disjoint_left.mp (hBkR j) (Finset.mem_filter.mp (hx_sw_mem j)).1 (hR₁R haR₁)
  obtain ⟨E_bkt, R₂, hEbktR₁, hR₂R₁, hEbktR₂, hEbktdisj, hR₂card, hEbktspan⟩ :=
    peel_many_zero_seeded_phi1 m1 S P_bkt R₁ hP_disj_R₁ (fun _ u _ => hS0 u) hPbkt_le2 hPbkt_dir
  have hR₂ne : R₂.Nonempty := by
    have hsum_rem : ∑ t : Fin m1, (3 - (P_bkt t).card) = 3 * m1 - ∑ t : Fin m1, (P_bkt t).card := by
      have hadd : (∑ t : Fin m1, (3 - (P_bkt t).card)) + (∑ t : Fin m1, (P_bkt t).card) = 3 * m1 := by
        rw [← Finset.sum_add_distrib]
        have h3 : ∀ t : Fin m1, (3 - (P_bkt t).card) + (P_bkt t).card = 3 :=
          fun t => by have := hPbkt_le2 t; omega
        rw [Finset.sum_congr rfl fun t _ => h3 t, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, smul_eq_mul, mul_comm]
      omega
    rw [hsum_rem] at hR₂card
    exact Finset.card_pos.mp (by omega)
  obtain ⟨a_star, ha_star⟩ := hR₂ne
  let B_fin : Fin (2 * p - 1) → Finset (Fin N ⊕ Fin (k + m1)) := fun j =>
    if h1 : j.val < k then
      insert (Sum.inr ⟨j.val, by omega⟩) (((B_k ⟨j.val, h1⟩).erase (x_sw ⟨j.val, h1⟩)).image Sum.inl)
    else if h2 : j.val < m2 then
      (B_rem ⟨j.val - k, by omega⟩).image Sum.inl
    else if h3 : j.val < m2 + m1 then
      insert (Sum.inr ⟨k + (j.val - m2), by omega⟩)
        ((P_bkt ⟨j.val - m2, by omega⟩ ∪ E_bkt ⟨j.val - m2, by omega⟩).image Sum.inl)
    else {Sum.inl a_star}
  have hx_sw_in_Bk : ∀ j : Fin k, x_sw j ∈ B_k j := fun j => (Finset.mem_filter.mp (hx_sw_mem j)).1
  have hBfin_disj : Pairwise (fun j₁ j₂ => Disjoint (B_fin j₁) (B_fin j₂)) := by
    intro j₁ j₂ hne
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    cases y with
    | inr t =>
      have htag : ∀ j : Fin (2 * p - 1), Sum.inr t ∈ B_fin j →
          (j.val < k ∧ t.val = j.val) ∨ (m2 ≤ j.val ∧ j.val < m2 + m1 ∧ t.val = k + (j.val - m2)) := by
        intro j hj; dsimp only [B_fin] at hj; split_ifs at hj with h1 h2 h3
        · rcases Finset.mem_insert.mp hj with hEq | hj'
          · left; exact ⟨h1, congrArg Fin.val (Sum.inr.inj hEq)⟩
          · rcases Finset.mem_image.mp hj' with ⟨_, _, h0⟩; exact absurd h0 Sum.inl_ne_inr
        · rcases Finset.mem_image.mp hj with ⟨_, _, h0⟩; exact absurd h0 Sum.inl_ne_inr
        · rcases Finset.mem_insert.mp hj with hEq | hj'
          · right; exact ⟨by omega, h3, congrArg Fin.val (Sum.inr.inj hEq)⟩
          · rcases Finset.mem_image.mp hj' with ⟨_, _, h0⟩; exact absurd h0 Sum.inl_ne_inr
        · rw [Finset.mem_singleton] at hj; exact absurd hj.symm Sum.inl_ne_inr
      rcases htag j₁ hy1 with ⟨h1, ht1⟩ | ⟨h1a, h1b, ht1⟩ <;>
      rcases htag j₂ hy2 with ⟨h2, ht2⟩ | ⟨h2a, h2b, ht2⟩
      · exact hne (Fin.ext (by omega))
      · omega
      · omega
      · exact hne (Fin.ext (by omega))
    | inl x =>
      have hloc : ∀ j : Fin (2 * p - 1), Sum.inl x ∈ B_fin j →
          (∃ h1 : j.val < k, x ∈ (B_k ⟨j.val, h1⟩).erase (x_sw ⟨j.val, h1⟩)) ∨
          (∃ h1 : ¬ j.val < k, ∃ h2 : j.val < m2, x ∈ B_rem ⟨j.val - k, by omega⟩) ∨
          (∃ h2 : ¬ j.val < m2, ∃ h3 : j.val < m2 + m1,
            x ∈ P_bkt ⟨j.val - m2, by omega⟩ ∨ x ∈ E_bkt ⟨j.val - m2, by omega⟩) ∨
          (j.val = 2 * p - 2 ∧ x = a_star) := by
        intro j hj; dsimp only [B_fin] at hj; split_ifs at hj with h1 h2 h3
        · rcases Finset.mem_insert.mp hj with h0 | hj'
          · exact absurd h0 Sum.inl_ne_inr
          · rcases Finset.mem_image.mp hj' with ⟨a, ha, hEq⟩; cases hEq; exact Or.inl ⟨h1, ha⟩
        · rcases Finset.mem_image.mp hj with ⟨a, ha, hEq⟩; cases hEq; exact Or.inr (Or.inl ⟨h1, h2, ha⟩)
        · rcases Finset.mem_insert.mp hj with h0 | hj'
          · exact absurd h0 Sum.inl_ne_inr
          · rcases Finset.mem_image.mp hj' with ⟨a, ha, hEq⟩; cases hEq
            exact Or.inr (Or.inr (Or.inl ⟨h2, h3, Finset.mem_union.mp ha⟩))
        · rw [Finset.mem_singleton] at hj; cases hj
          exact Or.inr (Or.inr (Or.inr ⟨by have := j.isLt; omega, rfl⟩))
      have hP_is_xsw : ∀ t, x ∈ P_bkt t → ∃ j₀ : Fin k, x = x_sw j₀ := fun t hx => by
        rcases Finset.mem_image.mp (hPbkt_sub t hx) with ⟨j₀, _, hEq⟩; exact ⟨j₀, hEq.symm⟩
      have hnot_Bk_and_R : ∀ (j : Fin k), x ∈ B_k j → x ∈ R → False :=
        fun j hx1 hx2 => Finset.disjoint_left.mp (hBkR j) hx1 hx2
      have hnot_xsw_in_erase : ∀ (j₀ j : Fin k), x = x_sw j₀ → x ∈ (B_k j).erase (x_sw j) → False := by
        intro j₀ j rfl hmem
        rw [Finset.mem_erase] at hmem
        by_cases hj : j₀ = j
        · subst hj; exact hmem.1 rfl
        · exact Finset.disjoint_left.mp (hBkdisj hj) (hx_sw_in_Bk j₀) hmem.2
      rcases hloc j₁ hy1 with ⟨h1, hx1⟩ | ⟨_, h2, hx1⟩ | ⟨_, h3, hx1 | hx1⟩ | ⟨h1, rfl⟩ <;>
      rcases hloc j₂ hy2 with ⟨h1', hx2⟩ | ⟨_, h2', hx2⟩ | ⟨_, h3', hx2 | hx2⟩ | ⟨h2', hx2⟩
      · exact Finset.disjoint_left.mp (hBkdisj (fun h => hne (Fin.ext (by simpa using congrArg Fin.val h))))
          (Finset.mem_of_mem_erase hx1) (Finset.mem_of_mem_erase hx2)
      · exact hnot_Bk_and_R _ (Finset.mem_of_mem_erase hx1) (hBremR _ hx2)
      · rcases hP_is_xsw _ hx2 with ⟨j₀, hEq⟩; exact hnot_xsw_in_erase j₀ _ hEq hx1
      · exact hnot_Bk_and_R _ (Finset.mem_of_mem_erase hx1) (hR₁R (hEbktR₁ _ hx2))
      · subst hx2; exact hnot_Bk_and_R _ (Finset.mem_of_mem_erase hx1) (hR₁R (hR₂R₁ ha_star))
      · exact hnot_Bk_and_R _ (Finset.mem_of_mem_erase hx2) (hBremR _ hx1)
      · exact Finset.disjoint_left.mp (hBremdisj (fun h => hne (Fin.ext (by
          have := congrArg Fin.val h; dsimp at this; omega)))) hx1 hx2
      · rcases hP_is_xsw _ hx2 with ⟨j₀, hEq⟩
        exact hnot_Bk_and_R j₀ (hEq ▸ hx_sw_in_Bk j₀) (hBremR _ hx1)
      · exact Finset.disjoint_left.mp (hBremR₁ _) hx1 (hEbktR₁ _ hx2)
      · subst hx2; exact Finset.disjoint_left.mp (hBremR₁ _) hx1 (hR₂R₁ ha_star)
      · rcases hP_is_xsw _ hx1 with ⟨j₀, hEq⟩; exact hnot_xsw_in_erase j₀ _ hEq hx2
      · rcases hP_is_xsw _ hx1 with ⟨j₀, hEq⟩
        exact hnot_Bk_and_R j₀ (hEq ▸ hx_sw_in_Bk j₀) (hBremR _ hx2)
      · exact Finset.disjoint_left.mp (hPbkt_disj (fun h => hne (Fin.ext (by
          have := congrArg Fin.val h; dsimp at this; omega)))) hx1 hx2
      · rcases hP_is_xsw _ hx1 with ⟨j₀, hEq⟩
        exact hnot_Bk_and_R j₀ (hEq ▸ hx_sw_in_Bk j₀) (hR₁R (hEbktR₁ _ hx2))
      · subst hx2; rcases hP_is_xsw _ hx1 with ⟨j₀, hEq⟩
        exact hnot_Bk_and_R j₀ (hEq ▸ hx_sw_in_Bk j₀) (hR₁R (hR₂R₁ ha_star))
      · exact hnot_Bk_and_R _ (Finset.mem_of_mem_erase hx2) (hR₁R (hEbktR₁ _ hx1))
      · exact Finset.disjoint_left.mp (hBremR₁ _) hx2 (hEbktR₁ _ hx1)
      · rcases hP_is_xsw _ hx2 with ⟨j₀, hEq⟩
        exact hnot_Bk_and_R j₀ (hEq ▸ hx_sw_in_Bk j₀) (hR₁R (hEbktR₁ _ hx1))
      · exact Finset.disjoint_left.mp (hEbktdisj (fun h => hne (Fin.ext (by
          have := congrArg Fin.val h; dsimp at this; omega)))) hx1 hx2
      · subst hx2; exact Finset.disjoint_left.mp (hEbktR₂ _) hx1 ha_star
      · exact hnot_Bk_and_R _ (Finset.mem_of_mem_erase hx2) (hR₁R (hR₂R₁ ha_star))
      · exact Finset.disjoint_left.mp (hBremR₁ _) hx2 (hR₂R₁ ha_star)
      · rcases hP_is_xsw _ hx2 with ⟨j₀, hEq⟩
        exact hnot_Bk_and_R j₀ (hEq ▸ hx_sw_in_Bk j₀) (hR₁R (hR₂R₁ ha_star))
      · exact Finset.disjoint_left.mp (hEbktR₂ _) hx2 ha_star
      · exact hne (Fin.ext (by omega))
  have hBPfin_disj : ∀ (j : Fin (2 * p - 1)) (t : Fin r) (x : Fin N),
      Sum.inl x ∈ B_fin j → x ∉ P_blk t := by
    intro j t x hx
    have hxS' : x ∈ S' := by
      dsimp only [B_fin] at hx; split_ifs at hx with h1 h2 h3
      · rcases Finset.mem_insert.mp hx with h0 | hx'
        · exact absurd h0 Sum.inl_ne_inr
        · rcases Finset.mem_image.mp hx' with ⟨a, ha, hEq⟩; cases hEq
          exact hBkS' _ (Finset.mem_of_mem_erase ha)
      · rcases Finset.mem_image.mp hx with ⟨a, ha, hEq⟩; cases hEq
        exact hRS' (hBremR _ ha)
      · rcases Finset.mem_insert.mp hx with h0 | hx'
        · exact absurd h0 Sum.inl_ne_inr
        · rcases Finset.mem_image.mp hx' with ⟨a, ha, hEq⟩; cases hEq
          rcases Finset.mem_union.mp ha with haP | haE
          · rcases Finset.mem_image.mp (hPbkt_sub _ haP) with ⟨j₀, _, rfl⟩
            exact hBkS' j₀ (hx_sw_in_Bk j₀)
          · exact hRS' (hR₁R (hEbktR₁ _ haE))
      · rw [Finset.mem_singleton] at hx; cases hx; exact hRS' (hR₁R (hR₂R₁ ha_star))
    exact Finset.disjoint_right.mp (hPS'disj t) hxS'
  let deg : Fin (2 * p - 1) → ℕ := fun j => if j.val < m2 then 3 else if j.val < m2 + m1 then 2 else 0
  have hcoeffs : ∀ j : Fin (2 * p - 1),
      ∃ cj : (Fin N ⊕ Fin (k + m1)) → ZMod p,
        ((∑ y ∈ B_fin j, cj y • AddMonoidAlgebra.single (Sum.elim S (fun _ => 0) y) (1 : ZMod p)) -
          AddMonoidAlgebra.single (S a_star) 1 ∈ (augIdeal p p 3) ^ deg j) ∧
        (j.val = 2 * p - 2 →
          ∑ y ∈ B_fin j, cj y • AddMonoidAlgebra.single (Sum.elim S (fun _ => 0) y) (1 : ZMod p) =
            AddMonoidAlgebra.single (S a_star) 1) := by
    intro j
    by_cases h1 : j.val < k
    · obtain ⟨cf, hcf⟩ := hBkspan ⟨j.val, h1⟩ a_star (hR₁R (hR₂R₁ ha_star))
      have hlam_ne : lam_k ⟨j.val, h1⟩ (x_sw ⟨j.val, h1⟩) ≠ 0 :=
        (Finset.mem_filter.mp (hx_sw_mem ⟨j.val, h1⟩)).2
      obtain ⟨c0, c', hc'⟩ := steinitz_exchange_phi2 S (B_k ⟨j.val, h1⟩) (lam_k ⟨j.val, h1⟩)
        (x_sw ⟨j.val, h1⟩) (hx_sw_in_Bk ⟨j.val, h1⟩) hlam_ne (hBklam ⟨j.val, h1⟩) cf hcf
      let cj : (Fin N ⊕ Fin (k + m1)) → ZMod p := fun y => match y with | Sum.inl x => c' x | Sum.inr _ => c0
      refine ⟨cj, ?_, fun h => by omega⟩
      simp only [B_fin, deg, h1, show j.val < m2 by omega, ↓reduceDIte, ↓reduceIte]
      have hphi2_eq : ∑ y ∈ insert (Sum.inr ⟨j.val, by omega⟩)
          (((B_k ⟨j.val, h1⟩).erase (x_sw ⟨j.val, h1⟩)).image Sum.inl),
          cj y • phi2 p (Sum.elim S (fun _ => 0) y) = phi2 p (S a_star) := by
        rw [Finset.sum_insert (by simp), Finset.sum_image (fun _ _ _ _ h => Sum.inl.inj h)]
        simpa [cj] using hc'
      exact block_sub_single_mem_pow3 p _ cj (Sum.elim S (fun _ => 0)) (S a_star)
        (phi2_eq_implies_degLt3_3 p _ cj _ _ hphi2_eq)
    · by_cases h2 : j.val < m2
      · obtain ⟨cf, hcf⟩ := hBremspan ⟨j.val - k, by omega⟩ a_star (hR₂R₁ ha_star)
        refine ⟨fun y => match y with | Sum.inl x => cf x | Sum.inr _ => 0, ?_, fun h => by omega⟩
        simp only [B_fin, deg, h1, h2, ↓reduceDIte, ↓reduceIte,
          Finset.sum_image (fun _ _ _ _ h => Sum.inl.inj h), Sum.elim_inl]
        exact block_sub_single_mem_pow3 p _ cf S (S a_star) (phi2_eq_implies_degLt3_3 p _ cf S _ hcf)
      · by_cases h3 : j.val < m2 + m1
        · obtain ⟨c0, cf, hcf⟩ := hEbktspan ⟨j.val - m2, by omega⟩ a_star ha_star
          let cj : (Fin N ⊕ Fin (k + m1)) → ZMod p := fun y => match y with | Sum.inl x => cf x | Sum.inr _ => c0
          refine ⟨cj, ?_, fun h => by omega⟩
          simp only [B_fin, deg, h1, h2, h3, ↓reduceDIte, ↓reduceIte]
          have hphi1_eq : ∑ y ∈ insert (Sum.inr ⟨k + (j.val - m2), by omega⟩)
              ((P_bkt ⟨j.val - m2, by omega⟩ ∪ E_bkt ⟨j.val - m2, by omega⟩).image Sum.inl),
              cj y • phi1 p (Sum.elim S (fun _ => 0) y) = phi1 p (S a_star) := by
            rw [Finset.sum_insert (by simp), Finset.sum_image (fun _ _ _ _ h => Sum.inl.inj h)]
            simpa [cj] using hcf
          exact block_sub_single_mem_pow2 p _ cj (Sum.elim S (fun _ => 0)) (S a_star)
            (phi1_eq_implies_degLt3_2 p _ cj _ _ hphi1_eq)
        · refine ⟨fun _ => 1, ?_, fun _ => by simp [B_fin, h1, h2, h3]⟩
          simp only [B_fin, deg, h1, h2, h3, ↓reduceDIte, ↓reduceIte, Finset.sum_singleton,
            one_smul, Sum.elim_inl, sub_self]
          exact Submodule.zero_mem _
  choose c hc_η hc_last using hcoeffs
  have hEmem : elemSymm p (fun j => ∑ y ∈ B_fin j, c j y •
      AddMonoidAlgebra.single (Sum.elim S (fun _ => 0) y) (1 : ZMod p)) - 1 ∈
      (augIdeal p p 3) ^ (3 * p - m1) :=
    elemSymm_p_sub_one_mem (r := 3) (D := 3 * p - m1) (S a_star) _ deg hc_η
      (hc_last ⟨2 * p - 2, by have := (Fact.out : p.Prime).two_le; omega⟩ rfl)
      (fun C hC hnot => deg_sum_ge_three_mul_sub p m2 m1 (Fact.out : p.Prime).two_le hm (by omega) C hC hnot)
  exact ep_finish_contradiction S hno hk_m1 hd P_blk P_c hPdisj hPmem B_fin c hBfin_disj hBPfin_disj hEmem

end SteinitzBranches

/-- Sharpened `Φ₁(0)`-block peeling using Reiher's theorem `s(C_p^2) ≤ 4*p - 3`.
Requires only `4 * p - 3 + 4 * t ≤ U.card` (or `4 * p - 3 + 4 * (t - 1)`). -/
lemma peel_r_zero_blocks_or_zeroSum_reiher {α : Type*} [DecidableEq α] (p : ℕ) [Fact p.Prime]
    (t : ℕ) (U : Finset α) (hU : 4 * p - 3 + 4 * t ≤ U.card) (S : α → (Fin 3 → ZMod p)) :
    (∃ I ⊆ U, I.card = p ∧ ∑ x ∈ I, S x = 0) ∨
    (∃ (C : Fin t → Finset α) (μ : Fin t → α → ZMod p) (U' : Finset α),
      (∀ i, C i ⊆ U) ∧ U' ⊆ U ∧
      (∀ i, Disjoint (C i) U') ∧
      Pairwise (fun i j => Disjoint (C i) (C j)) ∧
      U.card - 4 * t ≤ U'.card ∧
      (∀ i, 1 - ∑ x ∈ C i, μ i x • AddMonoidAlgebra.single (S x) (1 : ZMod p) ∈ (augIdeal p p 3) ^ 2)) := by
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  induction t generalizing U with
  | zero =>
    right
    exact ⟨Fin.elim0, Fin.elim0, U, fun i => i.elim0, Finset.Subset.rfl, fun i => i.elim0,
      fun i => i.elim0, by simp, fun i => i.elim0⟩
  | succ t ih =>
    by_cases hmem : phi1 p 0 ∈ Submodule.span (ZMod p) (Set.range (fun x : U => phi1 p (S x.val)))
    · have hUne : U.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨C₀, μ₀, hC₀U, hC₀le, hC₀J⟩ := peel_one_zero_aff_block p U hUne S hmem
      let U₁ := U \ C₀
      have hU₁card : U.card - 4 ≤ U₁.card := by rw [Finset.card_sdiff_of_subset hC₀U]; omega
      rcases ih U₁ (by omega) with ⟨I, hIU₁, hIcard, hIsum⟩ | ⟨C, μ, U', hCU₁, hU'U₁, hCU', hCdisj, hU'card, hCJ⟩
      · left; exact ⟨I, hIU₁.trans Finset.sdiff_subset, hIcard, hIsum⟩
      · right
        refine ⟨Fin.cons C₀ C, Fin.cons μ₀ μ, U', ?_, hU'U₁.trans Finset.sdiff_subset, ?_, ?_, ?_, ?_⟩
        · intro j; refine Fin.cases hC₀U (fun i => (hCU₁ i).trans Finset.sdiff_subset) j
        · intro j; refine Fin.cases (Finset.disjoint_sdiff.mono_right hU'U₁) hCU' j
        · intro i j
          refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j <;> intro hij
          · exact absurd rfl hij
          · simp only [Fin.cons_zero, Fin.cons_succ]; exact Finset.disjoint_sdiff.mono_right (hCU₁ j')
          · simp only [Fin.cons_zero, Fin.cons_succ]; exact (Finset.disjoint_sdiff.mono_right (hCU₁ i')).symm
          · simp only [Fin.cons_succ]; exact hCdisj (fun h => hij (congrArg Fin.succ h))
        · omega
        · intro j; refine Fin.cases hC₀J hCJ j
    · -- `phi1 p 0 ∉ span (phi1 '' U)`: dual functional gives affine plane `{x | ∑ w_j x_j = 1}`!
      left
      set W := Submodule.span (ZMod p) (Set.range (fun x : U => phi1 p (S x.val)))
      obtain ⟨f, hf0, hfWbot⟩ := W.exists_dual_map_eq_bot_of_notMem hmem inferInstance
      have hfW : ∀ v ∈ W, f v = 0 := fun v hv => by
        have hm : f v ∈ W.map f := Submodule.mem_map.mpr ⟨v, hv, rfl⟩
        rw [hfWbot, Submodule.mem_bot] at hm; exact hm
      let c0 : ZMod p := f (Pi.single 0 1)
      let w : Fin 3 → ZMod p := fun j => f (Pi.single j.succ 1)
      have hf_eval : ∀ x : Fin 3 → ZMod p, f (phi1 p x) = c0 + ∑ j : Fin 3, w j * x j := by
        intro x
        have hdecomp : phi1 p x = (1 : ZMod p) • Pi.single 0 1 +
            ∑ j : Fin 3, x j • Pi.single j.succ 1 := by
          ext k; refine Fin.cases ?_ (fun j => ?_) k
          · simp [phi1, coeff3_zero_zero_zero, Finset.sum_apply]
          · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply,
              Pi.single_apply, Fin.succ_ne_zero, ↓reduceIte, mul_zero, zero_add, Fin.succ_inj]
            fin_cases j <;> simp [phi1, coeff3_unit_0, coeff3_unit_1, coeff3_unit_2]
        rw [hdecomp, map_add, map_smul, map_sum, one_smul]
        congr 1
        refine Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul, mul_comm]
      have hc0_ne : c0 ≠ 0 := by
        have h0 := hf_eval 0
        simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero] at h0
        rwa [← h0]
      have hplane : ∀ u ∈ U, ∑ j : Fin 3, w j * S u j = -c0 := by
        intro u hu
        have hfu : f (phi1 p (S u)) = 0 := hfW _ (Submodule.subset_span ⟨⟨u, hu⟩, rfl⟩)
        rw [hf_eval (S u)] at hfu
        exact eq_neg_of_add_eq_zero_right hfu
      have hw_ne : w ≠ 0 := by
        intro hw0
        have hUne : U.Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨u₀, hu₀⟩ := hUne
        have h1 := hplane u₀ hu₀
        simp only [hw0, Pi.zero_apply, zero_mul, Finset.sum_const_zero] at h1
        exact hc0_ne (neg_eq_zero.mp h1.symm)
      let e : Fin U.card ≃ U := (Fintype.equivFinOfCardEq (Fintype.card_coe U)).symm
      let emb : Fin U.card ↪ α := ⟨fun i => (e i).1, fun i j h => e.injective (Subtype.ext h)⟩
      obtain ⟨J, hJcard, hJsum⟩ :=
        hasExactZeroSum_of_affine_plane p (fun i : Fin U.card => S (e i).1) w hw_ne (-c0)
          (fun i => hplane (e i).1 (e i).2) (by omega)
      refine ⟨J.map emb, ?_, by rw [Finset.card_map, hJcard], by rwa [Finset.sum_map]⟩
      intro x hx
      rcases Finset.mem_map.mp hx with ⟨i, _, rfl⟩
      exact (e i).2

/-- Pure `ℕ` arithmetic helper for `SteinitzTwoPack` Case B remainder lower bound. -/
lemma steinitz_caseB_arith (p r k R_card : ℕ) (hp5 : 5 ≤ p) (hr : 2 * r + 3 ≤ p)
    (hk_lt : k < p - (2 * r + min r (p - 3 - 2 * r) + 2))
    (hR : max (18 * p - 29 - 8 * r) (19 * p - 36 - 17 * r) -
        10 * min r (p - 3 - 2 * r) - 4 * (r - min r (p - 3 - 2 * r)) - 10 * k ≤ R_card) :
    let s := min r (p - 3 - 2 * r)
    let m1 := 2 * r + s + 2
    let m2 := 2 * p - 4 - 2 * r - s
    9 * (m2 - k) + 3 * m1 - min (2 * m1) (k - ((p - 1) / 3 - m1)) + 1 ≤ R_card := by
  dsimp only
  by_cases hreg : r ≤ p - 3 - 2 * r
  · have hs : min r (p - 3 - 2 * r) = r := Nat.min_eq_left hreg
    rw [hs] at hk_lt hR ⊢
    omega
  · have hs : min r (p - 3 - 2 * r) = p - 3 - 2 * r := Nat.min_eq_right (by omega)
    rw [hs] at hk_lt hR ⊢
    omega

section SteinitzMainTheorem

/-- **Eriksson Theorem 3.3 (Unconditional)**:
For every prime `p ≥ 5` and every `r` with `2 * r + 3 ≤ p`:
`sLeConstant (p + r) (Fin 3 → ZMod p) ≤ max (18 * p - 29 - 8 * r) (19 * p - 36 - 17 * r)`. -/
theorem sLeConstant_steinitz_le (p r : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) (hr : 2 * r + 3 ≤ p) :
    sLeConstant (p + r) (Fin 3 → ZMod p) ≤ max (18 * p - 29 - 8 * r) (19 * p - 36 - 17 * r) := by
  apply sLeConstant_le_of_forall
  set N := max (18 * p - 29 - 8 * r) (19 * p - 36 - 17 * r)
  intro S
  by_contra hno
  have hS0 : ∀ x : Fin N, S x ≠ 0 := fun x hx =>
    hno ⟨{x}, Finset.singleton_nonempty x, by simp; omega, by simp [hx]⟩
  set s := min r (p - 3 - 2 * r)
  set m1 := 2 * r + s + 2
  set m2 := 2 * p - 4 - 2 * r - s
  set k0 := p - m1
  obtain ⟨i, hi_le, A, lamA, S₁, _, _, hAS₁, hAdisj, _, hS₁card, hAlam, _, hAstop⟩ :=
    peel_phi2_zero_upto p s (Finset.univ : Finset (Fin N)) S
  have hS₁card' : N - 10 * i ≤ S₁.card := by simpa using hS₁card
  have hS₁_guard : 6 * p - 5 + 4 * (r - i) ≤ S₁.card := by omega
  rcases peel_r_zero_blocks_or_zeroSum p (r - i) S₁ hS₁_guard S with
    ⟨I, _, hIcard, hIsum⟩ | ⟨C, μ, S', hCS₁, hS'S₁, hCS', hCdisj, hS'card, hCJ⟩
  · exact hno ⟨I, Finset.card_pos.mp (by omega), by omega, hIsum⟩
  let P_blk : Fin r → Finset (Fin N) := fun t =>
    if h : t.val < i then A ⟨t.val, h⟩ else C ⟨t.val - i, by omega⟩
  let P_c : Fin r → Fin N → ZMod p := fun t =>
    if h : t.val < i then lamA ⟨t.val, h⟩ else μ ⟨t.val - i, by omega⟩
  have hPdisj : Pairwise (fun t₁ t₂ => Disjoint (P_blk t₁) (P_blk t₂)) := by
    intro t₁ t₂ hne
    by_cases h1 : t₁.val < i <;> by_cases h2 : t₂.val < i
    · simp only [P_blk, h1, h2, ↓reduceDIte]
      exact hAdisj (fun h => hne (Fin.ext (by simpa using congrArg Fin.val h)))
    · simp only [P_blk, h1, h2, ↓reduceDIte]
      exact (hAS₁ ⟨t₁.val, h1⟩).mono_right (hCS₁ ⟨t₂.val - i, by omega⟩)
    · simp only [P_blk, h1, h2, ↓reduceDIte]
      exact ((hAS₁ ⟨t₂.val, h2⟩).mono_right (hCS₁ ⟨t₁.val - i, by omega⟩)).symm
    · simp only [P_blk, h1, h2, ↓reduceDIte]
      exact hCdisj (fun h => hne (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)))
  have hPS'disj : ∀ t : Fin r, Disjoint (P_blk t) S' := by
    intro t; by_cases h1 : t.val < i
    · simp only [P_blk, h1, ↓reduceDIte]; exact (hAS₁ ⟨t.val, h1⟩).mono_right hS'S₁
    · simp only [P_blk, h1, ↓reduceDIte]; exact hCS' ⟨t.val - i, by omega⟩
  have hPmem : ∏ t : Fin r,
      (1 - ∑ x ∈ P_blk t, P_c t x • AddMonoidAlgebra.single (S x) (1 : ZMod p)) ∈
      (augIdeal p p 3) ^ (2 * r + i) := by
    let pdeg : Fin r → ℕ := fun t => if t.val < i then 3 else 2
    have hterm : ∀ t ∈ (Finset.univ : Finset (Fin r)),
        1 - ∑ x ∈ P_blk t, P_c t x • AddMonoidAlgebra.single (S x) (1 : ZMod p) ∈
          (augIdeal p p 3) ^ pdeg t := by
      intro t _
      by_cases h1 : t.val < i
      · simp only [P_blk, P_c, pdeg, h1, ↓reduceDIte, ↓reduceIte]
        have hmem := Submodule.neg_mem _ (block_sub_single_mem_pow3 p (A ⟨t.val, h1⟩) (lamA ⟨t.val, h1⟩) S 0
          (phi2_eq_implies_degLt3_3 p _ _ S 0 (hAlam ⟨t.val, h1⟩)))
        simpa [AddMonoidAlgebra.one_def] using hmem
      · simp only [P_blk, P_c, pdeg, h1, ↓reduceDIte, ↓reduceIte]
        exact hCJ ⟨t.val - i, by omega⟩
    have hsum_deg : ∑ t : Fin r, pdeg t = 2 * r + i := by
      have h1 : ∀ t : Fin r, pdeg t = 2 + (if t.val < i then 1 else 0) := fun t => by
        dsimp only [pdeg]; split_ifs <;> omega
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, Finset.sum_boole]
      have hfilt : (Finset.univ.filter (fun t : Fin r => t.val < i)).card = i := by
        have hcr : (Finset.univ.filter (fun t : Fin r => t.val < i)).card = (Finset.range i).card := by
          refine Finset.card_bij (fun t _ => t.val) ?_ ?_ ?_
          · intro t ht; exact Finset.mem_range.mpr (Finset.mem_filter.mp ht).2
          · intro a _ b _ h; exact Fin.ext h
          · intro m hm; exact ⟨⟨m, by rw [Finset.mem_range] at hm; omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩
        rwa [Finset.card_range] at hcr
      simp only [Nat.cast_id, hfilt]; omega
    rw [← hsum_deg]
    exact prod_mem_ideal_pow_deg (augIdeal p p 3) Finset.univ _ pdeg hterm
  by_cases hi_lt : i < s
  · have hnot0 : phi2 p 0 ∉ Submodule.span (ZMod p) (Set.range (fun x : S' => phi2 p (S x.val))) := by
      intro hmem; apply hAstop hi_lt
      have hsub : Submodule.span (ZMod p) (Set.range (fun x : S' => phi2 p (S x.val))) ≤
          Submodule.span (ZMod p) (Set.range (fun x : S₁ => phi2 p (S x.val))) := by
        rw [Submodule.span_le]; rintro v ⟨x, rfl⟩
        exact Submodule.subset_span ⟨⟨x.val, hS'S₁ x.property⟩, rfl⟩
      exact hsub hmem
    have hD9 := finrank_span_le_pred_of_not_mem S' (fun x => phi2 p (S x)) (phi2 p 0) hnot0
    exact steinitz_branch_dim9 S hno (m1 := 2 * r + i + 2) (m2 := 2 * p - 4 - 2 * r - i)
      (by omega) (by omega) (by omega) P_blk P_c hPdisj hPmem S' hPS'disj (by omega) hD9
  · have hi_eq : i = s := by omega
    obtain ⟨k, hk_le, B_k, lam_k, R, hBkS', hRS', hBkR, hBkdisj, _, hRcard, hBklam, hBkspan, hBkstop⟩ :=
      peel_phi2_zero_upto p k0 S' S
    by_cases hk_full : k = k0
    · have hR_guard : 4 * p - 3 + 4 * m1 ≤ R.card := by omega
      rcases peel_r_zero_blocks_or_zeroSum_reiher p m1 R hR_guard S with
        ⟨I, _, hIcard, hIsum⟩ | ⟨E, μE, _, hER, _, _, hEdisj, _, hEJ⟩
      · exact hno ⟨I, Finset.card_pos.mp (by omega), by omega, hIsum⟩
      let tot := r + k0 + m1
      let AllBlk : Fin tot → Finset (Fin N) := fun j =>
        if h1 : j.val < r then P_blk ⟨j.val, h1⟩
        else if h2 : j.val < r + k0 then B_k ⟨j.val - r, by omega⟩
        else E ⟨j.val - r - k0, by omega⟩
      let AllC : Fin tot → Fin N → ZMod p := fun j =>
        if h1 : j.val < r then P_c ⟨j.val, h1⟩
        else if h2 : j.val < r + k0 then lam_k ⟨j.val - r, by omega⟩
        else μE ⟨j.val - r - k0, by omega⟩
      have hAlldisj : Pairwise (fun j₁ j₂ => Disjoint (AllBlk j₁) (AllBlk j₂)) := by
        intro j₁ j₂ hne
        by_cases h1 : j₁.val < r <;> by_cases h2 : j₂.val < r
        · simp only [AllBlk, h1, h2, ↓reduceDIte]
          exact hPdisj (fun h => hne (Fin.ext (by simpa using congrArg Fin.val h)))
        · by_cases h2' : j₂.val < r + k0
          · simp only [AllBlk, h1, h2, h2', ↓reduceDIte]; exact (hPS'disj ⟨j₁.val, h1⟩).mono_right (hBkS' _)
          · simp only [AllBlk, h1, h2, h2', ↓reduceDIte]; exact (hPS'disj ⟨j₁.val, h1⟩).mono_right ((hER _).trans hRS')
        · by_cases h1' : j₁.val < r + k0
          · simp only [AllBlk, h1, h1', h2, ↓reduceDIte]; exact ((hPS'disj ⟨j₂.val, h2⟩).mono_right (hBkS' _)).symm
          · simp only [AllBlk, h1, h1', h2, ↓reduceDIte]; exact ((hPS'disj ⟨j₂.val, h2⟩).mono_right ((hER _).trans hRS')).symm
        · by_cases h1' : j₁.val < r + k0 <;> by_cases h2' : j₂.val < r + k0
          · simp only [AllBlk, h1, h1', h2, h2', ↓reduceDIte]
            exact hBkdisj (fun h => hne (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)))
          · simp only [AllBlk, h1, h1', h2, h2', ↓reduceDIte]; exact (hBkR ⟨j₁.val - r, by omega⟩).mono_right (hER _)
          · simp only [AllBlk, h1, h1', h2, h2', ↓reduceDIte]; exact ((hBkR ⟨j₂.val - r, by omega⟩).mono_right (hER _)).symm
          · simp only [AllBlk, h1, h1', h2, h2', ↓reduceDIte]
            exact hEdisj (fun h => hne (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)))
      let adeg : Fin tot → ℕ := fun j =>
        if j.val < r then (if j.val < i then 3 else 2) else if j.val < r + k0 then 3 else 2
      have hmem_j : ∀ j ∈ (Finset.univ : Finset (Fin tot)),
          1 - ∑ x ∈ AllBlk j, AllC j x • AddMonoidAlgebra.single (S x) (1 : ZMod p) ∈
            (augIdeal p p 3) ^ adeg j := by
        intro j _
        by_cases h1 : j.val < r
        · by_cases h1i : j.val < i
          · simp only [AllBlk, AllC, P_blk, P_c, adeg, h1, h1i, ↓reduceDIte, ↓reduceIte]
            have hm := Submodule.neg_mem _ (block_sub_single_mem_pow3 p (A ⟨j.val, h1i⟩) (lamA ⟨j.val, h1i⟩) S 0
              (phi2_eq_implies_degLt3_3 p _ _ S 0 (hAlam ⟨j.val, h1i⟩)))
            simpa [AddMonoidAlgebra.one_def] using hm
          · simp only [AllBlk, AllC, P_blk, P_c, adeg, h1, h1i, ↓reduceDIte, ↓reduceIte]
            exact hCJ ⟨j.val - i, by omega⟩
        · by_cases h2 : j.val < r + k0
          · simp only [AllBlk, AllC, adeg, h1, h2, ↓reduceDIte, ↓reduceIte]
            have hm := Submodule.neg_mem _ (block_sub_single_mem_pow3 p (B_k ⟨j.val - r, by omega⟩)
              (lam_k ⟨j.val - r, by omega⟩) S 0
              (phi2_eq_implies_degLt3_3 p _ _ S 0 (hBklam ⟨j.val - r, by omega⟩)))
            simpa [AddMonoidAlgebra.one_def] using hm
          · simp only [AllBlk, AllC, adeg, h1, h2, ↓reduceDIte, ↓reduceIte]
            exact hEJ ⟨j.val - r - k0, by omega⟩
      have hsum_deg : 3 * p - 2 ≤ ∑ j : Fin tot, adeg j := by
        have h1 : ∀ j : Fin tot, adeg j =
            2 + (if j.val < i then 1 else 0) + (if r ≤ j.val ∧ j.val < r + k0 then 1 else 0) := by
          intro j; dsimp only [adeg]; split_ifs <;> omega
        simp_rw [h1, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          smul_eq_mul, Finset.sum_boole]
        have hc1 : (Finset.univ.filter (fun j : Fin tot => j.val < i)).card = i := by
          have hcr : (Finset.univ.filter (fun j : Fin tot => j.val < i)).card = (Finset.range i).card := by
            refine Finset.card_bij (fun j _ => j.val) ?_ ?_ ?_
            · intro j hj; exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
            · intro a _ b _ h; exact Fin.ext h
            · intro m hm; exact ⟨⟨m, by rw [Finset.mem_range] at hm; omega⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩
          rwa [Finset.card_range] at hcr
        have hc2 : (Finset.univ.filter (fun j : Fin tot => r ≤ j.val ∧ j.val < r + k0)).card = k0 := by
          have hcr : (Finset.univ.filter (fun j : Fin tot => r ≤ j.val ∧ j.val < r + k0)).card =
              (Finset.Ico r (r + k0)).card := by
            refine Finset.card_bij (fun j _ => j.val) ?_ ?_ ?_
            · intro j hj; exact Finset.mem_Ico.mpr (Finset.mem_filter.mp hj).2
            · intro a _ b _ h; exact Fin.ext h
            · intro m hm; rw [Finset.mem_Ico] at hm
              exact ⟨⟨m, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩, rfl⟩
          rw [Nat.card_Ico] at hcr; omega
        simp only [Nat.cast_id, hc1, hc2]; omega
      have hQmem := Ideal.pow_le_pow_right hsum_deg (prod_mem_ideal_pow_deg (augIdeal p p 3) Finset.univ _ adeg hmem_j)
      exact direct_product_contradiction S hno (by omega) AllBlk AllC hAlldisj hQmem
    · have hk_lt : k < k0 := by omega
      have hD9 := finrank_span_le_pred_of_not_mem R (fun x => phi2 p (S x)) (phi2 p 0) (hBkstop hk_lt)
      have hR_lb : N - 10 * s - 4 * (r - s) - 10 * k ≤ R.card := by
        have ha : N - 10 * s ≤ S₁.card := hi_eq ▸ hS₁card'
        have hb : S₁.card - 4 * (r - s) ≤ S'.card := hi_eq ▸ hS'card
        have hc : S'.card - 10 * k ≤ R.card := hRcard
        generalize S₁.card = c1 at ha hb
        generalize S'.card = c2 at hb hc
        generalize R.card = c3 at hc ⊢
        omega
      have hparams : k < p - (2 * r + min r (p - 3 - 2 * r) + 2) ∧
          m2 + m1 = 2 * p - 2 ∧ 1 ≤ m1 ∧ k + m1 ≤ p - 1 ∧ k ≤ m2 ∧
          3 * p - 2 ≤ 2 * r + i + (3 * p - m1) :=
        (fun (p r s m1 m2 k0 i k : ℕ) (hp5 : 5 ≤ p) (hr : 2 * r + 3 ≤ p)
            (hs : s = min r (p - 3 - 2 * r)) (hm1 : m1 = 2 * r + s + 2)
            (hm2 : m2 = 2 * p - 4 - 2 * r - s) (hk0 : k0 = p - m1)
            (hi : i = s) (hk : k < k0) => by omega)
          p r s m1 m2 k0 i k hp5 hr rfl rfl rfl rfl hi_eq hk_lt
      have hR_enough : 9 * (m2 - k) + 3 * m1 - min (2 * m1) (k - ((p - 1) / 3 - m1)) + 1 ≤ R.card :=
        steinitz_caseB_arith p r k R.card hp5 hr hparams.1 hR_lb
      rcases hparams with ⟨_, h1, h2, h3, h4, h5⟩
      exact steinitz_branch_caseB S hno hS0 h1 h2 h3 h4 h5
        P_blk P_c hPdisj hPmem S' R hPS'disj hRS' B_k lam_k hBkS' hBkR hBkdisj hBklam hBkspan hD9 hR_enough

/-- Concrete Steinitz-exchange interpolation bounds at `p = 11`. -/
theorem sLeConstant_eleven_13_le : sLeConstant 13 (Fin 3 → ZMod 11) ≤ 153 := by
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  have h := sLeConstant_steinitz_le 11 2 (by omega) (by omega)
  norm_num at h; exact h

theorem sLeConstant_eleven_12_le : sLeConstant 12 (Fin 3 → ZMod 11) ≤ 161 := by
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  have h := sLeConstant_steinitz_le 11 1 (by omega) (by omega)
  norm_num at h; exact h

theorem etaConstant_eleven_le_173 : etaConstant 11 (Fin 3 → ZMod 11) ≤ 173 := by
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  have h := sLeConstant_steinitz_le 11 0 (by omega) (by omega)
  norm_num at h; exact h

end SteinitzMainTheorem

end DavenportC53
