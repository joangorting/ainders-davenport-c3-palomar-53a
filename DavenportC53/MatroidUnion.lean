/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.
Edmonds' matroid union rank formula for finite linear matroids, Reserve143
deficiency descent, barycentric quadratic-rank lower bound `l(Y) ≥ 5`,
and the unified `e_p` finishing contradiction (used for both `p = 11` and `p = 7`).
-/
module

public import DavenportC53.ReiherSq
public import DavenportC53.SteinitzTwoPack

@[expose] public section

namespace DavenportC53

/-! ### Part 1: Finite Linear Matroid Rank, Submodularity & Packings -/

section LinearMatroid

variable {K : Type*} [Field K] {α : Type*} {d : ℕ}

/-- Linear matroid rank of a finite subset `X` under `φ : α → (Fin d → K)`. -/
noncomputable def matroidRank (K : Type*) [Field K] {α : Type*} {d : ℕ}
    (φ : α → (Fin d → K)) (X : Finset α) : ℕ :=
  Module.finrank K (Submodule.span K (φ '' (X : Set α)))

lemma matroidRank_mono (φ : α → (Fin d → K)) {X Y : Finset α} (hXY : X ⊆ Y) :
    matroidRank K φ X ≤ matroidRank K φ Y :=
  Submodule.finrank_mono (Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr hXY)))

lemma matroidRank_le_dim (φ : α → (Fin d → K)) (X : Finset α) :
    matroidRank K φ X ≤ d := by
  have h := Submodule.finrank_le (Submodule.span K (φ '' (X : Set α)))
  unfold matroidRank
  simpa [Module.finrank_fin_fun] using h

lemma matroidRank_le_card (φ : α → (Fin d → K)) (X : Finset α) :
    matroidRank K φ X ≤ X.card := by
  classical
  induction X using Finset.induction_on with
  | empty =>
    simp [matroidRank]
  | insert a s ha ih =>
    have hsup : Submodule.span K (φ '' ((insert a s : Finset α) : Set α)) =
        Submodule.span K {φ a} ⊔ Submodule.span K (φ '' (s : Set α)) := by
      rw [Finset.coe_insert, Set.image_insert_eq, Submodule.span_insert, sup_comm]
    have h1 : Module.finrank K ↥(Submodule.span K {φ a}) ≤ 1 := by
      by_cases h0 : φ a = 0
      · rw [h0, Submodule.span_zero_singleton, finrank_bot]; exact Nat.zero_le 1
      · rw [finrank_span_singleton h0]
    have hmod := Submodule.finrank_sup_add_finrank_inf_eq
      (Submodule.span K {φ a}) (Submodule.span K (φ '' (s : Set α)))
    unfold matroidRank at ih ⊢
    rw [hsup, Finset.card_insert_of_notMem ha]
    omega

lemma matroidRank_eq_card_of_linearIndependent (φ : α → (Fin d → K)) {X : Finset α}
    (hli : LinearIndependent K (fun x : X => φ x.val)) :
    matroidRank K φ X = X.card := by
  have h1 := finrank_span_eq_card hli
  have hrange : Set.range (fun x : X => φ x.val) = φ '' (X : Set α) := by
    ext v; simp
  rw [hrange, Fintype.card_coe] at h1
  exact h1

lemma matroidRank_submodular [DecidableEq α] (φ : α → (Fin d → K)) (X Y : Finset α) :
    matroidRank K φ (X ∪ Y) + matroidRank K φ (X ∩ Y) ≤
      matroidRank K φ X + matroidRank K φ Y := by
  let SX := Submodule.span K (φ '' (X : Set α))
  let SY := Submodule.span K (φ '' (Y : Set α))
  have hsup : Submodule.span K (φ '' ((X ∪ Y : Finset α) : Set α)) = SX ⊔ SY := by
    rw [Finset.coe_union, Set.image_union, Submodule.span_union]
  have hinf : Submodule.span K (φ '' ((X ∩ Y : Finset α) : Set α)) ≤ SX ⊓ SY := by
    rw [Finset.coe_inter]
    exact le_inf
      (Submodule.span_mono (Set.image_mono Set.inter_subset_left))
      (Submodule.span_mono (Set.image_mono Set.inter_subset_right))
  have h1 : matroidRank K φ (X ∪ Y) = Module.finrank K ↥(SX ⊔ SY) := by
    unfold matroidRank; rw [hsup]
  have h2 : matroidRank K φ (X ∩ Y) ≤ Module.finrank K ↥(SX ⊓ SY) :=
    Submodule.finrank_mono hinf
  have hmod := Submodule.finrank_sup_add_finrank_inf_eq SX SY
  dsimp only [SX, SY] at h1 h2 hmod
  unfold matroidRank at *
  omega

/-- A disjoint packing of `K_num` independent sets for linear matroids `ψ 0, ..., ψ (K_num - 1)` on `U`. -/
def IsLinearPacking (K : Type*) [Field K] {α : Type*} {d K_num : ℕ}
    (ψ : Fin K_num → α → (Fin d → K)) (U : Finset α) (I : Fin K_num → Finset α) : Prop :=
  (∀ t, I t ⊆ U) ∧
  Pairwise (fun t₁ t₂ => Disjoint (I t₁) (I t₂)) ∧
  (∀ t, LinearIndependent K (fun x : I t => ψ t x.val))

/-- Total cardinality of a packing `I`. -/
def packingSize {α : Type*} {K_num : ℕ} (I : Fin K_num → Finset α) : ℕ :=
  ∑ t : Fin K_num, (I t).card

lemma linearIndependent_subset {φ : α → (Fin d → K)} {A B : Finset α}
    (hAB : A ⊆ B) (hli : LinearIndependent K (fun x : B => φ x.val)) :
    LinearIndependent K (fun x : A => φ x.val) :=
  hli.comp (fun x : A => ⟨x.val, hAB x.property⟩) (fun _ _ h => Subtype.ext (Subtype.mk.inj h))

lemma mem_span_image_iff_exists_sum {φ : α → (Fin d → K)} {S : Finset α} {v : Fin d → K} :
    v ∈ Submodule.span K (φ '' (S : Set α)) ↔ ∃ c : α → K, ∑ z ∈ S, c z • φ z = v := by
  classical
  constructor
  · intro hv
    rw [Finsupp.mem_span_image_iff_linearCombination] at hv
    obtain ⟨f, hfsupp, hflin⟩ := hv
    refine ⟨fun z => f z, ?_⟩
    rw [Finsupp.linearCombination_apply] at hflin
    rw [← hflin, Finsupp.sum]
    symm
    apply Finset.sum_subset
    · intro z hz
      exact Finset.mem_coe.mp (hfsupp (Finset.mem_coe.mpr hz))
    · intro z _ hzn
      have : f z = 0 := Finsupp.notMem_support_iff.mp hzn
      simp [this]
  · rintro ⟨c, rfl⟩
    exact Submodule.sum_mem _ fun z hz =>
      Submodule.smul_mem _ (c z) (Submodule.subset_span ⟨z, Finset.mem_coe.mpr hz, rfl⟩)

lemma linearIndependent_iff_sum_eq_zero [DecidableEq α] {φ : α → (Fin d → K)} {S : Finset α} :
    LinearIndependent K (fun x : S => φ x.val) ↔
      ∀ c : α → K, (∑ z ∈ S, c z • φ z = 0) → ∀ z ∈ S, c z = 0 := by
  rw [Fintype.linearIndependent_iff]
  constructor
  · intro h c hc z hz
    have hsum : ∑ i : S, c i.val • φ i.val = 0 := by
      rw [Finset.sum_coe_sort S (fun z => c z • φ z)]; exact hc
    exact h (fun x : S => c x.val) hsum ⟨z, hz⟩
  · intro h g hg x
    let c : α → K := fun z => if hz : z ∈ S then g ⟨z, hz⟩ else 0
    have hsum : ∑ z ∈ S, c z • φ z = 0 := by
      have hcoe : ∑ z : S, g z • φ z.val = ∑ z ∈ S, c z • φ z := by
        rw [← Finset.sum_coe_sort S (fun z => c z • φ z)]
        apply Finset.sum_congr rfl
        intro y _
        simp [c]
      rw [← hcoe]; exact hg
    have := h c hsum x.val x.property
    simpa [c, x.property] using this

/-- Weak duality for linear matroid union: every packing size is bounded by every cut. -/
lemma packingSize_le_cut [DecidableEq α] {K_num : ℕ} (ψ : Fin K_num → α → (Fin d → K))
    {U X : Finset α} (_hXU : X ⊆ U) {I : Fin K_num → Finset α}
    (hI : IsLinearPacking K ψ U I) :
    packingSize I ≤ (U \ X).card + ∑ t : Fin K_num, matroidRank K (ψ t) X := by
  have hsplit : packingSize I =
      (∑ t : Fin K_num, (I t \ X).card) + ∑ t : Fin K_num, (I t ∩ X).card := by
    unfold packingSize
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro t _
    have h := Finset.card_sdiff_add_card_inter (I t) X
    omega
  have h1 : ∑ t : Fin K_num, (I t \ X).card ≤ (U \ X).card := by
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin K_num)) (fun t => I t \ X) := by
      intro t₁ _ t₂ _ hne
      exact (hI.2.1 hne).mono Finset.sdiff_subset Finset.sdiff_subset
    rw [← Finset.card_biUnion hdisj]
    apply Finset.card_le_card
    intro x hx
    rcases Finset.mem_biUnion.mp hx with ⟨t, _, hxt⟩
    rcases Finset.mem_sdiff.mp hxt with ⟨hxI, hxX⟩
    exact Finset.mem_sdiff.mpr ⟨hI.1 t hxI, hxX⟩
  have h2 : ∑ t : Fin K_num, (I t ∩ X).card ≤ ∑ t : Fin K_num, matroidRank K (ψ t) X := by
    apply Finset.sum_le_sum
    intro t _
    have hli_sub := linearIndependent_subset (Finset.inter_subset_left (s₁ := I t) (s₂ := X)) (hI.2.2 t)
    rw [← matroidRank_eq_card_of_linearIndependent (ψ t) hli_sub]
    exact matroidRank_mono (ψ t) Finset.inter_subset_right
  omega

/-! ### Part 2: Edmonds' Matroid Union Rank Formula (Shortest Augmenting Paths) -/

private lemma not_mem_span_erase_of_coeff_ne_zero [DecidableEq α] {φ : α → (Fin d → K)}
    {I : Finset α} (hli : LinearIndependent K (fun x : I => φ x.val))
    {c : α → K} {v : Fin d → K} (hv : ∑ z ∈ I, c z • φ z = v)
    {y : α} (hy : y ∈ I) (hcy : c y ≠ 0) :
    v ∉ Submodule.span K (φ '' ((I.erase y : Finset α) : Set α)) := by
  intro hmem
  obtain ⟨g, hg⟩ := mem_span_image_iff_exists_sum.mp hmem
  let diff : α → K := fun z => if z = y then c y else c z - g z
  have hsum0 : ∑ z ∈ I, diff z • φ z = 0 := by
    rw [← Finset.add_sum_erase I (fun z => diff z • φ z) hy]
    have h1 : diff y • φ y = c y • φ y := by simp [diff]
    have h2 : ∑ z ∈ I.erase y, diff z • φ z =
        (∑ z ∈ I.erase y, c z • φ z) - ∑ z ∈ I.erase y, g z • φ z := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro z hz
      have hzy : z ≠ y := (Finset.mem_erase.mp hz).1
      simp [diff, hzy, sub_smul]
    rw [h1, h2, hg, ← hv, ← Finset.add_sum_erase I (fun z => c z • φ z) hy]
    abel
  have hdiff_y : diff y = 0 := (linearIndependent_iff_sum_eq_zero.mp hli) diff hsum0 y hy
  simp only [diff, ↓reduceIte] at hdiff_y
  exact hcy hdiff_y

/-- **Edmonds' Matroid Union Rank Formula for Finite Linear Matroids**:
There exists a maximum-size packing `I` on `U` and a tight subset `X ⊆ U` such that
`packingSize I = (U \ X).card + ∑ t, matroidRank K (ψ t) X`. -/
theorem exists_max_packing_and_tight_set [DecidableEq α] {K_num : ℕ}
    (ψ : Fin K_num → α → (Fin d → K)) (U : Finset α) :
    ∃ (I : Fin K_num → Finset α) (X : Finset α),
      IsLinearPacking K ψ U I ∧ X ⊆ U ∧
      packingSize I = (U \ X).card + ∑ t : Fin K_num, matroidRank K (ψ t) X := by
  classical
  -- Step 1: Pick a maximum-size packing I on U
  let allPacks : Finset (Fin K_num → Finset α) :=
    (Fintype.piFinset fun _ : Fin K_num => U.powerset).filter (IsLinearPacking K ψ U)
  have hempty : (fun _ : Fin K_num => (∅ : Finset α)) ∈ allPacks := by
    simp only [allPacks, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_powerset,
      Finset.empty_subset, implies_true, true_and, IsLinearPacking]
    refine ⟨fun _ _ _ => Finset.disjoint_empty_left _, fun t => ?_⟩
    rw [linearIndependent_iff_sum_eq_zero]
    intro _ _ z hz; cases hz
  obtain ⟨I, hI_mem, hI_max⟩ := Finset.exists_max_image allPacks packingSize ⟨_, hempty⟩
  have hI : IsLinearPacking K ψ U I := (Finset.mem_filter.mp hI_mem).2
  have hI_opt : ∀ I', IsLinearPacking K ψ U I' → packingSize I' ≤ packingSize I := by
    intro I' hI'
    apply hI_max I'
    simp only [allPacks, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_powerset]
    exact ⟨fun t => hI'.1 t, hI'⟩
  -- Step 2: Define Used, Free, and directed exchange edges
  let Used : Finset α := Finset.univ.biUnion I
  let Free : Finset α := U \ Used
  let Edge (x y : α) : Prop :=
    x ∈ U ∧ y ∈ U ∧ ∃ t : Fin K_num, y ∈ I t ∧ x ∉ I t ∧
      ψ t x ∉ Submodule.span K (ψ t '' ((I t).erase y : Set α))
  -- Step 3: Show there is NO augmenting path from Free to any (v, tStar) with ψ tStar v ∉ span(I tStar)
  let HasAugPath (m : ℕ) : Prop :=
    ∃ (v : Fin (m + 1) → α) (tStar : Fin K_num),
      v 0 ∈ Free ∧
      (∀ k : Fin m, Edge (v k.castSucc) (v k.succ)) ∧
      ψ tStar (v (Fin.last m)) ∉ Submodule.span K (ψ tStar '' (I tStar : Set α))
  have hno_aug : ∀ m, ¬ HasAugPath m := by
    intro m₀ hm₀
    let m := Nat.find (⟨m₀, hm₀⟩ : ∃ m, HasAugPath m)
    have hm_spec : HasAugPath m := Nat.find_spec (⟨m₀, hm₀⟩ : ∃ m, HasAugPath m)
    have hm_min : ∀ m' < m, ¬ HasAugPath m' := fun m' hlt => Nat.find_min (⟨m₀, hm₀⟩ : ∃ m, HasAugPath m) hlt
    obtain ⟨v, tStar, hv0_free, hedges, hlast_not_span⟩ := hm_spec
    have hv_in_U : ∀ i : Fin (m + 1), v i ∈ U := by
      intro i
      rcases i.eq_zero_or_eq_succ with rfl | ⟨k, rfl⟩
      · exact (Finset.mem_sdiff.mp hv0_free).1
      · exact (hedges k).2.1
    -- Minimality 1: Every v (k.succ) is in Used (and hence in a unique I (t_k))
    have hv_used : ∀ k : Fin m, v k.succ ∈ Used := by
      intro k
      by_contra hnu
      have hfree_k : v k.succ ∈ Free := Finset.mem_sdiff.mpr ⟨hv_in_U k.succ, hnu⟩
      let m' := m - (k.val + 1)
      have hm'_lt : m' < m := by omega
      apply hm_min m' hm'_lt
      refine ⟨fun j => v ⟨k.val + 1 + j.val, by omega⟩, tStar, ?_, ?_, ?_⟩
      · have h0 : (⟨k.val + 1 + (0 : Fin (m' + 1)).val, by omega⟩ : Fin (m + 1)) = k.succ := by
          ext; simp
        dsimp only; rw [h0]; exact hfree_k
      · intro j
        have h1 : (⟨k.val + 1 + j.castSucc.val, by omega⟩ : Fin (m + 1)) =
            (⟨k.val + 1 + j.val, by omega⟩ : Fin m).castSucc := by ext; simp
        have h2 : (⟨k.val + 1 + j.succ.val, by omega⟩ : Fin (m + 1)) =
            (⟨k.val + 1 + j.val, by omega⟩ : Fin m).succ := by ext; simp [add_assoc]
        dsimp only; rw [h1, h2]; exact hedges ⟨k.val + 1 + j.val, by omega⟩
      · have hlast_eq : (⟨k.val + 1 + (Fin.last m').val, by omega⟩ : Fin (m + 1)) = Fin.last m := by
          ext; simp [m']
        dsimp only; rw [hlast_eq]; exact hlast_not_span
    -- Minimality 2: No forward chord (i.val + 1 < j.val → ¬ Edge (v i) (v j))
    have hno_chord : ∀ i j : Fin (m + 1), i.val + 1 < j.val → ¬ Edge (v i) (v j) := by
      intro i j hij hedge_ij
      let m' := i.val + 1 + (m - j.val)
      have hm'_lt : m' < m := by omega
      apply hm_min m' hm'_lt
      let w : Fin (m' + 1) → α := fun idx =>
        if h : idx.val ≤ i.val then v ⟨idx.val, by omega⟩
        else v ⟨j.val + (idx.val - (i.val + 1)), by omega⟩
      refine ⟨w, tStar, ?_, ?_, ?_⟩
      · simp only [w, Fin.val_zero, Nat.zero_le, ↓reduceDIte]; exact hv0_free
      · intro k
        by_cases hk1 : k.val < i.val
        · have hc : w k.castSucc = v (⟨k.val, by omega⟩ : Fin m).castSucc := by
            simp [w, show k.val ≤ i.val by omega]
          have hs : w k.succ = v (⟨k.val, by omega⟩ : Fin m).succ := by
            simp [w, show k.val + 1 ≤ i.val by omega]
          rw [hc, hs]; exact hedges ⟨k.val, by omega⟩
        · by_cases hk2 : k.val = i.val
          · have hc : w k.castSucc = v i := by
              simp only [w, Fin.val_castSucc, hk2, le_refl, ↓reduceDIte]
            have hs : w k.succ = v j := by
              simp only [w, Fin.val_succ, show ¬ (k.val + 1 ≤ i.val) by omega, ↓reduceDIte]
              congr 1; ext; dsimp; omega
            rw [hc, hs]; exact hedge_ij
          · have hc : w k.castSucc = v (⟨j.val + (k.val - (i.val + 1)), by omega⟩ : Fin m).castSucc := by
              simp only [w, Fin.val_castSucc, show ¬ (k.val ≤ i.val) by omega, ↓reduceDIte]
              rfl
            have hs : w k.succ = v (⟨j.val + (k.val - (i.val + 1)), by omega⟩ : Fin m).succ := by
              simp only [w, Fin.val_succ, show ¬ (k.val + 1 ≤ i.val) by omega, ↓reduceDIte]
              congr 1; ext; simp; omega
            rw [hc, hs]; exact hedges ⟨j.val + (k.val - (i.val + 1)), by omega⟩
      · have hlast_eq : w (Fin.last m') = v (Fin.last m) := by
          simp only [w, Fin.val_last, show ¬ (m' ≤ i.val) by omega, ↓reduceDIte]
          congr 1; ext; simp [m']; omega
        rw [hlast_eq]; exact hlast_not_span
    -- Minimality 3: v is injective!
    have hv_inj : Function.Injective v := by
      intro i j hij
      by_contra hne
      have hlt_or : i.val < j.val ∨ j.val < i.val := Nat.lt_or_gt.mp (Fin.val_ne_of_ne hne)
      wlog hlt : i.val < j.val generalizing i j
      · exact this hij.symm (Ne.symm hne) hlt_or.symm (hlt_or.resolve_left hlt)
      let m' := i.val + (m - j.val)
      have hm'_lt : m' < m := by omega
      apply hm_min m' hm'_lt
      let w : Fin (m' + 1) → α := fun idx =>
        if h : idx.val ≤ i.val then v ⟨idx.val, by omega⟩
        else v ⟨j.val + (idx.val - i.val), by omega⟩
      refine ⟨w, tStar, ?_, ?_, ?_⟩
      · simp only [w, Fin.val_zero, Nat.zero_le, ↓reduceDIte]; exact hv0_free
      · intro k
        by_cases hk1 : k.val < i.val
        · have hc : w k.castSucc = v (⟨k.val, by omega⟩ : Fin m).castSucc := by
            simp [w, show k.val ≤ i.val by omega]
          have hs : w k.succ = v (⟨k.val, by omega⟩ : Fin m).succ := by
            simp [w, show k.val + 1 ≤ i.val by omega]
          rw [hc, hs]; exact hedges ⟨k.val, by omega⟩
        · by_cases hk2 : k.val = i.val
          · have hc : w k.castSucc = v (⟨j.val, by omega⟩ : Fin m).castSucc := by
              simp only [w, Fin.val_castSucc, hk2, le_refl, ↓reduceDIte]
              exact hij
            have hs : w k.succ = v (⟨j.val, by omega⟩ : Fin m).succ := by
              simp only [w, Fin.val_succ, show ¬ (k.val + 1 ≤ i.val) by omega, ↓reduceDIte]
              congr 1; ext; simp; omega
            rw [hc, hs]; exact hedges ⟨j.val, by omega⟩
          · have hc : w k.castSucc = v (⟨j.val + (k.val - i.val), by omega⟩ : Fin m).castSucc := by
              simp only [w, Fin.val_castSucc, show ¬ (k.val ≤ i.val) by omega, ↓reduceDIte]
              rfl
            have hs : w k.succ = v (⟨j.val + (k.val - i.val), by omega⟩ : Fin m).succ := by
              simp only [w, Fin.val_succ, show ¬ (k.val + 1 ≤ i.val) by omega, ↓reduceDIte]
              congr 1; ext; simp; omega
            rw [hc, hs]; exact hedges ⟨j.val + (k.val - i.val), by omega⟩
      · have hlast_eq : w (Fin.last m') = v (Fin.last m) := by
          by_cases hjm : j.val = m
          · have hm'i : m' = i.val := by omega
            simp only [w, Fin.val_last, hm'i, le_refl, ↓reduceDIte]
            have h1 : (⟨i.val, by omega⟩ : Fin (m + 1)) = i := Fin.ext rfl
            have h2 : j = Fin.last m := Fin.ext hjm
            rw [h1, hij, h2]
          · simp only [w, Fin.val_last, show ¬ (m' ≤ i.val) by omega, ↓reduceDIte]
            congr 1; ext; simp [m']; omega
        rw [hlast_eq]; exact hlast_not_span
    -- Minimality 4: No early free target for tStar (i.val < m → ψ tStar (v i) ∈ span(I tStar))
    have hno_early : ∀ i : Fin (m + 1), i.val < m →
        ψ tStar (v i) ∈ Submodule.span K (ψ tStar '' (I tStar : Set α)) := by
      intro i hi
      by_contra hns
      apply hm_min i.val hi
      refine ⟨fun j => v ⟨j.val, by omega⟩, tStar, ?_, ?_, ?_⟩
      · exact hv0_free
      · intro k
        have h1 : (⟨k.castSucc.val, by omega⟩ : Fin (m + 1)) = (⟨k.val, by omega⟩ : Fin m).castSucc := rfl
        have h2 : (⟨k.succ.val, by omega⟩ : Fin (m + 1)) = (⟨k.val, by omega⟩ : Fin m).succ := rfl
        dsimp only; rw [h1, h2]; exact hedges ⟨k.val, by omega⟩
      · dsimp only; have hlast_eq : (⟨(Fin.last i.val).val, by omega⟩ : Fin (m + 1)) = i := Fin.ext rfl; rw [hlast_eq]; exact hns
    -- Construct augmented packing I' with packingSize I' = packingSize I + 1!
    let K_t (t : Fin K_num) : Finset (Fin m) := Finset.univ.filter fun k : Fin m => v k.succ ∈ I t
    let Rem (t : Fin K_num) : Finset α := (K_t t).image (fun k => v k.succ)
    let AddBase (t : Fin K_num) : Finset α := (K_t t).image (fun k => v k.castSucc)
    let Add (t : Fin K_num) : Finset α :=
      if t = tStar then insert (v (Fin.last m)) (AddBase t) else AddBase t
    let I' (t : Fin K_num) : Finset α := (I t \ Rem t) ∪ Add t
    -- Helper: unique owner of v k.succ
    have howner : ∀ (k : Fin m) (t : Fin K_num), v k.succ ∈ I t →
        v k.castSucc ∉ I t ∧
        ψ t (v k.castSucc) ∉ Submodule.span K (ψ t '' ((I t).erase (v k.succ) : Set α)) := by
      intro k t hkt
      rcases (hedges k).2.2 with ⟨t', hkt', hnot, hns⟩
      have htt' : t = t' := by
        by_contra hne
        exact Finset.disjoint_left.mp (hI.2.1 hne) hkt hkt'
      subst htt'
      exact ⟨hnot, hns⟩
    have hlast_not_ItStar : v (Fin.last m) ∉ I tStar := fun hmem =>
      hlast_not_span (Submodule.subset_span ⟨v (Fin.last m), Finset.mem_coe.mpr hmem, rfl⟩)
    -- Verify I' is a valid linear packing on U
    have hI'_sub : ∀ t, I' t ⊆ U := by
      intro t z hz
      rcases Finset.mem_union.mp hz with h1 | h2
      · exact hI.1 t (Finset.mem_sdiff.mp h1).1
      · simp only [Add] at h2
        split_ifs at h2 with ht
        · rcases Finset.mem_insert.mp h2 with rfl | h2'
          · exact hv_in_U _
          · rcases Finset.mem_image.mp h2' with ⟨k, _, rfl⟩; exact hv_in_U _
        · rcases Finset.mem_image.mp h2 with ⟨k, _, rfl⟩; exact hv_in_U _
    have hI'_disj : Pairwise (fun t₁ t₂ => Disjoint (I' t₁) (I' t₂)) := by
      intro t₁ t₂ hne
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      have hmem_add : ∀ {t : Fin K_num}, z ∈ Add t →
          (t = tStar ∧ z = v (Fin.last m)) ∨ ∃ k : Fin m, v k.succ ∈ I t ∧ z = v k.castSucc := by
        intro t hzt
        simp only [Add] at hzt
        split_ifs at hzt with ht
        · rcases Finset.mem_insert.mp hzt with rfl | hb
          · exact Or.inl ⟨ht, rfl⟩
          · rcases Finset.mem_image.mp hb with ⟨k, hk, rfl⟩
            exact Or.inr ⟨k, (Finset.mem_filter.mp hk).2, rfl⟩
        · rcases Finset.mem_image.mp hzt with ⟨k, hk, rfl⟩
          exact Or.inr ⟨k, (Finset.mem_filter.mp hk).2, rfl⟩
      rcases Finset.mem_union.mp hz1 with h1 | h1 <;> rcases Finset.mem_union.mp hz2 with h2 | h2
      · exact Finset.disjoint_left.mp (hI.2.1 hne) (Finset.mem_sdiff.mp h1).1 (Finset.mem_sdiff.mp h2).1
      · rcases Finset.mem_sdiff.mp h1 with ⟨hzI1, hzNR1⟩
        rcases hmem_add h2 with ⟨rfl, rfl⟩ | ⟨k, _, rfl⟩
        · rcases (Fin.last m).eq_zero_or_eq_succ with h0 | ⟨k, hk⟩
          · have : v (Fin.last m) ∈ Free := h0 ▸ hv0_free
            exact (Finset.mem_sdiff.mp this).2 (Finset.mem_biUnion.mpr ⟨t₁, Finset.mem_univ _, hzI1⟩)
          · apply hzNR1
            exact Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [← hk]⟩, congrArg v hk.symm⟩
        · rcases k.castSucc.eq_zero_or_eq_succ with h0 | ⟨k', hk'⟩
          · have : v k.castSucc ∈ Free := h0 ▸ hv0_free
            exact (Finset.mem_sdiff.mp this).2 (Finset.mem_biUnion.mpr ⟨t₁, Finset.mem_univ _, hzI1⟩)
          · apply hzNR1
            exact Finset.mem_image.mpr ⟨k', Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [← hk']⟩, congrArg v hk'.symm⟩
      · rcases Finset.mem_sdiff.mp h2 with ⟨hzI2, hzNR2⟩
        rcases hmem_add h1 with ⟨rfl, rfl⟩ | ⟨k, _, rfl⟩
        · rcases (Fin.last m).eq_zero_or_eq_succ with h0 | ⟨k, hk⟩
          · have : v (Fin.last m) ∈ Free := h0 ▸ hv0_free
            exact (Finset.mem_sdiff.mp this).2 (Finset.mem_biUnion.mpr ⟨t₂, Finset.mem_univ _, hzI2⟩)
          · apply hzNR2
            exact Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [← hk]⟩, congrArg v hk.symm⟩
        · rcases k.castSucc.eq_zero_or_eq_succ with h0 | ⟨k', hk'⟩
          · have : v k.castSucc ∈ Free := h0 ▸ hv0_free
            exact (Finset.mem_sdiff.mp this).2 (Finset.mem_biUnion.mpr ⟨t₂, Finset.mem_univ _, hzI2⟩)
          · apply hzNR2
            exact Finset.mem_image.mpr ⟨k', Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [← hk']⟩, congrArg v hk'.symm⟩
      · rcases hmem_add h1 with ⟨rfl, rfl⟩ | ⟨k₁, hk₁, rfl⟩ <;>
          rcases hmem_add h2 with ⟨rfl, heq⟩ | ⟨k₂, hk₂, heq⟩
        · exact hne rfl
        · have : Fin.last m = k₂.castSucc := hv_inj heq
          have := congrArg Fin.val this; simp at this; omega
        · have : k₁.castSucc = Fin.last m := hv_inj heq
          have := congrArg Fin.val this; simp at this; omega
        · have hkk : k₁ = k₂ := Fin.ext (by
            have := congrArg Fin.val (hv_inj heq); simpa using this)
          subst hkk
          exact Finset.disjoint_left.mp (hI.2.1 hne) hk₁ hk₂
    -- Triangular linear independence proof for EVERY I' t!
    have hI'_li : ∀ t, LinearIndependent K (fun x : I' t => ψ t x.val) := by
      intro t
      rw [linearIndependent_iff_sum_eq_zero]
      intro c hcsum
      -- Step A: If t = tStar, show c (v (Fin.last m)) = 0
      have hlast0 : t = tStar → c (v (Fin.last m)) = 0 := by
        intro ht
        subst ht
        by_contra hcne
        have hmem_vlast : v (Fin.last m) ∈ I' t := by
          apply Finset.mem_union_right
          simp [Add]
        have hspan : ψ t (v (Fin.last m)) ∈ Submodule.span K (ψ t '' (I t : Set α)) := by
          have h1 : c (v (Fin.last m)) • ψ t (v (Fin.last m)) =
              - ∑ z ∈ (I' t).erase (v (Fin.last m)), c z • ψ t z := by
            rw [← Finset.add_sum_erase (I' t) (fun z => c z • ψ t z) hmem_vlast] at hcsum
            exact eq_neg_of_add_eq_zero_left hcsum
          have h2 : ψ t (v (Fin.last m)) =
              (c (v (Fin.last m)))⁻¹ • (- ∑ z ∈ (I' t).erase (v (Fin.last m)), c z • ψ t z) := by
            rw [← h1, smul_smul, inv_mul_cancel₀ hcne, one_smul]
          rw [h2]
          apply Submodule.smul_mem
          apply Submodule.neg_mem
          apply Submodule.sum_mem
          intro z hz
          apply Submodule.smul_mem
          have hzne : z ≠ v (Fin.last m) := (Finset.mem_erase.mp hz).1
          have hzI' : z ∈ I' t := (Finset.mem_erase.mp hz).2
          rcases Finset.mem_union.mp hzI' with h1' | h2'
          · exact Submodule.subset_span ⟨z, Finset.mem_coe.mpr (Finset.mem_sdiff.mp h1').1, rfl⟩
          · simp only [Add, ↓reduceIte, Finset.mem_insert, hzne, false_or] at h2'
            rcases Finset.mem_image.mp h2' with ⟨k, _, rfl⟩
            exact hno_early k.castSucc k.isLt
        exact hlast_not_span hspan
      -- Step B: Show c (v k.castSucc) = 0 for all k ∈ K_t t (by maximal k contradiction!)
      have hadd0 : ∀ k ∈ K_t t, c (v k.castSucc) = 0 := by
        by_contra hnot
        push Not at hnot
        let Bad : Finset (Fin m) := (K_t t).filter fun k => c (v k.castSucc) ≠ 0
        have hBad_ne : Bad.Nonempty := by
          obtain ⟨k, hk, hck⟩ := hnot
          exact ⟨k, Finset.mem_filter.mpr ⟨hk, hck⟩⟩
        obtain ⟨kmax, hkmax_mem, hkmax_max⟩ := Finset.exists_max_image Bad Fin.val hBad_ne
        have hkmax_Kt : kmax ∈ K_t t := (Finset.mem_filter.mp hkmax_mem).1
        have hkmax_ne0 : c (v kmax.castSucc) ≠ 0 := (Finset.mem_filter.mp hkmax_mem).2
        have hkmax_It : v kmax.succ ∈ I t := (Finset.mem_filter.mp hkmax_Kt).2
        have hkmax_in_I' : v kmax.castSucc ∈ I' t := by
          apply Finset.mem_union_right
          simp only [Add]
          split_ifs
          · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hkmax_Kt)
          · exact Finset.mem_image_of_mem _ hkmax_Kt
        have hspan_erase :
            ψ t (v kmax.castSucc) ∈ Submodule.span K (ψ t '' ((I t).erase (v kmax.succ) : Set α)) := by
          have h1 : c (v kmax.castSucc) • ψ t (v kmax.castSucc) =
              - ∑ z ∈ (I' t).erase (v kmax.castSucc), c z • ψ t z := by
            rw [← Finset.add_sum_erase (I' t) (fun z => c z • ψ t z) hkmax_in_I'] at hcsum
            exact eq_neg_of_add_eq_zero_left hcsum
          have h2 : ψ t (v kmax.castSucc) =
              (c (v kmax.castSucc))⁻¹ • (- ∑ z ∈ (I' t).erase (v kmax.castSucc), c z • ψ t z) := by
            rw [← h1, smul_smul, inv_mul_cancel₀ hkmax_ne0, one_smul]
          rw [h2]
          apply Submodule.smul_mem
          apply Submodule.neg_mem
          apply Submodule.sum_mem
          intro z hz
          by_cases hcz : c z = 0
          · simp [hcz]
          apply Submodule.smul_mem
          have hzne : z ≠ v kmax.castSucc := (Finset.mem_erase.mp hz).1
          have hzI' : z ∈ I' t := (Finset.mem_erase.mp hz).2
          rcases Finset.mem_union.mp hzI' with h1' | h2'
          · rcases Finset.mem_sdiff.mp h1' with ⟨hzIt, hzNR⟩
            have hzne_succ : z ≠ v kmax.succ := fun h =>
              hzNR (h ▸ Finset.mem_image_of_mem (fun k : Fin m => v k.succ) hkmax_Kt)
            exact Submodule.subset_span ⟨z, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hzne_succ, hzIt⟩), rfl⟩
          · -- z ∈ Add t and c z ≠ 0, so z ≠ v (Fin.last m), hence z = v j.castSucc for j ∈ K_t t
            have hzBase : z ∈ AddBase t := by
              simp only [Add] at h2'
              split_ifs at h2' with ht
              · rcases Finset.mem_insert.mp h2' with rfl | hb
                · exact absurd (hlast0 ht) hcz
                · exact hb
              · exact h2'
            rcases Finset.mem_image.mp hzBase with ⟨j, hjKt, rfl⟩
            have hjBad : j ∈ Bad := Finset.mem_filter.mpr ⟨hjKt, hcz⟩
            have hjle : j.val ≤ kmax.val := hkmax_max j hjBad
            have hjne : j ≠ kmax := fun h => hzne (by rw [h])
            have hjlt : j.val < kmax.val := lt_of_le_of_ne hjle (Fin.val_ne_of_ne hjne)
            -- Either v j.castSucc ∈ I t (hence in (I t).erase (v kmax.succ)), or ¬ Edge (v j.castSucc) (v kmax.succ)!
            by_cases hj_in_It : v j.castSucc ∈ I t
            · have hne_succ : v j.castSucc ≠ v kmax.succ := fun h => by
                have := congrArg Fin.val (hv_inj h); simp at this; omega
              exact Submodule.subset_span
                ⟨v j.castSucc, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hne_succ, hj_in_It⟩), rfl⟩
            · have hnc : ¬ Edge (v j.castSucc) (v kmax.succ) :=
                hno_chord j.castSucc kmax.succ (by simp; omega)
              by_contra hns
              exact hnc ⟨hv_in_U _, hv_in_U _, t, hkmax_It, hj_in_It, hns⟩
        exact (howner kmax t hkmax_It).2 hspan_erase
      -- Step C: Remaining terms in I t \ Rem t vanish by linear independence of I t!
      have hrem_sum0 : ∑ z ∈ I t \ Rem t, c z • ψ t z = 0 := by
        have hsplit_sum : ∑ z ∈ I' t, c z • ψ t z =
            (∑ z ∈ I t \ Rem t, c z • ψ t z) + ∑ z ∈ Add t \ (I t \ Rem t), c z • ψ t z := by
          rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_self_eq_union]
        have hadd_zero : ∑ z ∈ Add t \ (I t \ Rem t), c z • ψ t z = 0 := by
          apply Finset.sum_eq_zero
          intro z hz
          have hzA : z ∈ Add t := (Finset.mem_sdiff.mp hz).1
          simp only [Add] at hzA
          split_ifs at hzA with ht
          · rcases Finset.mem_insert.mp hzA with rfl | hb
            · simp [hlast0 ht]
            · rcases Finset.mem_image.mp hb with ⟨k, hk, rfl⟩; simp [hadd0 k hk]
          · rcases Finset.mem_image.mp hzA with ⟨k, hk, rfl⟩; simp [hadd0 k hk]
        rw [hsplit_sum, hadd_zero, add_zero] at hcsum
        exact hcsum
      have hbase0 : ∀ z ∈ I t \ Rem t, c z = 0 :=
        (linearIndependent_iff_sum_eq_zero.mp (linearIndependent_subset Finset.sdiff_subset (hI.2.2 t)))
          c hrem_sum0
      intro z hz
      rcases Finset.mem_union.mp hz with h1 | h2
      · exact hbase0 z h1
      · simp only [Add] at h2
        split_ifs at h2 with ht
        · rcases Finset.mem_insert.mp h2 with rfl | hb
          · exact hlast0 ht
          · rcases Finset.mem_image.mp hb with ⟨k, hk, rfl⟩; exact hadd0 k hk
        · rcases Finset.mem_image.mp h2 with ⟨k, hk, rfl⟩; exact hadd0 k hk
    -- Compute packingSize I' = packingSize I + 1!
    have hcard_I' : ∀ t, (I' t).card = (I t).card + if t = tStar then 1 else 0 := by
      intro t
      have hRem_sub : Rem t ⊆ I t := by
        intro z hz; rcases Finset.mem_image.mp hz with ⟨k, hk, rfl⟩
        exact (Finset.mem_filter.mp hk).2
      have hdisj_RA : Disjoint (I t \ Rem t) (Add t) := by
        rw [Finset.disjoint_left]
        intro z hz1 hz2
        have hzIt : z ∈ I t := (Finset.mem_sdiff.mp hz1).1
        simp only [Add] at hz2
        split_ifs at hz2 with ht
        · rcases Finset.mem_insert.mp hz2 with rfl | hb
          · exact hlast_not_ItStar (ht ▸ hzIt)
          · rcases Finset.mem_image.mp hb with ⟨k, hk, rfl⟩
            exact (howner k t (Finset.mem_filter.mp hk).2).1 hzIt
        · rcases Finset.mem_image.mp hz2 with ⟨k, hk, rfl⟩
          exact (howner k t (Finset.mem_filter.mp hk).2).1 hzIt
      have hRem_card : (Rem t).card = (K_t t).card :=
        Finset.card_image_of_injective _ (fun a b h => Fin.ext (by
          have := congrArg Fin.val (hv_inj h); simpa using this))
      have hAddBase_card : (AddBase t).card = (K_t t).card :=
        Finset.card_image_of_injective _ (fun a b h => Fin.ext (by
          have := congrArg Fin.val (hv_inj h); simpa using this))
      have hlast_not_AddBase : v (Fin.last m) ∉ AddBase t := by
        intro hmem; rcases Finset.mem_image.mp hmem with ⟨k, _, heq⟩
        have := congrArg Fin.val (hv_inj heq); simp at this; omega
      have hAdd_card : (Add t).card = (K_t t).card + if t = tStar then 1 else 0 := by
        simp only [Add]
        split_ifs
        · rw [Finset.card_insert_of_notMem hlast_not_AddBase, hAddBase_card]
        · rw [hAddBase_card, add_zero]
      have hsdiff := Finset.card_sdiff_add_card_eq_card hRem_sub
      rw [Finset.card_union_of_disjoint hdisj_RA, hAdd_card]
      omega
    have hpack_gt : packingSize I' = packingSize I + 1 := by
      unfold packingSize
      simp only [hcard_I', Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hle := hI_opt I' ⟨hI'_sub, hI'_disj, hI'_li⟩
    omega
  -- Step 4: Define X = Reachable from Free under Edge!
  let X : Finset α := U.filter fun u =>
    ∃ (m : ℕ) (v : Fin (m + 1) → α),
      v 0 ∈ Free ∧ (∀ k : Fin m, Edge (v k.castSucc) (v k.succ)) ∧ v (Fin.last m) = u
  have hXU : X ⊆ U := Finset.filter_subset _ _
  have hFree_sub_X : Free ⊆ X := by
    intro u hu
    refine Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hu).1, 0, fun _ => u, hu, fun k => k.elim0, rfl⟩
  have hX_closed : ∀ {x y : α}, x ∈ X → Edge x y → y ∈ X := by
    intro x y hx hxy
    rcases (Finset.mem_filter.mp hx).2 with ⟨m, v, hv0, hedges, hlast⟩
    let w : Fin (m + 2) → α := fun idx =>
      if h : idx.val ≤ m then v ⟨idx.val, by omega⟩ else y
    refine Finset.mem_filter.mpr ⟨hxy.2.1, m + 1, w, ?_, ?_, ?_⟩
    · simp only [w, Fin.val_zero, Nat.zero_le, ↓reduceDIte]; exact hv0
    · intro k
      by_cases hk : k.val < m
      · have h1 : w k.castSucc = v (⟨k.val, hk⟩ : Fin m).castSucc := by
          simp [w, show k.val ≤ m by omega]
        have h2 : w k.succ = v (⟨k.val, hk⟩ : Fin m).succ := by
          simp [w, show k.val + 1 ≤ m by omega]
        rw [h1, h2]; exact hedges ⟨k.val, hk⟩
      · have hkm : k.val = m := by omega
        have h1 : w k.castSucc = v (Fin.last m) := by
          simp only [w, Fin.val_castSucc, hkm, le_refl, ↓reduceDIte]; rfl
        have h2 : w k.succ = y := by
          simp only [w, Fin.val_succ, show ¬ (k.val + 1 ≤ m) by omega, ↓reduceDIte]
        rw [h1, h2, hlast]; exact hxy
    · simp only [w, Fin.val_last, show ¬ (m + 1 ≤ m) by omega, ↓reduceDIte]
  -- For every t and every x ∈ X, ψ t x ∈ span(ψ t '' (I t ∩ X))!
  have hspan_X : ∀ (t : Fin K_num) (x : α), x ∈ X →
      ψ t x ∈ Submodule.span K (ψ t '' ((I t ∩ X : Finset α) : Set α)) := by
    intro t x hx
    have hx_in_span : ψ t x ∈ Submodule.span K (ψ t '' (I t : Set α)) := by
      by_contra hns
      rcases (Finset.mem_filter.mp hx).2 with ⟨m, v, hv0, hedges, hlast⟩
      exact hno_aug m ⟨v, t, hv0, hedges, hlast.symm ▸ hns⟩
    by_cases hxIt : x ∈ I t
    · exact Submodule.subset_span ⟨x, Finset.mem_coe.mpr (Finset.mem_inter.mpr ⟨hxIt, hx⟩), rfl⟩
    · obtain ⟨c, hc⟩ := mem_span_image_iff_exists_sum.mp hx_in_span
      rw [← hc]
      apply Submodule.sum_mem
      intro y hyIt
      by_cases hcy : c y = 0
      · simp [hcy]
      · have hns_y : ψ t x ∉ Submodule.span K (ψ t '' ((I t).erase y : Set α)) :=
          not_mem_span_erase_of_coeff_ne_zero (hI.2.2 t) hc hyIt hcy
        have hyX : y ∈ X := hX_closed hx ⟨hXU hx, hI.1 t hyIt, t, hyIt, hxIt, hns_y⟩
        exact Submodule.smul_mem _ (c y)
          (Submodule.subset_span ⟨y, Finset.mem_coe.mpr (Finset.mem_inter.mpr ⟨hyIt, hyX⟩), rfl⟩)
  -- Therefore matroidRank K (ψ t) X ≤ (I t ∩ X).card AND (U \ X).card = ∑ t, (I t \ X).card!
  have hrk_le : ∀ t : Fin K_num, matroidRank K (ψ t) X ≤ (I t ∩ X).card := by
    intro t
    have hsub_span : Submodule.span K (ψ t '' (X : Set α)) ≤
        Submodule.span K (ψ t '' ((I t ∩ X : Finset α) : Set α)) := by
      rw [Submodule.span_le]
      rintro _ ⟨x, hx, rfl⟩
      exact hspan_X t x (Finset.mem_coe.mp hx)
    have h1 := Submodule.finrank_mono hsub_span
    have h2 : Module.finrank K (Submodule.span K (ψ t '' ((I t ∩ X : Finset α) : Set α))) =
        (I t ∩ X).card :=
      matroidRank_eq_card_of_linearIndependent (ψ t)
        (linearIndependent_subset Finset.inter_subset_left (hI.2.2 t))
    unfold matroidRank; omega
  have hUX_eq : (U \ X).card = ∑ t : Fin K_num, (I t \ X).card := by
    have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin K_num)) (fun t => I t \ X) := by
      intro t₁ _ t₂ _ hne
      exact (hI.2.1 hne).mono Finset.sdiff_subset Finset.sdiff_subset
    rw [← Finset.card_biUnion hdisj]
    congr 1
    ext u
    simp only [Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨huU, huNX⟩
      have huUsed : u ∈ Used := by
        by_contra hnu
        exact huNX (hFree_sub_X (Finset.mem_sdiff.mpr ⟨huU, hnu⟩))
      rcases Finset.mem_biUnion.mp huUsed with ⟨t, _, hut⟩
      exact ⟨t, hut, huNX⟩
    · rintro ⟨t, hut, huNX⟩
      exact ⟨hI.1 t hut, huNX⟩
  have hle := packingSize_le_cut ψ hXU hI
  have hge : (U \ X).card + ∑ t : Fin K_num, matroidRank K (ψ t) X ≤ packingSize I := by
    rw [hUX_eq]
    have hsum_le : ∑ t : Fin K_num, matroidRank K (ψ t) X ≤ ∑ t : Fin K_num, (I t ∩ X).card :=
      Finset.sum_le_sum fun t _ => hrk_le t
    have hsplit : packingSize I =
        (∑ t : Fin K_num, (I t \ X).card) + ∑ t : Fin K_num, (I t ∩ X).card := by
      unfold packingSize
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro t _
      have h := Finset.card_sdiff_add_card_inter (I t) X
      omega
    omega
  exact ⟨I, X, hI, hXU, le_antisymm hle hge⟩

end LinearMatroid

/-! ### Part 3: `Reserve143` Mixed Linear/Quadratic Deficiency Descent -/

section ReserveDescent

variable {p : ℕ} [Fact p.Prime] {α : Type*}

/-- Embed `Fin 3 → ZMod p` into `Fin 10 → ZMod p` by zero-padding (preserving linear independence and rank). -/
def embed3To10 (p : ℕ) (v : Fin 3 → ZMod p) : Fin 10 → ZMod p :=
  fun i => if h : i.val < 3 then v ⟨i.val, h⟩ else 0

lemma embed3To10_linearIndependent_iff [DecidableEq α] (S : α → (Fin 3 → ZMod p)) (X : Finset α) :
    LinearIndependent (ZMod p) (fun x : X => embed3To10 p (S x.val)) ↔
      LinearIndependent (ZMod p) (fun x : X => S x.val) := by
  rw [linearIndependent_iff_sum_eq_zero (φ := fun x => embed3To10 p (S x)), linearIndependent_iff_sum_eq_zero (φ := S)]
  constructor
  · intro h c hc
    apply h c
    funext i
    rw [Finset.sum_apply, Pi.zero_apply]
    by_cases hi : i.val < 3
    · have h0 := congrFun hc ⟨i.val, hi⟩
      rw [Finset.sum_apply, Pi.zero_apply] at h0
      simpa [embed3To10, hi] using h0
    · simp [embed3To10, hi]
  · intro h c hc
    apply h c
    funext j
    have h0 := congrFun hc ⟨j.val, by omega⟩
    rw [Finset.sum_apply, Pi.zero_apply] at h0
    rw [Finset.sum_apply, Pi.zero_apply]
    simpa [embed3To10, j.isLt] using h0

lemma embed3To10_mem_span_iff (S : α → (Fin 3 → ZMod p)) (X : Finset α) (a : Fin 3 → ZMod p) :
    embed3To10 p a ∈ Submodule.span (ZMod p) ((embed3To10 p ∘ S) '' (X : Set α)) ↔
      a ∈ Submodule.span (ZMod p) (S '' (X : Set α)) := by
  rw [mem_span_image_iff_exists_sum, mem_span_image_iff_exists_sum]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c, ?_⟩
    funext j
    have h0 := congrFun hc ⟨j.val, by omega⟩
    rw [Finset.sum_apply] at h0 ⊢
    simpa [embed3To10, j.isLt] using h0
  · rintro ⟨c, hc⟩
    refine ⟨c, ?_⟩
    funext i
    rw [Finset.sum_apply]
    by_cases hi : i.val < 3
    · have h0 := congrFun hc ⟨i.val, hi⟩
      rw [Finset.sum_apply] at h0
      simpa [embed3To10, hi] using h0
    · simp [embed3To10, hi]

/-- Linear rank `h(X) = rk(S '' X) ≤ 3`. -/
noncomputable def hRank (p : ℕ) [Fact p.Prime] (S : α → (Fin 3 → ZMod p)) (X : Finset α) : ℕ :=
  matroidRank (ZMod p) S X

/-- Quadratic rank `l(X) = rk(Φ₂(S '' X)) ≤ 10`. -/
noncomputable def lRank (p : ℕ) [Fact p.Prime] (S : α → (Fin 3 → ZMod p)) (X : Finset α) : ℕ :=
  matroidRank (ZMod p) (fun x => phi2 p (S x)) X

lemma matroidRank_embed3To10 (S : α → (Fin 3 → ZMod p)) (X : Finset α) :
    matroidRank (ZMod p) (fun x => embed3To10 p (S x)) X = hRank p S X := by
  let f : (Fin 3 → ZMod p) →ₗ[ZMod p] (Fin 10 → ZMod p) :=
    { toFun := embed3To10 p
      map_add' := fun u v => by funext i; dsimp [embed3To10]; split_ifs <;> simp
      map_smul' := fun c u => by funext i; dsimp [embed3To10]; split_ifs <;> simp }
  have hfinj : Function.Injective f := by
    intro u v huv; funext j
    have h0 := congrFun huv ⟨j.val, by omega⟩
    simpa [f, embed3To10, j.isLt] using h0
  have himg : (fun x => embed3To10 p (S x)) '' (X : Set α) = f '' (S '' (X : Set α)) := by
    ext w; simp [f]
  unfold matroidRank hRank
  rw [himg, ← Submodule.map_span]
  exact (Submodule.equivMapOfInjective f hfinj _).finrank_eq.symm

lemma hRank_le_lRank (S : α → (Fin 3 → ZMod p)) (X : Finset α) :
    hRank p S X ≤ lRank p S X := by
  -- Projection (phi2 p x) ↦ ![phi2 p x 1, phi2 p x 2, phi2 p x 3] = S x!
  let π : (Fin 10 → ZMod p) →ₗ[ZMod p] (Fin 3 → ZMod p) :=
    { toFun := fun w => ![w 1, w 2, w 3]
      map_add' := fun u v => by funext i; fin_cases i <;> simp
      map_smul' := fun c u => by funext i; fin_cases i <;> simp }
  have hπ_phi2 : ∀ v : Fin 3 → ZMod p, π (phi2 p v) = v := by
    intro v; funext i; fin_cases i
    · simpa [π, phi2] using coeff3_unit_0 v
    · simpa [π, phi2] using coeff3_unit_1 v
    · simpa [π, phi2] using coeff3_unit_2 v
  have himg : S '' (X : Set α) = π '' ((fun x => phi2 p (S x)) '' (X : Set α)) := by
    ext w; simp [hπ_phi2]
  unfold hRank lRank matroidRank
  rw [himg, ← Submodule.map_span]
  exact Submodule.finrank_map_le π _

/-- Integer deficiency `f(X) = |X| - M * h(X) - L * l(X)`. -/
noncomputable def deficiency (p M L : ℕ) [Fact p.Prime]
    (S : α → (Fin 3 → ZMod p)) (X : Finset α) : ℤ :=
  (X.card : ℤ) - (M : ℤ) * (hRank p S X : ℤ) - (L : ℤ) * (lRank p S X : ℤ)

lemma deficiency_supermodular [DecidableEq α] (M L : ℕ) (S : α → (Fin 3 → ZMod p)) (X Y : Finset α) :
    deficiency p M L S (X ∪ Y) + deficiency p M L S (X ∩ Y) ≥
      deficiency p M L S X + deficiency p M L S Y := by
  have hcard : (X ∪ Y).card + (X ∩ Y).card = X.card + Y.card := Finset.card_union_add_card_inter X Y
  have hh := matroidRank_submodular (K := ZMod p) S X Y
  have hl := matroidRank_submodular (K := ZMod p) (fun x => phi2 p (S x)) X Y
  unfold deficiency hRank lRank at *
  have hM : (0 : ℤ) ≤ M := Int.natCast_nonneg M
  have hL : (0 : ℤ) ≤ L := Int.natCast_nonneg L
  nlinarith

/-- Combined `M + L` matroid map on `Fin 10 → ZMod p`. -/
def mixedPsi (p M L : ℕ) [Fact p.Prime] (S : α → (Fin 3 → ZMod p)) :
    Fin (M + L) → α → (Fin 10 → ZMod p) :=
  fun t x => if t.val < M then embed3To10 p (S x) else phi2 p (S x)

lemma sum_matroidRank_mixedPsi (M L : ℕ) (S : α → (Fin 3 → ZMod p)) (X : Finset α) :
    ∑ t : Fin (M + L), matroidRank (ZMod p) (mixedPsi p M L S t) X =
      M * hRank p S X + L * lRank p S X := by
  rw [Fin.sum_univ_add]
  have h1 : ∑ i : Fin M, matroidRank (ZMod p) (mixedPsi p M L S (Fin.castAdd L i)) X =
      M * hRank p S X := by
    have heq : ∀ i : Fin M,
        matroidRank (ZMod p) (mixedPsi p M L S (Fin.castAdd L i)) X = hRank p S X := by
      intro i
      have hpsi : mixedPsi p M L S (Fin.castAdd L i) = fun x => embed3To10 p (S x) := by
        ext x; simp [mixedPsi, i.isLt]
      rw [hpsi, matroidRank_embed3To10]
    simp [heq]
  have h2 : ∑ j : Fin L, matroidRank (ZMod p) (mixedPsi p M L S (Fin.natAdd M j)) X =
      L * lRank p S X := by
    have heq : ∀ j : Fin L,
        matroidRank (ZMod p) (mixedPsi p M L S (Fin.natAdd M j)) X = lRank p S X := by
      intro j
      have hpsi : mixedPsi p M L S (Fin.natAdd M j) = fun x => phi2 p (S x) := by
        ext x; simp [mixedPsi, show ¬ (M + j.val < M) by omega]
      rw [hpsi]; rfl
    simp [heq]
  rw [h1, h2]

/-- Maximum packing size `ρ(U)` for `M` linear + `L` quadratic independent sets on `U`. -/
noncomputable def maxMixedPackingSize [DecidableEq α] (p M L : ℕ) [Fact p.Prime]
    (S : α → (Fin 3 → ZMod p)) (U : Finset α) : ℕ :=
  (exists_max_packing_and_tight_set (K := ZMod p) (mixedPsi p M L S) U).choose |> packingSize

lemma maxMixedPackingSize_eq_sub_max_deficiency [DecidableEq α] (M L : ℕ) (S : α → (Fin 3 → ZMod p)) (U : Finset α) :
    ∃ (I : Fin (M + L) → Finset α) (X : Finset α),
      IsLinearPacking (ZMod p) (mixedPsi p M L S) U I ∧ X ⊆ U ∧
      (packingSize I : ℤ) = (U.card : ℤ) - deficiency p M L S X ∧
      (∀ Y ⊆ U, deficiency p M L S Y ≤ deficiency p M L S X) ∧
      (∀ I', IsLinearPacking (ZMod p) (mixedPsi p M L S) U I' → packingSize I' ≤ packingSize I) := by
  obtain ⟨I, X, hI, hXU, htight⟩ := exists_max_packing_and_tight_set (K := ZMod p) (mixedPsi p M L S) U
  rw [sum_matroidRank_mixedPsi] at htight
  have hUX : (U \ X).card + X.card = U.card := Finset.card_sdiff_add_card_eq_card hXU
  have hpack_eq : (packingSize I : ℤ) = (U.card : ℤ) - deficiency p M L S X := by
    unfold deficiency; omega
  refine ⟨I, X, hI, hXU, hpack_eq, ?_, ?_⟩
  · intro Y hYU
    have hle := packingSize_le_cut (K := ZMod p) (mixedPsi p M L S) hYU hI
    rw [sum_matroidRank_mixedPsi] at hle
    have hUY : (U \ Y).card + Y.card = U.card := Finset.card_sdiff_add_card_eq_card hYU
    unfold deficiency; omega
  · intro I' hI'
    have hle := packingSize_le_cut (K := ZMod p) (mixedPsi p M L S) hXU hI'
    rw [sum_matroidRank_mixedPsi] at hle
    omega

/-- **General Reserve143 Matroid-Union Descent Theorem**:
Given a remainder `R` with quadratic rank `≤ 9`, initial deficiency `≥ F`, linear subspace bounds,
and the geometric guarantee that every heavy high-rank slice `Y ⊆ R` contains `z` equal occurrences,
there exists a reserve `B ⊆ R` of `z` equal occurrences of some `a` together with `M` disjoint linear
sets and `L` disjoint quadratic sets in `R \ B` such that every linear set spans `a` and every
quadratic set spans `Φ₂(a)`. -/
private lemma descent_step_arith {M L z F j yC xC uxC y'C lY lX lUX lY' hY' : ℕ} {Δ : ℤ}
    (hcard : uxC + y'C = yC + xC)
    (hlsub : lUX + lY' ≤ lY + lX)
    (hdefY : (yC : ℤ) - (M : ℤ) * 3 - (L : ℤ) * (lY : ℤ) ≥ (F : ℤ) - (j : ℤ) * ((z : ℤ) - 1))
    (hdefX : (xC : ℤ) - (M : ℤ) * 3 - (L : ℤ) * (lX : ℤ) ≥ Δ - ((z : ℤ) - 1))
    (hdefUX : (uxC : ℤ) - (M : ℤ) * 3 - (L : ℤ) * (lUX : ℤ) ≤ Δ) :
    (y'C : ℤ) - (M : ℤ) * (hY' : ℤ) - (L : ℤ) * (lY' : ℤ) ≥
      (F : ℤ) - ((j + 1 : ℕ) : ℤ) * ((z : ℤ) - 1) + (M : ℤ) * (3 - (hY' : ℤ)) := by
  have h1 : (y'C : ℤ) + (uxC : ℤ) = (yC : ℤ) + (xC : ℤ) := by exact_mod_cast (by omega : y'C + uxC = yC + xC)
  have h2 : (lUX : ℤ) + (lY' : ℤ) ≤ (lY : ℤ) + (lX : ℤ) := by exact_mod_cast hlsub
  have hL0 : (0 : ℤ) ≤ (L : ℤ) := Int.natCast_nonneg L
  have hLmul : (L : ℤ) * ((lUX : ℤ) + (lY' : ℤ)) ≤ (L : ℤ) * ((lY : ℤ) + (lX : ℤ)) :=
    mul_le_mul_of_nonneg_left h2 hL0
  push_cast
  linarith

private lemma descent_drop_contra {M z F j hY' : ℕ} {defY' : ℤ}
    (hz : 1 ≤ z) (hj : j + 1 ≤ 9) (hh : hY' < 3)
    (hdrop : (0 : ℤ) < (F : ℤ) - 9 * ((z : ℤ) - 1) + (M : ℤ))
    (hle0 : defY' ≤ 0)
    (hge : defY' ≥ (F : ℤ) - ((j + 1 : ℕ) : ℤ) * ((z : ℤ) - 1) + (M : ℤ) * (3 - (hY' : ℤ))) :
    False := by
  have hM0 : (0 : ℤ) ≤ (M : ℤ) := Int.natCast_nonneg M
  have hMge : (M : ℤ) ≤ (M : ℤ) * (3 - (hY' : ℤ)) := by
    have : (1 : ℤ) ≤ 3 - (hY' : ℤ) := by omega
    nlinarith
  have hj9 : ((j + 1 : ℕ) : ℤ) * ((z : ℤ) - 1) ≤ 9 * ((z : ℤ) - 1) := by
    have hz0 : (0 : ℤ) ≤ (z : ℤ) - 1 := by omega
    have hj' : ((j + 1 : ℕ) : ℤ) ≤ 9 := by exact_mod_cast hj
    exact mul_le_mul_of_nonneg_right hj' hz0
  linarith

theorem reserve_descent_exists_packing [DecidableEq α] {M L z F : ℕ}
    (S : α → (Fin 3 → ZMod p)) (R : Finset α)
    (hz : 1 ≤ z)
    (hFz : z ≤ F)
    (hlR : lRank p S R ≤ 9)
    (hF : (F : ℤ) ≤ deficiency p M L S R)
    (hlow : ∀ X ⊆ R, hRank p S X < 3 → deficiency p M L S X ≤ 0)
    (hdrop : (0 : ℤ) < (F : ℤ) - 9 * ((z : ℤ) - 1) + (M : ℤ))
    (hgeom : ∀ (Y : Finset α) (j : ℕ), Y ⊆ R → hRank p S Y = 3 →
      j + lRank p S Y ≤ 9 →
      (Y.card : ℤ) ≥ 3 * (M : ℤ) + (L : ℤ) * (lRank p S Y : ℤ) + (F : ℤ) - (j : ℤ) * ((z : ℤ) - 1) →
      ∃ (B : Finset α) (a : Fin 3 → ZMod p), B ⊆ Y ∧ B.card = z ∧ ∀ x ∈ B, S x = a) :
    ∃ (B : Finset α) (a : Fin 3 → ZMod p)
      (I_lin : Fin M → Finset α) (I_quad : Fin L → Finset α),
      B ⊆ R ∧ B.card = z ∧ (∀ x ∈ B, S x = a) ∧
      (∀ m, I_lin m ⊆ R \ B) ∧ (∀ l, I_quad l ⊆ R \ B) ∧
      Pairwise (fun m₁ m₂ => Disjoint (I_lin m₁) (I_lin m₂)) ∧
      Pairwise (fun l₁ l₂ => Disjoint (I_quad l₁) (I_quad l₂)) ∧
      (∀ m l, Disjoint (I_lin m) (I_quad l)) ∧
      (∀ m, a ∈ Submodule.span (ZMod p) (S '' (I_lin m : Set α))) ∧
      (∀ l, phi2 p a ∈ Submodule.span (ZMod p) ((fun x => phi2 p (S x)) '' (I_quad l : Set α))) := by
  obtain ⟨IR, XR, hIR, hXRU, hIR_eq, hXR_max, hIR_opt⟩ :=
    maxMixedPackingSize_eq_sub_max_deficiency (p := p) M L S R
  set Δ : ℤ := deficiency p M L S XR
  have hΔ_ge : (F : ℤ) ≤ Δ := hF.trans (hXR_max R Finset.Subset.rfl)
  -- Helper: if some B ⊆ R of size z (all value a) preserves packing size ρ(R \ B) = ρ(R), we win!
  have hwin : ∀ (B : Finset α) (a : Fin 3 → ZMod p),
      B ⊆ R → B.card = z → (∀ x ∈ B, S x = a) →
      (∀ X ⊆ R \ B, deficiency p M L S X ≤ Δ - (z : ℤ)) →
      ∃ (B : Finset α) (a : Fin 3 → ZMod p)
        (I_lin : Fin M → Finset α) (I_quad : Fin L → Finset α),
        B ⊆ R ∧ B.card = z ∧ (∀ x ∈ B, S x = a) ∧
        (∀ m, I_lin m ⊆ R \ B) ∧ (∀ l, I_quad l ⊆ R \ B) ∧
        Pairwise (fun m₁ m₂ => Disjoint (I_lin m₁) (I_lin m₂)) ∧
        Pairwise (fun l₁ l₂ => Disjoint (I_quad l₁) (I_quad l₂)) ∧
        (∀ m l, Disjoint (I_lin m) (I_quad l)) ∧
        (∀ m, a ∈ Submodule.span (ZMod p) (S '' (I_lin m : Set α))) ∧
        (∀ l, phi2 p a ∈ Submodule.span (ZMod p) ((fun x => phi2 p (S x)) '' (I_quad l : Set α))) := by
    intro B a hBR hBcard hBa hdef_le
    obtain ⟨IB, XB, hIB, hXBU, hIB_eq, _, _⟩ :=
      maxMixedPackingSize_eq_sub_max_deficiency (p := p) M L S (R \ B)
    have hRB_card : (R \ B).card + B.card = R.card := Finset.card_sdiff_add_card_eq_card hBR
    have hIB_ge : packingSize IR ≤ packingSize IB := by
      have h1 := hdef_le XB hXBU
      omega
    -- Every block t of IB must span mixedPsi t b₀ for b₀ ∈ B!
    obtain ⟨b₀, hb₀⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
    have hspan_all : ∀ t : Fin (M + L),
        mixedPsi p M L S t b₀ ∈ Submodule.span (ZMod p) (mixedPsi p M L S t '' (IB t : Set α)) := by
      intro t
      by_contra hns
      -- Insert b₀ into IB t to get a packing on R of size packingSize IB + 1 > packingSize IR!
      let IB' : Fin (M + L) → Finset α := fun s => if s = t then insert b₀ (IB t) else IB s
      have hb₀_not : ∀ s, b₀ ∉ IB s := fun s hmem => (Finset.mem_sdiff.mp (hIB.1 s hmem)).2 hb₀
      have hIB'_pack : IsLinearPacking (ZMod p) (mixedPsi p M L S) R IB' := by
        refine ⟨?_, ?_, ?_⟩
        · intro s; simp only [IB']; split_ifs
          · exact Finset.insert_subset (hBR hb₀) ((hIB.1 t).trans Finset.sdiff_subset)
          · exact (hIB.1 s).trans Finset.sdiff_subset
        · intro s₁ s₂ hne
          by_cases hs1 : s₁ = t <;> by_cases hs2 : s₂ = t
          · exact absurd (hs1.trans hs2.symm) hne
          · simp only [IB', hs1, hs2, ↓reduceIte]
            exact Finset.disjoint_insert_left.mpr ⟨hb₀_not s₂, hIB.2.1 (hs1 ▸ hne)⟩
          · simp only [IB', hs1, hs2, ↓reduceIte]
            exact Finset.disjoint_insert_right.mpr ⟨hb₀_not s₁, hIB.2.1 (hs2 ▸ hne)⟩
          · simp only [IB', hs1, hs2, ↓reduceIte]; exact hIB.2.1 hne
        · intro s
          by_cases hs : s = t
          · subst s
            have hIBt : IB' t = insert b₀ (IB t) := by simp [IB']
            rw [hIBt, linearIndependent_iff_sum_eq_zero]
            intro c hcsum
            have hc0 : c b₀ = 0 := by
              by_contra hne0
              rw [Finset.sum_insert (hb₀_not t)] at hcsum
              have h1 : mixedPsi p M L S t b₀ =
                  (c b₀)⁻¹ • (- ∑ z ∈ IB t, c z • mixedPsi p M L S t z) := by
                have h2 : c b₀ • mixedPsi p M L S t b₀ = - ∑ z ∈ IB t, c z • mixedPsi p M L S t z :=
                  eq_neg_of_add_eq_zero_left hcsum
                rw [← h2, smul_smul, inv_mul_cancel₀ hne0, one_smul]
              apply hns
              rw [h1]
              exact Submodule.smul_mem _ _ (Submodule.neg_mem _ (Submodule.sum_mem _ fun z hz =>
                Submodule.smul_mem _ _ (Submodule.subset_span ⟨z, Finset.mem_coe.mpr hz, rfl⟩)))
            rw [Finset.sum_insert (hb₀_not t), hc0, zero_smul, zero_add] at hcsum
            intro z hz
            rcases Finset.mem_insert.mp hz with rfl | hzI
            · exact hc0
            · exact (linearIndependent_iff_sum_eq_zero.mp (hIB.2.2 t)) c hcsum z hzI
          · have hIBs : IB' s = IB s := by simp [IB', hs]
            rw [hIBs]; exact hIB.2.2 s
      have hsz' : packingSize IB' = packingSize IB + 1 := by
        unfold packingSize
        have h1 : ∀ s : Fin (M + L), (IB' s).card = (IB s).card + if s = t then 1 else 0 := by
          intro s; simp only [IB']; split_ifs with hs
          · subst s; rw [Finset.card_insert_of_notMem (hb₀_not t)]
          · omega
        simp only [h1, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hle := hIR_opt IB' hIB'_pack
      omega
    refine ⟨B, a, fun m => IB (Fin.castAdd L m), fun l => IB (Fin.natAdd M l),
      hBR, hBcard, hBa,
      fun m => hIB.1 _, fun l => hIB.1 _,
      fun m₁ m₂ hne => hIB.2.1 (by intro h; exact hne (Fin.ext (by have := congrArg Fin.val h; simpa using this))),
      fun l₁ l₂ hne => hIB.2.1 (by intro h; exact hne (Fin.ext (by have := congrArg Fin.val h; simpa using this))),
      fun m l => hIB.2.1 (by intro h; have := congrArg Fin.val h; simp at this; omega),
      ?_, ?_⟩
    · intro m
      have hs := hspan_all (Fin.castAdd L m)
      have hpsi : mixedPsi p M L S (Fin.castAdd L m) = fun x => embed3To10 p (S x) := by
        ext x; simp [mixedPsi, m.isLt]
      rw [hpsi] at hs; dsimp only at hs; rw [hBa b₀ hb₀] at hs
      exact (embed3To10_mem_span_iff S (IB (Fin.castAdd L m)) a).mp hs
    · intro l
      have hs := hspan_all (Fin.natAdd M l)
      have hpsi : mixedPsi p M L S (Fin.natAdd M l) = fun x => phi2 p (S x) := by
        ext x; simp [mixedPsi, show ¬ (M + l.val < M) by omega]
      rw [hpsi] at hs; dsimp only at hs; rw [hBa b₀ hb₀] at hs
      exact hs
  -- Suppose for contradiction NO candidate B satisfies the condition of hwin!
  by_contra hno_win
  have hfail : ∀ (B : Finset α) (a : Fin 3 → ZMod p),
      B ⊆ R → B.card = z → (∀ x ∈ B, S x = a) →
      ∃ X ⊆ R \ B, deficiency p M L S X ≥ Δ - ((z : ℤ) - 1) := by
    intro B a hBR hBcard hBa
    by_contra hle
    push Not at hle
    have hle' : ∀ X ⊆ R \ B, deficiency p M L S X ≤ Δ - (z : ℤ) := fun X hX => by
      have := hle X hX; omega
    exact hno_win (hwin B a hBR hBcard hBa hle')
  -- Descent induction on j = 0, 1, ..., 10: produce Y_j ⊆ R with lRank ≤ 9 - j, hRank = 3,
  -- and deficiency Y_j ≥ F - j * (z - 1)!
  have hdescent : ∀ j : ℕ, ∃ Y : Finset α,
      Y ⊆ R ∧ hRank p S Y = 3 ∧ j + lRank p S Y ≤ 9 ∧
      deficiency p M L S Y ≥ (F : ℤ) - (j : ℤ) * ((z : ℤ) - 1) := by
    intro j
    induction j with
    | zero =>
      have hhR : hRank p S R = 3 := by
        have hle3 : hRank p S R ≤ 3 := matroidRank_le_dim S R
        by_contra hne3
        have hlt3 : hRank p S R < 3 := by omega
        have hle0 := hlow R Finset.Subset.rfl hlt3
        omega
      exact ⟨R, Finset.Subset.rfl, hhR, by omega, by simpa using hF⟩
    | succ j ih =>
      obtain ⟨Y, hYR, hhY, hlY, hdefY⟩ := ih
      have hYcard : (Y.card : ℤ) ≥ 3 * (M : ℤ) + (L : ℤ) * (lRank p S Y : ℤ) + (F : ℤ) -
          (j : ℤ) * ((z : ℤ) - 1) := by
        unfold deficiency at hdefY; rw [hhY] at hdefY; push_cast at hdefY; linarith
      obtain ⟨B, a, hBY, hBcard, hBa⟩ := hgeom Y j hYR hhY hlY hYcard
      obtain ⟨X, hXRB, hdefX⟩ := hfail B a (hBY.trans hYR) hBcard hBa
      have hXR : X ⊆ R := hXRB.trans Finset.sdiff_subset
      -- Show phi2 p a ∉ span (phi2 '' X)!
      have hnot_span : phi2 p a ∉ Submodule.span (ZMod p) ((fun x => phi2 p (S x)) '' (X : Set α)) := by
        intro hspan_phi2
        -- Then adjoining B to X leaves lRank unchanged and hRank unchanged, raising deficiency by z!
        have hdisj_XB : Disjoint X B := Finset.disjoint_sdiff.symm.mono_left hXRB
        have hl_eq : lRank p S (X ∪ B) = lRank p S X := by
          apply le_antisymm _ (matroidRank_mono _ Finset.subset_union_left)
          apply Submodule.finrank_mono
          rw [Submodule.span_le]
          rintro _ ⟨x, hx, rfl⟩
          rcases Finset.mem_union.mp (Finset.mem_coe.mp hx) with hxX | hxB
          · exact Submodule.subset_span ⟨x, Finset.mem_coe.mpr hxX, rfl⟩
          · dsimp only; rw [hBa x hxB]; exact hspan_phi2
        have hh_eq : hRank p S (X ∪ B) = hRank p S X := by
          apply le_antisymm _ (matroidRank_mono _ Finset.subset_union_left)
          apply Submodule.finrank_mono
          rw [Submodule.span_le]
          rintro _ ⟨x, hx, rfl⟩
          rcases Finset.mem_union.mp (Finset.mem_coe.mp hx) with hxX | hxB
          · exact Submodule.subset_span ⟨x, Finset.mem_coe.mpr hxX, rfl⟩
          · rw [hBa x hxB]
            obtain ⟨c, hc⟩ := mem_span_image_iff_exists_sum.mp hspan_phi2
            rw [SetLike.mem_coe, mem_span_image_iff_exists_sum]
            refine ⟨c, ?_⟩
            funext i; fin_cases i
            · have h1 := congrFun hc 1
              rw [Finset.sum_apply] at h1 ⊢
              simpa [phi2, coeff3_unit_0] using h1
            · have h2 := congrFun hc 2
              rw [Finset.sum_apply] at h2 ⊢
              simpa [phi2, coeff3_unit_1] using h2
            · have h3 := congrFun hc 3
              rw [Finset.sum_apply] at h3 ⊢
              simpa [phi2, coeff3_unit_2] using h3
        have hdef_XB : deficiency p M L S (X ∪ B) = deficiency p M L S X + (z : ℤ) := by
          unfold deficiency
          rw [Finset.card_union_of_disjoint hdisj_XB, hBcard, hh_eq, hl_eq]
          push_cast; ring
        have hleΔ := hXR_max (X ∪ B) (Finset.union_subset hXR (hBY.trans hYR))
        linarith
      -- Therefore Y' := Y ∩ X has strictly smaller lRank than Y!
      let Y' : Finset α := Y ∩ X
      have hlY'_lt : lRank p S Y' < lRank p S Y := by
        have hsub : Submodule.span (ZMod p) ((fun x => phi2 p (S x)) '' (Y' : Set α)) <
            Submodule.span (ZMod p) ((fun x => phi2 p (S x)) '' (Y : Set α)) := by
          apply lt_of_le_of_ne (Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr Finset.inter_subset_left)))
          intro heq
          obtain ⟨b₀, hb₀⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
          have hmemY : phi2 p a ∈ Submodule.span (ZMod p) ((fun x => phi2 p (S x)) '' (Y : Set α)) :=
            Submodule.subset_span ⟨b₀, Finset.mem_coe.mpr (hBY hb₀), by dsimp only; rw [hBa b₀ hb₀]⟩
          rw [← heq] at hmemY
          exact hnot_span (Submodule.span_mono
            (Set.image_mono (Finset.coe_subset.mpr Finset.inter_subset_right)) hmemY)
        exact Submodule.finrank_lt_finrank_of_lt hsub
      have hhX : hRank p S X = 3 := by
        have hle3 : hRank p S X ≤ 3 := matroidRank_le_dim S X
        by_contra hne3
        have hle0 := hlow X hXR (by omega)
        omega
      have hhUX : hRank p S (Y ∪ X) = 3 :=
        le_antisymm (matroidRank_le_dim S (Y ∪ X))
          (hhY ▸ matroidRank_mono S Finset.subset_union_left)
      have hcard_ui : (Y ∪ X).card + Y'.card = Y.card + X.card := Finset.card_union_add_card_inter Y X
      have hl_sub : lRank p S (Y ∪ X) + lRank p S Y' ≤ lRank p S Y + lRank p S X :=
        matroidRank_submodular (K := ZMod p) (fun x => phi2 p (S x)) Y X
      have hdef_UX_le : deficiency p M L S (Y ∪ X) ≤ Δ := hXR_max (Y ∪ X) (Finset.union_subset hYR hXR)
      have hdefY'_ge :
          deficiency p M L S Y' ≥ (F : ℤ) - ((j + 1 : ℕ) : ℤ) * ((z : ℤ) - 1) +
            (M : ℤ) * (3 - (hRank p S Y' : ℤ)) := by
        unfold deficiency at hdefY hdefX hdef_UX_le ⊢
        rw [hhY] at hdefY; rw [hhX] at hdefX; rw [hhUX] at hdef_UX_le
        exact descent_step_arith hcard_ui hl_sub
          (by simpa using hdefY) (by simpa using hdefX) (by simpa using hdef_UX_le)
      have hY'R : Y' ⊆ R := Finset.inter_subset_left.trans hYR
      have hlY'_bound : j + 1 + lRank p S Y' ≤ 9 := by omega
      have hhY' : hRank p S Y' = 3 := by
        have hle3 : hRank p S Y' ≤ 3 := matroidRank_le_dim S Y'
        by_contra hne3
        exact descent_drop_contra hz (by omega) (by omega) hdrop (hlow Y' hY'R (by omega)) hdefY'_ge
      refine ⟨Y', hY'R, hhY', hlY'_bound, ?_⟩
      rw [hhY'] at hdefY'_ge
      simpa using hdefY'_ge
  -- Contradiction at j = 10: 10 + lRank Y ≤ 9 is impossible!
  obtain ⟨_, _, _, hl10, _⟩ := hdescent 10
  omega

end ReserveDescent


/-! ### Part 4: Quadratic Polynomial Evaluation & Barycentric `lRank ≥ 5` Lemma -/

section Barycentric

variable {p : ℕ} [Fact p.Prime]

/-- Evaluate a `ZMod p`-linear functional `w` on `phi2 p x` (a general polynomial of total degree `≤ 2`). -/
def quadEval (p : ℕ) [NeZero p] (w : Fin 10 → ZMod p) (x : Fin 3 → ZMod p) : ZMod p :=
  ∑ j : Fin 10, w j * phi2 p x j

lemma quadEval_eq_zero_of_mem_span {α : Type*} [DecidableEq α] {w : Fin 10 → ZMod p} {S : α → (Fin 3 → ZMod p)}
    {A : Finset α} (hA : ∀ x ∈ A, quadEval p w (S x) = 0)
    {v : Fin 3 → ZMod p} (hv : phi2 p v ∈ Submodule.span (ZMod p) ((fun x => phi2 p (S x)) '' (A : Set α))) :
    quadEval p w v = 0 := by
  obtain ⟨c, hc⟩ := mem_span_image_iff_exists_sum.mp hv
  unfold quadEval
  rw [← hc]
  simp_rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro x hx
  have h1 : ∑ j : Fin 10, w j * (c x * phi2 p (S x) j) = c x * quadEval p w (S x) := by
    unfold quadEval; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
  rw [h1, hA x hx, mul_zero]

lemma exists_quadEval_mul_affine (p : ℕ) [Fact p.Prime]
    (a0 a1 a2 a3 b0 b1 b2 b3 : ZMod p) :
    ∃ w : Fin 10 → ZMod p, ∀ x : Fin 3 → ZMod p,
      quadEval p w x = (a0 + a1 * x 0 + a2 * x 1 + a3 * x 2) *
                       (b0 + b1 * x 0 + b2 * x 1 + b3 * x 2) := by
  refine ⟨![a0 * b0,
            a0 * b1 + a1 * b0 + a1 * b1,
            a0 * b2 + a2 * b0 + a2 * b2,
            a0 * b3 + a3 * b0 + a3 * b3,
            2 * (a1 * b1),
            2 * (a2 * b2),
            2 * (a3 * b3),
            a1 * b2 + a2 * b1,
            a1 * b3 + a3 * b1,
            a2 * b3 + a3 * b2], ?_⟩
  intro x
  have h0 : coeff3 p x (0, 0, 0) = 1 := coeff3_zero_zero_zero x
  have h1 : coeff3 p x (1, 0, 0) = x 0 := coeff3_unit_0 x
  have h2 : coeff3 p x (0, 1, 0) = x 1 := coeff3_unit_1 x
  have h3 : coeff3 p x (0, 0, 1) = x 2 := coeff3_unit_2 x
  have h4 : x 0 + 2 * coeff3 p x (2, 0, 0) = x 0 * x 0 := by have h := coeff3_sq_0 x; rwa [h1] at h
  have h5 : x 1 + 2 * coeff3 p x (0, 2, 0) = x 1 * x 1 := by have h := coeff3_sq_1 x; rwa [h2] at h
  have h6 : x 2 + 2 * coeff3 p x (0, 0, 2) = x 2 * x 2 := by have h := coeff3_sq_2 x; rwa [h3] at h
  have h7 : coeff3 p x (1, 1, 0) = x 0 * x 1 := by simp [coeff3]
  have h8 : coeff3 p x (1, 0, 1) = x 0 * x 2 := by simp [coeff3]
  have h9 : coeff3 p x (0, 1, 1) = x 1 * x 2 := by simp [coeff3]
  unfold quadEval
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, phi2, Matrix.cons_val_zero,
    Matrix.cons_val_succ, h0, h1, h2, h3, h7, h8, h9]
  linear_combination (a1 * b1) * h4 + (a2 * b2) * h5 + (a3 * b3) * h6

/-- **Barycentric `l(Y) ≥ 5` Lemma**:
If `Y` has more than `4 * p - 4` labels, every affine plane contains at most `4 * p - 4` labels of `Y`,
and every single point has multiplicity at most `p - 1` in `Y`, then `5 ≤ lRank p S Y`. -/
theorem lRank_ge_five_of_card_gt_affine_plane {α : Type*} [DecidableEq α]
    (S : α → (Fin 3 → ZMod p)) (Y : Finset α)
    (hY : 4 * p - 4 < Y.card)
    (hmult : ∀ v : Fin 3 → ZMod p, (Y.filter fun x => S x = v).card ≤ p - 1)
    (haff : ∀ (φ : (Fin 3 → ZMod p) →ₗ[ZMod p] ZMod p) (c : ZMod p),
      φ ≠ 0 → (Y.filter fun x => φ (S x) = c).card ≤ 4 * p - 4) :
    5 ≤ lRank p S Y := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  -- Step 1: Pick 4 affinely independent points v₀, v₁, v₂, v₃ ∈ S '' Y!
  have hYne : Y.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨y₀, hy₀⟩ := hYne
  let v₀ := S y₀
  -- Since (Y.filter (S x = v₀)).card ≤ p - 1 < 4p - 4 < Y.card, ∃ y₁ with S y₁ ≠ v₀
  have hex1 : ∃ y₁ ∈ Y, S y₁ ≠ v₀ := by
    by_contra hall; push Not at hall
    have : Y.card ≤ p - 1 := by
      have hfilt : Y.filter (fun x => S x = v₀) = Y := Finset.filter_true_of_mem hall
      rw [← hfilt]; exact hmult v₀
    omega
  obtain ⟨y₁, hy₁, hv₁ne⟩ := hex1
  let v₁ := S y₁
  let d₁ := v₁ - v₀
  have hd₁ : d₁ ≠ 0 := sub_ne_zero.mpr hv₁ne
  -- Helper: build linear functional from normal vector n ≠ 0
  let dotMap (n : Fin 3 → ZMod p) : (Fin 3 → ZMod p) →ₗ[ZMod p] ZMod p :=
    { toFun := fun x => n 0 * x 0 + n 1 * x 1 + n 2 * x 2
      map_add' := fun u v => by simp; ring
      map_smul' := fun c u => by simp; ring }
  have hdot_ne0 : ∀ n : Fin 3 → ZMod p, n ≠ 0 → dotMap n ≠ 0 := by
    intro n hn h0
    apply hn; funext i; fin_cases i
    · have := congrArg (fun f => f ![1, 0, 0]) h0; simpa [dotMap] using this
    · have := congrArg (fun f => f ![0, 1, 0]) h0; simpa [dotMap] using this
    · have := congrArg (fun f => f ![0, 0, 1]) h0; simpa [dotMap] using this
  -- Next pick y₂ with S y₂ - v₀ ∉ span {d₁}
  have hex2 : ∃ y₂ ∈ Y, S y₂ - v₀ ∉ Submodule.span (ZMod p) {d₁} := by
    by_contra hall; push Not at hall
    have hex_n : ∃ n : Fin 3 → ZMod p, n ≠ 0 ∧ dotMap n d₁ = 0 := by
      by_cases h0 : d₁ 0 ≠ 0
      · refine ⟨![-d₁ 1, d₁ 0, 0], fun hz => h0 (by simpa using congrFun hz 1), ?_⟩
        simp [dotMap]; ring
      · push Not at h0
        refine ⟨![1, 0, 0], fun hz => (one_ne_zero : (1 : ZMod p) ≠ 0) (by simpa using congrFun hz 0), ?_⟩
        simp [dotMap, h0]
    obtain ⟨n, hn, hnd1⟩ := hex_n
    have hfilt : Y.filter (fun x => dotMap n (S x) = dotMap n v₀) = Y := by
      apply Finset.filter_true_of_mem; intro x hx
      rcases Submodule.mem_span_singleton.mp (hall x hx) with ⟨c, hc⟩
      have hsub : dotMap n (S x - v₀) = 0 := by rw [← hc, map_smul, hnd1, smul_zero]
      rw [map_sub, sub_eq_zero] at hsub; exact hsub
    have hle := haff (dotMap n) (dotMap n v₀) (hdot_ne0 n hn)
    rw [hfilt] at hle; omega
  obtain ⟨y₂, hy₂, hv₂not⟩ := hex2
  let v₂ := S y₂
  let d₂ := v₂ - v₀
  -- Next pick y₃ with S y₃ - v₀ ∉ span {d₁, d₂} via cross product!
  have hex3 : ∃ y₃ ∈ Y, S y₃ - v₀ ∉ Submodule.span (ZMod p) ({d₁, d₂} : Set (Fin 3 → ZMod p)) := by
    by_contra hall; push Not at hall
    let n : Fin 3 → ZMod p :=
      ![d₁ 1 * d₂ 2 - d₁ 2 * d₂ 1, d₁ 2 * d₂ 0 - d₁ 0 * d₂ 2, d₁ 0 * d₂ 1 - d₁ 1 * d₂ 0]
    have hnd1 : dotMap n d₁ = 0 := by simp [dotMap, n]; ring
    have hnd2 : dotMap n d₂ = 0 := by simp [dotMap, n]; ring
    have hn : n ≠ 0 := by
      intro h0
      have e0 : d₁ 1 * d₂ 2 - d₁ 2 * d₂ 1 = 0 := congrFun h0 0
      have e1 : d₁ 2 * d₂ 0 - d₁ 0 * d₂ 2 = 0 := congrFun h0 1
      have e2 : d₁ 0 * d₂ 1 - d₁ 1 * d₂ 0 = 0 := congrFun h0 2
      have hne_d1 : d₁ 0 ≠ 0 ∨ d₁ 1 ≠ 0 ∨ d₁ 2 ≠ 0 := by
        by_contra hc; push Not at hc; exact hd₁ (by funext i; fin_cases i <;> simp [hc])
      apply hv₂not
      rcases hne_d1 with h | h | h
      · refine Submodule.mem_span_singleton.mpr ⟨d₂ 0 * (d₁ 0)⁻¹, ?_⟩
        funext i; fin_cases i
        · change d₂ 0 * (d₁ 0)⁻¹ * d₁ 0 = d₂ 0; field_simp [h]
        · change d₂ 0 * (d₁ 0)⁻¹ * d₁ 1 = d₂ 1; field_simp [h]; linear_combination -e2
        · change d₂ 0 * (d₁ 0)⁻¹ * d₁ 2 = d₂ 2; field_simp [h]; linear_combination e1
      · refine Submodule.mem_span_singleton.mpr ⟨d₂ 1 * (d₁ 1)⁻¹, ?_⟩
        funext i; fin_cases i
        · change d₂ 1 * (d₁ 1)⁻¹ * d₁ 0 = d₂ 0; field_simp [h]; linear_combination e2
        · change d₂ 1 * (d₁ 1)⁻¹ * d₁ 1 = d₂ 1; field_simp [h]
        · change d₂ 1 * (d₁ 1)⁻¹ * d₁ 2 = d₂ 2; field_simp [h]; linear_combination -e0
      · refine Submodule.mem_span_singleton.mpr ⟨d₂ 2 * (d₁ 2)⁻¹, ?_⟩
        funext i; fin_cases i
        · change d₂ 2 * (d₁ 2)⁻¹ * d₁ 0 = d₂ 0; field_simp [h]; linear_combination -e1
        · change d₂ 2 * (d₁ 2)⁻¹ * d₁ 1 = d₂ 1; field_simp [h]; linear_combination e0
        · change d₂ 2 * (d₁ 2)⁻¹ * d₁ 2 = d₂ 2; field_simp [h]
    have hfilt : Y.filter (fun x => dotMap n (S x) = dotMap n v₀) = Y := by
      apply Finset.filter_true_of_mem; intro x hx
      have hker : Submodule.span (ZMod p) ({d₁, d₂} : Set (Fin 3 → ZMod p)) ≤ LinearMap.ker (dotMap n) := by
        rw [Submodule.span_le]
        rintro u (rfl | rfl)
        · exact hnd1
        · exact hnd2
      have hsub : dotMap n (S x - v₀) = 0 := hker (hall x hx)
      rw [map_sub, sub_eq_zero] at hsub; exact hsub
    have hle := haff (dotMap n) (dotMap n v₀) (hdot_ne0 n hn)
    rw [hfilt] at hle; omega
  obtain ⟨y₃, hy₃, hv₃not⟩ := hex3
  let v₃ := S y₃
  let d₃ := v₃ - v₀
  -- Step 2: {d₁, d₂, d₃} is a basis of Fin 3 → ZMod p!
  have hli_d : LinearIndependent (ZMod p) ![d₁, d₂, d₃] := by
    rw [Fintype.linearIndependent_iff]; intro g hg i
    have hg2 : g 2 = 0 := by
      by_contra hne
      apply hv₃not
      have h1 : d₃ = (-(g 2)⁻¹) • (g 0 • d₁ + g 1 • d₂) := by
        rw [Fin.sum_univ_three] at hg
        have h2 : g 2 • d₃ = -(g 0 • d₁ + g 1 • d₂) := by
          simpa [add_assoc] using eq_neg_of_add_eq_zero_right hg
        rw [neg_smul, ← smul_neg, ← h2, smul_smul, inv_mul_cancel₀ hne, one_smul]
      change d₃ ∈ Submodule.span (ZMod p) {d₁, d₂}
      rw [h1]
      exact Submodule.smul_mem _ _ (Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
    have hg1 : g 1 = 0 := by
      by_contra hne
      apply hv₂not
      rw [Fin.sum_univ_three, hg2, zero_smul, add_zero] at hg
      have h1 : d₂ = ((-(g 1)⁻¹) * g 0) • d₁ := by
        have h2 : g 1 • d₂ = -(g 0 • d₁) := eq_neg_of_add_eq_zero_right hg
        have h3 : ((-(g 1)⁻¹) * g 0) • d₁ = (g 1)⁻¹ • (-(g 0 • d₁)) := by
          rw [neg_mul, neg_smul, mul_smul, smul_neg]
        rw [h3, ← h2, smul_smul, inv_mul_cancel₀ hne, one_smul]
      change d₂ ∈ Submodule.span (ZMod p) {d₁}
      rw [h1]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    have hg0 : g 0 = 0 := by
      rw [Fin.sum_univ_three, hg2, hg1, zero_smul, zero_smul, add_zero, add_zero] at hg
      exact (smul_eq_zero.mp hg).resolve_right hd₁
    fin_cases i <;> assumption
  let b : Module.Basis (Fin 3) (ZMod p) (Fin 3 → ZMod p) :=
    basisOfLinearIndependentOfCardEqFinrank hli_d (by simp)
  -- Define the 4 affine barycentric coordinates β 0, β 1, β 2, β 3 : (Fin 3 → ZMod p) → ZMod p
  let β1 (x : Fin 3 → ZMod p) : ZMod p := b.equivFun (x - v₀) 0
  let β2 (x : Fin 3 → ZMod p) : ZMod p := b.equivFun (x - v₀) 1
  let β3 (x : Fin 3 → ZMod p) : ZMod p := b.equivFun (x - v₀) 2
  let β0 (x : Fin 3 → ZMod p) : ZMod p := 1 - β1 x - β2 x - β3 x
  -- Express each βk as an explicit affine form a0 + a1 * x 0 + a2 * x 1 + a3 * x 2!
  have hlin_form : ∀ (f : (Fin 3 → ZMod p) →ₗ[ZMod p] ZMod p) (c : ZMod p),
      ∃ a0 a1 a2 a3 : ZMod p, ∀ x : Fin 3 → ZMod p,
        c + f (x - v₀) = a0 + a1 * x 0 + a2 * x 1 + a3 * x 2 := by
    intro f c
    refine ⟨c - f v₀, f ![1, 0, 0], f ![0, 1, 0], f ![0, 0, 1], fun x => ?_⟩
    have hx : x = x 0 • ![1, 0, 0] + x 1 • ![0, 1, 0] + x 2 • ![0, 0, 1] := by
      funext i; fin_cases i <;> simp
    rw [map_sub]
    conv_lhs => rw [hx]
    simp only [map_add, map_smul, smul_eq_mul]
    ring
  have haff_β : ∀ k : Fin 4, ∃ a0 a1 a2 a3 : ZMod p, ∀ x : Fin 3 → ZMod p,
      (![β0, β1, β2, β3] k) x = a0 + a1 * x 0 + a2 * x 1 + a3 * x 2 := by
    intro k
    fin_cases k
    · let f0 : (Fin 3 → ZMod p) →ₗ[ZMod p] ZMod p :=
        -(LinearMap.proj 0 ∘ₗ b.equivFun.toLinearMap) -
        (LinearMap.proj 1 ∘ₗ b.equivFun.toLinearMap) -
        (LinearMap.proj 2 ∘ₗ b.equivFun.toLinearMap)
      obtain ⟨a0, a1, a2, a3, h⟩ := hlin_form f0 1
      refine ⟨a0, a1, a2, a3, fun x => ?_⟩
      change β0 x = _; have hx := h x; simp only [f0, LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.comp_apply, LinearMap.proj_apply, LinearEquiv.coe_coe] at hx; dsimp only [β0, β1, β2, β3]; linear_combination hx
    · obtain ⟨a0, a1, a2, a3, h⟩ := hlin_form (LinearMap.proj 0 ∘ₗ b.equivFun.toLinearMap) 0
      refine ⟨a0, a1, a2, a3, fun x => ?_⟩; simpa [β1] using h x
    · obtain ⟨a0, a1, a2, a3, h⟩ := hlin_form (LinearMap.proj 1 ∘ₗ b.equivFun.toLinearMap) 0
      refine ⟨a0, a1, a2, a3, fun x => ?_⟩; simpa [β2] using h x
    · obtain ⟨a0, a1, a2, a3, h⟩ := hlin_form (LinearMap.proj 2 ∘ₗ b.equivFun.toLinearMap) 0
      refine ⟨a0, a1, a2, a3, fun x => ?_⟩; simpa [β3] using h x
  -- Barycentric values at v₀, v₁, v₂, v₃!
  have hb0 : b 0 = d₁ := by simp [b]
  have hb1 : b 1 = d₂ := by simp [b]
  have hb2 : b 2 = d₃ := by simp [b]
  have hβ_val : ∀ (k j : Fin 4), (![β0, β1, β2, β3] k) (![v₀, v₁, v₂, v₃] j) = if k = j then 1 else 0 := by
    intro k j
    have hv0 : v₀ - v₀ = 0 := sub_self v₀
    have hv1 : v₁ - v₀ = b 0 := hb0.symm
    have hv2 : v₂ - v₀ = b 1 := hb1.symm
    have hv3 : v₃ - v₀ = b 2 := hb2.symm
    have e0 : ∀ r : Fin 3, b.equivFun (v₀ - v₀) r = 0 := fun r => by rw [hv0, map_zero]; rfl
    have e1 : ∀ r : Fin 3, b.equivFun (v₁ - v₀) r = if (0 : Fin 3) = r then 1 else 0 := fun r => by
      rw [hv1, b.equivFun_self]
    have e2 : ∀ r : Fin 3, b.equivFun (v₂ - v₀) r = if (1 : Fin 3) = r then 1 else 0 := fun r => by
      rw [hv2, b.equivFun_self]
    have e3 : ∀ r : Fin 3, b.equivFun (v₃ - v₀) r = if (2 : Fin 3) = r then 1 else 0 := fun r => by
      rw [hv3, b.equivFun_self]
    have h0 : β0 v₀ = 1 ∧ β1 v₀ = 0 ∧ β2 v₀ = 0 ∧ β3 v₀ = 0 := by simp only [β0, β1, β2, β3, e0]; simp
    have h1 : β0 v₁ = 0 ∧ β1 v₁ = 1 ∧ β2 v₁ = 0 ∧ β3 v₁ = 0 := by simp only [β0, β1, β2, β3, e1]; simp
    have h2 : β0 v₂ = 0 ∧ β1 v₂ = 0 ∧ β2 v₂ = 1 ∧ β3 v₂ = 0 := by simp only [β0, β1, β2, β3, e2]; simp
    have h3 : β0 v₃ = 0 ∧ β1 v₃ = 0 ∧ β2 v₃ = 0 ∧ β3 v₃ = 1 := by simp only [β0, β1, β2, β3, e3]; simp
    fin_cases j <;> fin_cases k
    · change β0 v₀ = 1; exact h0.1
    · change β1 v₀ = 0; exact h0.2.1
    · change β2 v₀ = 0; exact h0.2.2.1
    · change β3 v₀ = 0; exact h0.2.2.2
    · change β0 v₁ = 0; exact h1.1
    · change β1 v₁ = 1; exact h1.2.1
    · change β2 v₁ = 0; exact h1.2.2.1
    · change β3 v₁ = 0; exact h1.2.2.2
    · change β0 v₂ = 0; exact h2.1
    · change β1 v₂ = 0; exact h2.2.1
    · change β2 v₂ = 1; exact h2.2.2.1
    · change β3 v₂ = 0; exact h2.2.2.2
    · change β0 v₃ = 0; exact h3.1
    · change β1 v₃ = 0; exact h3.2.1
    · change β2 v₃ = 0; exact h3.2.2.1
    · change β3 v₃ = 1; exact h3.2.2.2
  -- Step 3: {phi2 p v₀, phi2 p v₁, phi2 p v₂, phi2 p v₃} is linearly independent!
  let V4 : Finset α := {y₀, y₁, y₂, y₃}
  have hV4_sub : V4 ⊆ Y := by
    intro x hx; simp only [V4, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  have hphi2_li4 : LinearIndependent (ZMod p) (fun j : Fin 4 => phi2 p (![v₀, v₁, v₂, v₃] j)) := by
    rw [Fintype.linearIndependent_iff]; intro c hc k
    obtain ⟨a0, a1, a2, a3, hβk⟩ := haff_β k
    obtain ⟨w, hw⟩ := exists_quadEval_mul_affine p a0 a1 a2 a3 1 0 0 0
    have hlin : ∑ j : Fin 4, c j * quadEval p w (![v₀, v₁, v₂, v₃] j) = 0 := by
      have hsum0 : ∑ i : Fin 10, w i * (∑ j : Fin 4, c j • phi2 p (![v₀, v₁, v₂, v₃] j)) i = 0 := by
        rw [hc]; simp
      simp_rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum] at hsum0
      rw [Finset.sum_comm] at hsum0
      simpa [quadEval, Finset.mul_sum, mul_left_comm, mul_comm] using hsum0
    have hval : ∀ j : Fin 4, quadEval p w (![v₀, v₁, v₂, v₃] j) = if k = j then 1 else 0 := by
      intro j
      rw [hw, ← hβk]; simp [hβ_val k j]
    simp_rw [hval] at hlin
    simpa using hlin
  -- Hence 4 ≤ lRank p S V4 ≤ lRank p S Y!
  have h4_le_lV4 : 4 ≤ lRank p S V4 := by
    have hrange : Set.range (fun j : Fin 4 => phi2 p (![v₀, v₁, v₂, v₃] j)) ⊆
        (fun x => phi2 p (S x)) '' (V4 : Set α) := by
      rintro _ ⟨j, rfl⟩
      fin_cases j
      · exact ⟨y₀, by simp [V4], rfl⟩
      · exact ⟨y₁, by simp [V4], rfl⟩
      · exact ⟨y₂, by simp [V4], rfl⟩
      · exact ⟨y₃, by simp [V4], rfl⟩
    have h1 := finrank_span_eq_card hphi2_li4
    simp only [Fintype.card_fin] at h1
    unfold lRank matroidRank
    exact h1 ▸ Submodule.finrank_mono (Submodule.span_mono hrange)
  -- Suppose lRank p S Y ≤ 4; then span (phi2 '' V4) = span (phi2 '' Y)!
  by_contra hlt5
  push Not at hlt5
  have hl_le4 : lRank p S Y ≤ 4 := by omega
  have hspan_eq : Submodule.span (ZMod p) ((fun x => phi2 p (S x)) '' (V4 : Set α)) =
      Submodule.span (ZMod p) ((fun x => phi2 p (S x)) '' (Y : Set α)) := by
    apply Submodule.eq_of_le_of_finrank_eq
    · exact Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr hV4_sub))
    · have hle := matroidRank_mono (K := ZMod p) (fun x => phi2 p (S x)) hV4_sub
      unfold lRank matroidRank at h4_le_lV4 hl_le4 hle
      omega
  -- Therefore EVERY pairwise product β_i * β_j (i ≠ j) vanishes on ALL of S '' Y!
  have hprod0 : ∀ (i j : Fin 4), i ≠ j → ∀ y ∈ Y,
      (![β0, β1, β2, β3] i) (S y) * (![β0, β1, β2, β3] j) (S y) = 0 := by
    intro i j hij y hy
    obtain ⟨a0, a1, a2, a3, hβi⟩ := haff_β i
    obtain ⟨b0, b1, b2, b3, hβj⟩ := haff_β j
    obtain ⟨w, hw⟩ := exists_quadEval_mul_affine p a0 a1 a2 a3 b0 b1 b2 b3
    have hV4_zero : ∀ x ∈ V4, quadEval p w (S x) = 0 := by
      intro x hx
      rw [hw, ← hβi, ← hβj]
      simp only [V4, Finset.mem_insert, Finset.mem_singleton] at hx
      have hmul0 : ∀ k : Fin 4, (if i = k then (1 : ZMod p) else 0) * (if j = k then 1 else 0) = 0 := by
        intro k
        by_cases hik : i = k
        · have hjk : j ≠ k := fun h => hij (hik.trans h.symm)
          simp [hik, hjk]
        · simp [hik]
      rcases hx with rfl | rfl | rfl | rfl
      · change (![β0, β1, β2, β3] i) (![v₀, v₁, v₂, v₃] 0) * (![β0, β1, β2, β3] j) (![v₀, v₁, v₂, v₃] 0) = 0
        rw [hβ_val i 0, hβ_val j 0]; exact hmul0 0
      · change (![β0, β1, β2, β3] i) (![v₀, v₁, v₂, v₃] 1) * (![β0, β1, β2, β3] j) (![v₀, v₁, v₂, v₃] 1) = 0
        rw [hβ_val i 1, hβ_val j 1]; exact hmul0 1
      · change (![β0, β1, β2, β3] i) (![v₀, v₁, v₂, v₃] 2) * (![β0, β1, β2, β3] j) (![v₀, v₁, v₂, v₃] 2) = 0
        rw [hβ_val i 2, hβ_val j 2]; exact hmul0 2
      · change (![β0, β1, β2, β3] i) (![v₀, v₁, v₂, v₃] 3) * (![β0, β1, β2, β3] j) (![v₀, v₁, v₂, v₃] 3) = 0
        rw [hβ_val i 3, hβ_val j 3]; exact hmul0 3
    have hy_span : phi2 p (S y) ∈ Submodule.span (ZMod p) ((fun x => phi2 p (S x)) '' (V4 : Set α)) := by
      rw [hspan_eq]; exact Submodule.subset_span ⟨y, Finset.mem_coe.mpr hy, rfl⟩
    have hq0 := quadEval_eq_zero_of_mem_span hV4_zero hy_span
    rw [hw, ← hβi, ← hβj] at hq0
    exact hq0
  -- Hence every y ∈ Y satisfies S y ∈ {v₀, v₁, v₂, v₃}!
  have hsupp4 : ∀ y ∈ Y, S y = v₀ ∨ S y = v₁ ∨ S y = v₂ ∨ S y = v₃ := by
    intro y hy
    have hsum1 : β0 (S y) + β1 (S y) + β2 (S y) + β3 (S y) = 1 := by simp [β0]; ring
    have hrecon : S y = v₀ + β1 (S y) • d₁ + β2 (S y) • d₂ + β3 (S y) • d₃ := by
      have hrepr := b.sum_equivFun (S y - v₀)
      rw [Fin.sum_univ_three, hb0, hb1, hb2] at hrepr
      change β1 (S y) • d₁ + β2 (S y) • d₂ + β3 (S y) • d₃ = S y - v₀ at hrepr
      have h1 := eq_add_of_sub_eq' hrepr.symm; conv_lhs => rw [h1]
      abel
    by_cases h1 : β1 (S y) ≠ 0
    · have h0 : β0 (S y) = 0 := (mul_eq_zero.mp (hprod0 0 1 (by decide) y hy)).resolve_right h1
      have h2 : β2 (S y) = 0 := (mul_eq_zero.mp (hprod0 1 2 (by decide) y hy)).resolve_left h1
      have h3 : β3 (S y) = 0 := (mul_eq_zero.mp (hprod0 1 3 (by decide) y hy)).resolve_left h1
      have h1eq : β1 (S y) = 1 := by rw [h0, h2, h3] at hsum1; simpa using hsum1
      right; left; rw [hrecon, h1eq, h2, h3]; simp [d₁]
    · push Not at h1
      by_cases h2 : β2 (S y) ≠ 0
      · have h0 : β0 (S y) = 0 := (mul_eq_zero.mp (hprod0 0 2 (by decide) y hy)).resolve_right h2
        have h3 : β3 (S y) = 0 := (mul_eq_zero.mp (hprod0 2 3 (by decide) y hy)).resolve_left h2
        have h2eq : β2 (S y) = 1 := by rw [h0, h1, h3] at hsum1; simpa using hsum1
        right; right; left; rw [hrecon, h1, h2eq, h3]; simp [d₂]
      · push Not at h2
        by_cases h3 : β3 (S y) ≠ 0
        · have h0 : β0 (S y) = 0 := (mul_eq_zero.mp (hprod0 0 3 (by decide) y hy)).resolve_right h3
          have h3eq : β3 (S y) = 1 := by rw [h0, h1, h2] at hsum1; simpa using hsum1
          right; right; right; rw [hrecon, h1, h2, h3eq]; simp [d₃]
        · push Not at h3
          left; rw [hrecon, h1, h2, h3]; simp
  -- Bound Y.card ≤ 4 * (p - 1) = 4 * p - 4, contradicting hY!
  let Y0 := Y.filter fun x => S x = v₀
  let Y1 := Y.filter fun x => S x = v₁
  let Y2 := Y.filter fun x => S x = v₂
  let Y3 := Y.filter fun x => S x = v₃
  have hY_le : Y.card ≤ Y0.card + Y1.card + Y2.card + Y3.card := by
    have hsub : Y ⊆ ((Y0 ∪ Y1) ∪ Y2) ∪ Y3 := by
      intro y hy
      rcases hsupp4 y hy with h | h | h | h
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hy, h⟩)))
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hy, h⟩)))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hy, h⟩))
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hy, h⟩)
    have c1 : Y.card ≤ (((Y0 ∪ Y1) ∪ Y2) ∪ Y3).card := Finset.card_le_card hsub
    have c2 := Finset.card_union_le ((Y0 ∪ Y1) ∪ Y2) Y3
    have c3 := Finset.card_union_le (Y0 ∪ Y1) Y2
    have c4 := Finset.card_union_le Y0 Y1
    omega
  have hm0 : Y0.card ≤ p - 1 := hmult v₀
  have hm1 : Y1.card ≤ p - 1 := hmult v₁
  have hm2 : Y2.card ≤ p - 1 := hmult v₂
  have hm3 : Y3.card ≤ p - 1 := hmult v₃
  omega

end Barycentric

/-! ### Part 5: Unified `e_p` Finishing Contradiction from a Reserve Packing -/

/-- **Unified `Reserve143` / `p = 7` Finishing Contradiction**:
Given `r` preliminary blocks `P_blk` of total augmentation degree `d`, remainder `R` disjoint from
all `P_blk i`, a reserve `B ⊆ R` of `z` occurrences of `a`, and `M` linear + `L` quadratic disjoint
blocks in `R \ B` with `M + L + z = 2 * p - 1`, `M ≤ p - 1`, `M ≤ d + 2`, every linear block
spanning `a` and every quadratic block spanning `Φ₂(a)`, deduce `False` via `e_p` and `ep_finish_contradiction`. -/
theorem reserve_ep_contradiction {N p r d M L z : ℕ} [Fact p.Prime]
    (S : Fin N → Fin 3 → ZMod p)
    (hno : ¬ HasBoundedZeroSum (p + r) S)
    (hMLz : M + L + z = 2 * p - 1)
    (hM_lt : M ≤ p - 1)
    (hMd : M ≤ d + 2)
    (P_blk : Fin r → Finset (Fin N)) (P_c : Fin r → Fin N → ZMod p)
    (hPdisj : Pairwise (fun i j => Disjoint (P_blk i) (P_blk j)))
    (hPmem : ∏ i : Fin r,
        (1 - ∑ x ∈ P_blk i, P_c i x • AddMonoidAlgebra.single (S x) (1 : ZMod p)) ∈
      (augIdeal p p 3) ^ d)
    (R B : Finset (Fin N)) (a : Fin 3 → ZMod p)
    (hRPdisj : ∀ i : Fin r, Disjoint R (P_blk i))
    (hBR : B ⊆ R) (hBcard : B.card = z) (hBa : ∀ x ∈ B, S x = a)
    (I_lin : Fin M → Finset (Fin N)) (I_quad : Fin L → Finset (Fin N))
    (hIlin_sub : ∀ m, I_lin m ⊆ R \ B) (hIquad_sub : ∀ l, I_quad l ⊆ R \ B)
    (hIlin_disj : Pairwise (fun m₁ m₂ => Disjoint (I_lin m₁) (I_lin m₂)))
    (hIquad_disj : Pairwise (fun l₁ l₂ => Disjoint (I_quad l₁) (I_quad l₂)))
    (hI_cross : ∀ m l, Disjoint (I_lin m) (I_quad l))
    (hspan_lin : ∀ m, a ∈ Submodule.span (ZMod p) (S '' (I_lin m : Set (Fin N))))
    (hspan_quad : ∀ l, phi2 p a ∈ Submodule.span (ZMod p) ((fun x => phi2 p (S x)) '' (I_quad l : Set (Fin N)))) :
    False := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  -- Choose linear combinations for each I_lin m and I_quad l
  have hlin_c : ∀ m : Fin M, ∃ c : Fin N → ZMod p, ∑ x ∈ I_lin m, c x • S x = a :=
    fun m => mem_span_image_iff_exists_sum.mp (hspan_lin m)
  choose c_lin hc_lin using hlin_c
  have hquad_c : ∀ l : Fin L, ∃ c : Fin N → ZMod p, ∑ x ∈ I_quad l, c x • phi2 p (S x) = phi2 p a :=
    fun l => mem_span_image_iff_exists_sum.mp (hspan_quad l)
  choose c_quad hc_quad using hquad_c
  -- Enumerate the z reserve elements b : Fin z ↪ B
  obtain ⟨b_emb⟩ : Nonempty (Fin z ≃ B) := ⟨(Fintype.equivFinOfCardEq (by simp [hBcard])).symm⟩
  let W : Fin N ⊕ Fin M → Fin 3 → ZMod p := Sum.elim S (fun _ => 0)
  -- Build the 2*p - 1 blocks in Fin N ⊕ Fin M!
  let Blk (j : Fin (2 * p - 1)) : Finset (Fin N ⊕ Fin M) :=
    if h1 : j.val < M then
      insert (Sum.inr ⟨j.val, h1⟩) ((I_lin ⟨j.val, h1⟩).image Sum.inl)
    else if h2 : j.val < M + L then
      (I_quad ⟨j.val - M, by omega⟩).image Sum.inl
    else
      {Sum.inl (b_emb ⟨j.val - (M + L), by omega⟩).val}
  let Coeff (j : Fin (2 * p - 1)) (y : Fin N ⊕ Fin M) : ZMod p :=
    if h1 : j.val < M then
      match y with
      | Sum.inl x => c_lin ⟨j.val, h1⟩ x
      | Sum.inr _ => 1 - ∑ x ∈ I_lin ⟨j.val, h1⟩, c_lin ⟨j.val, h1⟩ x
    else if h2 : j.val < M + L then
      match y with
      | Sum.inl x => c_quad ⟨j.val - M, by omega⟩ x
      | Sum.inr _ => 0
    else
      1
  -- Pairwise disjointness of Blk
  have hBlk_disj : Pairwise (fun j₁ j₂ => Disjoint (Blk j₁) (Blk j₂)) := by
    intro j₁ j₂ hne
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    simp only [Blk] at hy1 hy2
    split_ifs at hy1 with h1a h2a <;> split_ifs at hy2 with h1b h2b
    · rcases Finset.mem_insert.mp hy1 with rfl | hy1' <;>
        rcases Finset.mem_insert.mp hy2 with hy2' | hy2'
      · simp only [Sum.inr.injEq, Fin.mk.injEq] at hy2'; exact hne (Fin.ext hy2')
      · rcases Finset.mem_image.mp hy2' with ⟨_, _, h⟩; cases h
      · rcases Finset.mem_image.mp hy1' with ⟨_, _, h⟩; rw [hy2'] at h; cases h
      · rcases Finset.mem_image.mp hy1' with ⟨x₁, hx₁, rfl⟩
        rcases Finset.mem_image.mp hy2' with ⟨x₂, hx₂, heq⟩
        have hx : x₁ = x₂ := Sum.inl.inj heq.symm
        subst hx
        exact Finset.disjoint_left.mp
          (hIlin_disj (show (⟨j₁.val, h1a⟩ : Fin M) ≠ ⟨j₂.val, h1b⟩ from fun h =>
            hne (Fin.ext (by simpa using congrArg Fin.val h)))) hx₁ hx₂
    · rcases Finset.mem_insert.mp hy1 with rfl | hy1'
      · rcases Finset.mem_image.mp hy2 with ⟨_, _, h⟩; cases h
      · rcases Finset.mem_image.mp hy1' with ⟨x₁, hx₁, rfl⟩
        rcases Finset.mem_image.mp hy2 with ⟨x₂, hx₂, heq⟩
        have hx : x₁ = x₂ := Sum.inl.inj heq.symm; subst hx
        exact Finset.disjoint_left.mp (hI_cross _ _) hx₁ hx₂
    · rcases Finset.mem_insert.mp hy1 with rfl | hy1'
      · simp at hy2
      · rcases Finset.mem_image.mp hy1' with ⟨x₁, hx₁, rfl⟩
        have hx : x₁ = (b_emb ⟨j₂.val - (M + L), by omega⟩).val := Sum.inl.inj (Finset.mem_singleton.mp hy2)
        have hmemB : x₁ ∈ B := hx ▸ (b_emb _).property
        exact (Finset.mem_sdiff.mp (hIlin_sub _ hx₁)).2 hmemB
    · rcases Finset.mem_image.mp hy1 with ⟨x₁, hx₁, rfl⟩
      rcases Finset.mem_insert.mp hy2 with h | hy2'
      · cases h
      · rcases Finset.mem_image.mp hy2' with ⟨x₂, hx₂, heq⟩
        have hx : x₁ = x₂ := Sum.inl.inj heq.symm; subst hx
        exact Finset.disjoint_left.mp (hI_cross _ _).symm hx₁ hx₂
    · rcases Finset.mem_image.mp hy1 with ⟨x₁, hx₁, rfl⟩
      rcases Finset.mem_image.mp hy2 with ⟨x₂, hx₂, heq⟩
      have hx : x₁ = x₂ := Sum.inl.inj heq.symm; subst hx
      exact Finset.disjoint_left.mp
        (hIquad_disj (show (⟨j₁.val - M, by omega⟩ : Fin L) ≠ ⟨j₂.val - M, by omega⟩ from fun h =>
          hne (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)))) hx₁ hx₂
    · rcases Finset.mem_image.mp hy1 with ⟨x₁, hx₁, rfl⟩
      have hx : x₁ = (b_emb ⟨j₂.val - (M + L), by omega⟩).val := Sum.inl.inj (Finset.mem_singleton.mp hy2)
      have hmemB : x₁ ∈ B := hx ▸ (b_emb _).property
      exact (Finset.mem_sdiff.mp (hIquad_sub _ hx₁)).2 hmemB
    · have hy1' := Finset.mem_singleton.mp hy1; subst hy1'
      rcases Finset.mem_insert.mp hy2 with h | hy2'
      · cases h
      · rcases Finset.mem_image.mp hy2' with ⟨x₂, hx₂, heq⟩
        have hx : x₂ = (b_emb ⟨j₁.val - (M + L), by omega⟩).val := Sum.inl.inj heq
        have hmemB : x₂ ∈ B := hx ▸ (b_emb _).property
        exact (Finset.mem_sdiff.mp (hIlin_sub _ hx₂)).2 hmemB
    · have hy1' := Finset.mem_singleton.mp hy1; subst hy1'
      rcases Finset.mem_image.mp hy2 with ⟨x₂, hx₂, heq⟩
      have hx : x₂ = (b_emb ⟨j₁.val - (M + L), by omega⟩).val := Sum.inl.inj heq
      have hmemB : x₂ ∈ B := hx ▸ (b_emb _).property
      exact (Finset.mem_sdiff.mp (hIquad_sub _ hx₂)).2 hmemB
    · have h1 := Finset.mem_singleton.mp hy1
      have h2 := Finset.mem_singleton.mp hy2
      have hbeq : b_emb ⟨j₁.val - (M + L), by omega⟩ = b_emb ⟨j₂.val - (M + L), by omega⟩ :=
        Subtype.ext (Sum.inl.inj (h1.symm.trans h2))
      have hinj := b_emb.injective hbeq
      have := congrArg Fin.val hinj; dsimp at this
      exact hne (Fin.ext (by omega))
  -- Disjointness from P_blk
  have hBPdisj : ∀ (j : Fin (2 * p - 1)) (i : Fin r) (x : Fin N), Sum.inl x ∈ Blk j → x ∉ P_blk i := by
    intro j i x hx
    have hxR : x ∈ R := by
      simp only [Blk] at hx
      split_ifs at hx with h1 h2
      · rcases Finset.mem_insert.mp hx with h | hx'
        · cases h
        · rcases Finset.mem_image.mp hx' with ⟨x', hx', heq⟩
          exact (Finset.mem_sdiff.mp (hIlin_sub _ (Sum.inl.inj heq ▸ hx'))).1
      · rcases Finset.mem_image.mp hx with ⟨x', hx', heq⟩
        exact (Finset.mem_sdiff.mp (hIquad_sub _ (Sum.inl.inj heq ▸ hx'))).1
      · have hx' := Sum.inl.inj (Finset.mem_singleton.mp hx)
        exact hBR (hx' ▸ (b_emb _).property)
    exact Finset.disjoint_left.mp (hRPdisj i) hxR
  -- Apply elemSymm_p_sub_one_mem_multi with D = 3 * p - M!
  let F_alg (j : Fin (2 * p - 1)) : AddMonoidAlgebra (ZMod p) (Fin 3 → ZMod p) :=
    ∑ y ∈ Blk j, Coeff j y • AddMonoidAlgebra.single (W y) (1 : ZMod p)
  let deg (j : Fin (2 * p - 1)) : ℕ := if j.val < M then 2 else 3
  let Z : Finset (Fin (2 * p - 1)) := Finset.univ.filter fun j => M + L ≤ j.val
  have hZ_eq : ∀ j ∈ Z, F_alg j = AddMonoidAlgebra.single a (1 : ZMod p) := by
    intro j hj
    have hjge : M + L ≤ j.val := (Finset.mem_filter.mp hj).2
    have hn1 : ¬ (j.val < M) := by omega
    have hn2 : ¬ (j.val < M + L) := by omega
    simp only [F_alg, Blk, Coeff, hn1, hn2, ↓reduceDIte, Finset.sum_singleton, one_smul, W, Sum.elim_inl]
    rw [hBa _ (b_emb _).property]
  have hη : ∀ j, F_alg j - AddMonoidAlgebra.single a (1 : ZMod p) ∈ (augIdeal p p 3) ^ deg j := by
    intro j
    by_cases h1 : j.val < M
    · have hdeg : deg j = 2 := by simp [deg, h1]
      rw [hdeg]
      apply block_sub_single_mem_pow2 p (Blk j) (Coeff j) W a
      apply phi1_eq_implies_degLt3_2 p (Blk j) (Coeff j) W a
      have hnot_in : Sum.inr (⟨j.val, h1⟩ : Fin M) ∉ (I_lin ⟨j.val, h1⟩).image Sum.inl := by
        simp
      have hsum_phi1 : ∑ y ∈ Blk j, Coeff j y • phi1 p (W y) =
          (1 - ∑ x ∈ I_lin ⟨j.val, h1⟩, c_lin ⟨j.val, h1⟩ x) • phi1 p 0 +
          ∑ x ∈ I_lin ⟨j.val, h1⟩, c_lin ⟨j.val, h1⟩ x • phi1 p (S x) := by
        simp only [Blk, h1, ↓reduceDIte]
        rw [Finset.sum_insert hnot_in, Finset.sum_image (fun _ _ _ _ h => Sum.inl.inj h)]
        simp [Coeff, h1, W]
      rw [hsum_phi1]
      have hphi1_0 : phi1 p (0 : Fin 3 → ZMod p) = ![1, 0, 0, 0] := by
        funext i; fin_cases i
        · dsimp only; exact coeff3_zero_zero_zero (0 : Fin 3 → ZMod p)
        · dsimp only; exact coeff3_unit_0 (0 : Fin 3 → ZMod p)
        · dsimp only; exact coeff3_unit_1 (0 : Fin 3 → ZMod p)
        · dsimp only; exact coeff3_unit_2 (0 : Fin 3 → ZMod p)
      have hphi1_0_0 : phi1 p (0 : Fin 3 → ZMod p) 0 = 1 := by rw [hphi1_0]; rfl
      have hphi1_0_1 : phi1 p (0 : Fin 3 → ZMod p) 1 = 0 := by rw [hphi1_0]; rfl
      have hphi1_0_2 : phi1 p (0 : Fin 3 → ZMod p) 2 = 0 := by rw [hphi1_0]; rfl
      have hphi1_0_3 : phi1 p (0 : Fin 3 → ZMod p) 3 = 0 := by rw [hphi1_0]; rfl
      funext i; fin_cases i
      · change (1 - ∑ x ∈ I_lin ⟨j.val, h1⟩, c_lin ⟨j.val, h1⟩ x) * phi1 p 0 0 +
          (∑ x ∈ I_lin ⟨j.val, h1⟩, c_lin ⟨j.val, h1⟩ x • phi1 p (S x)) 0 = phi1 p a 0
        rw [hphi1_0_0, mul_one, Finset.sum_apply]
        simp only [Pi.smul_apply, smul_eq_mul, phi1, Matrix.cons_val_zero, coeff3_zero_zero_zero, mul_one]
        ring
      · change (1 - ∑ x ∈ I_lin ⟨j.val, h1⟩, c_lin ⟨j.val, h1⟩ x) * phi1 p 0 1 +
          (∑ x ∈ I_lin ⟨j.val, h1⟩, c_lin ⟨j.val, h1⟩ x • phi1 p (S x)) 1 = phi1 p a 1
        rw [hphi1_0_1, mul_zero, zero_add, Finset.sum_apply]
        have hc0 := congrFun (hc_lin ⟨j.val, h1⟩) 0
        rw [Finset.sum_apply] at hc0
        simpa [Pi.smul_apply, smul_eq_mul, phi1, coeff3_unit_0] using hc0
      · change (1 - ∑ x ∈ I_lin ⟨j.val, h1⟩, c_lin ⟨j.val, h1⟩ x) * phi1 p 0 2 +
          (∑ x ∈ I_lin ⟨j.val, h1⟩, c_lin ⟨j.val, h1⟩ x • phi1 p (S x)) 2 = phi1 p a 2
        rw [hphi1_0_2, mul_zero, zero_add, Finset.sum_apply]
        have hc1 := congrFun (hc_lin ⟨j.val, h1⟩) 1
        rw [Finset.sum_apply] at hc1
        simpa [Pi.smul_apply, smul_eq_mul, phi1, coeff3_unit_1] using hc1
      · change (1 - ∑ x ∈ I_lin ⟨j.val, h1⟩, c_lin ⟨j.val, h1⟩ x) * phi1 p 0 3 +
          (∑ x ∈ I_lin ⟨j.val, h1⟩, c_lin ⟨j.val, h1⟩ x • phi1 p (S x)) 3 = phi1 p a 3
        rw [hphi1_0_3, mul_zero, zero_add, Finset.sum_apply]
        have hc2 := congrFun (hc_lin ⟨j.val, h1⟩) 2
        rw [Finset.sum_apply] at hc2
        simpa [Pi.smul_apply, smul_eq_mul, phi1, coeff3_unit_2] using hc2
    · have hdeg : deg j = 3 := by simp [deg, h1]
      rw [hdeg]
      by_cases h2 : j.val < M + L
      · apply block_sub_single_mem_pow3 p (Blk j) (Coeff j) W a
        apply phi2_eq_implies_degLt3_3 p (Blk j) (Coeff j) W a
        simp only [Blk, h1, h2, ↓reduceDIte]
        rw [Finset.sum_image (fun _ _ _ _ h => Sum.inl.inj h)]
        simpa [Coeff, h1, h2, W] using hc_quad ⟨j.val - M, by omega⟩
      · have hjZ : j ∈ Z := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
        rw [hZ_eq j hjZ, sub_self]
        exact Submodule.zero_mem _
  have hD : ∀ C : Finset (Fin (2 * p - 1)), C.card = p → Disjoint C Z →
      3 * p - M ≤ ∑ j ∈ C, deg j := by
    intro C hCcard _
    let C1 := C.filter fun j => j.val < M
    let C2 := C.filter fun j => ¬ (j.val < M)
    have hC1_le : C1.card ≤ M := by
      have hsub : C1 ⊆ Finset.univ.filter fun j : Fin (2 * p - 1) => j.val < M :=
        Finset.filter_subset_filter _ (Finset.subset_univ C)
      have hcard_lt : (Finset.univ.filter fun j : Fin (2 * p - 1) => j.val < M).card = M := by
        have hbij : (Finset.univ.filter fun j : Fin (2 * p - 1) => j.val < M) =
            Finset.univ.image (fun m : Fin M => (⟨m.val, by omega⟩ : Fin (2 * p - 1))) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
          constructor
          · intro hj; exact ⟨⟨j.val, hj⟩, Fin.ext rfl⟩
          · rintro ⟨m, rfl⟩; exact m.isLt
        rw [hbij, Finset.card_image_of_injective _ (fun a b h => Fin.ext (by simpa using congrArg Fin.val h))]
        simp
      exact (Finset.card_le_card hsub).trans (le_of_eq hcard_lt)
    have hsplit : ∑ j ∈ C, deg j = 2 * C1.card + 3 * C2.card := by
      have hpart : C = C1 ∪ C2 := (Finset.filter_union_filter_not_eq _ C).symm
      have hdisj : Disjoint C1 C2 := Finset.disjoint_filter_filter_not C C _
      conv_lhs => rw [hpart]
      rw [Finset.sum_union hdisj]
      have h1 : ∑ j ∈ C1, deg j = 2 * C1.card := by
        calc ∑ j ∈ C1, deg j
          _ = ∑ _j ∈ C1, 2 := Finset.sum_congr rfl fun j hj => by simp [deg, (Finset.mem_filter.mp hj).2]
          _ = 2 * C1.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      have h2 : ∑ j ∈ C2, deg j = 3 * C2.card := by
        calc ∑ j ∈ C2, deg j
          _ = ∑ _j ∈ C2, 3 := Finset.sum_congr rfl fun j hj => by simp [deg, (Finset.mem_filter.mp hj).2]
          _ = 3 * C2.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      rw [h1, h2]
    have hCsum : C1.card + C2.card = p := by
      have hpart : C = C1 ∪ C2 := (Finset.filter_union_filter_not_eq _ C).symm
      have hdisj : Disjoint C1 C2 := Finset.disjoint_filter_filter_not C C _
      have h1 : C.card = C1.card + C2.card := by rw [← Finset.card_union_of_disjoint hdisj, ← hpart]
      omega
    omega
  have hEmem : elemSymm p F_alg - 1 ∈ (augIdeal p p 3) ^ (3 * p - M) :=
    elemSymm_p_sub_one_mem_multi a F_alg deg Z hη hZ_eq hD
  exact ep_finish_contradiction S hno hM_lt (by omega) P_blk P_c hPdisj hPmem
    Blk Coeff hBlk_disj hBPdisj hEmem

end DavenportC53
