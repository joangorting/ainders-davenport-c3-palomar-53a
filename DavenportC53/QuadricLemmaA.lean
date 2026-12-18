/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.
Matroid-union and quadric-geometry reserve-descent assembly for `p = 11` (and reusable general
odd-prime reserve-descent engine for `p = 7`). `Reserve143` is our internal name for this
matroid-union reserve-descent argument yielding `A(11) = 55` and hence the `461/142` bound at
`n = 143`:
  - `sLeConstant_eleven_14_le : sLeConstant 14 (Fin 3 → ZMod 11) ≤ 141`
  - `sLeConstant_eleven_15_le : sLeConstant 15 (Fin 3 → ZMod 11) ≤ 127`
  - `kDavenport_eleven_linear_55 : ∀ k, 10 ≤ k → kDavenport k (Fin 3 → ZMod 11) ≤ 11 * k + 55`
    (`A(11) = 55`, `c(11) = 35`).
-/
module

public import DavenportC53.LemmaAEleven
public import DavenportC53.SmallPrimes

@[expose] public section

namespace DavenportC53

/-! ### Part 1: General Odd-Prime Matroid-Union + Quadric Reserve-Descent Engine -/

section GeneralReserveEngine

variable {p : ℕ} [Fact p.Prime]

/-- Helper: extract coordinate weights `w : Fin 3 → ZMod p` of a nonzero linear functional `φ`. -/
lemma linearMap_eq_dot (φ : (Fin 3 → ZMod p) →ₗ[ZMod p] ZMod p) :
    ∀ v : Fin 3 → ZMod p, φ v = ∑ j : Fin 3, φ (Pi.single j 1) * v j := by
  intro v
  have hv : v = ∑ j : Fin 3, v j • Pi.single j 1 := by
    funext i; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  rw [map_sum]
  apply Finset.sum_congr rfl; intro j _
  rw [map_smul, smul_eq_mul, mul_comm]

/-- Helper: no zero-sum of length `≤ p + r` implies every single value occurs `≤ p - 1` times. -/
lemma card_point_le_of_no_zeroSum {N r : ℕ}
    (S : Fin N → Fin 3 → ZMod p) (hno : ¬ HasBoundedZeroSum (p + r) S)
    (Y : Finset (Fin N)) (v : Fin 3 → ZMod p) :
    (Y.filter fun x => S x = v).card ≤ p - 1 := by
  by_contra hgt; push Not at hgt
  have hp : 1 ≤ p := (Fact.out : p.Prime).one_le
  obtain ⟨I, hIsub, hIcard⟩ := Finset.exists_subset_card_eq (show p ≤ (Y.filter fun x => S x = v).card by omega)
  have hIne : I.Nonempty := Finset.card_pos.mp (by omega)
  have hIsum : ∑ x ∈ I, S x = 0 := by
    calc ∑ x ∈ I, S x = ∑ _x ∈ I, v := Finset.sum_congr rfl fun x hx => (Finset.mem_filter.mp (hIsub hx)).2
      _ = p • v := by rw [Finset.sum_const, hIcard]
      _ = 0 := by funext i; simp [nsmul_eq_mul]
  exact hno ⟨I, hIne, by omega, hIsum⟩

/-- Every affine hyperplane contains at most `4 * p - 4` indices of `R` (Reiher's theorem). -/
lemma card_affine_plane_le_of_no_zeroSum {N r : ℕ}
    (S : Fin N → Fin 3 → ZMod p) (hno : ¬ HasBoundedZeroSum (p + r) S)
    (R : Finset (Fin N)) (φ : (Fin 3 → ZMod p) →ₗ[ZMod p] ZMod p) (c : ZMod p) (hφ : φ ≠ 0) :
    (R.filter fun x => φ (S x) = c).card ≤ 4 * p - 4 := by
  set F := R.filter fun x => φ (S x) = c
  by_contra hgt; push Not at hgt
  let w : Fin 3 → ZMod p := fun j => φ (Pi.single j 1)
  have hw : w ≠ 0 := by
    intro h0; apply hφ; apply LinearMap.ext; intro v; rw [linearMap_eq_dot φ v]
    have : ∀ j, φ (Pi.single j 1) = 0 := fun j => congrFun h0 j
    simp [this]
  obtain ⟨e⟩ : Nonempty (Fin F.card ≃ F) := ⟨(Fintype.equivFinOfCardEq (by simp)).symm⟩
  let S' : Fin F.card → Fin 3 → ZMod p := fun i => S (e i).val
  have hplane : ∀ i : Fin F.card, ∑ j : Fin 3, w j * S' i j = c := fun i => by
    rw [← linearMap_eq_dot φ (S' i)]
    exact (Finset.mem_filter.mp (e i).property).2
  obtain ⟨J, hJcard, hJsum⟩ := hasExactZeroSum_of_affine_plane p S' w hw c hplane (by omega)
  let I : Finset (Fin N) := J.image fun i => (e i).val
  have hIcard : I.card = p := by
    rw [Finset.card_image_of_injective J (fun _ _ h => e.injective (Subtype.ext h)), hJcard]
  have hIne : I.Nonempty := Finset.card_pos.mp (by have := (Fact.out : p.Prime).pos; omega)
  have hIsum : ∑ x ∈ I, S x = 0 := by
    rw [Finset.sum_image (fun _ _ _ _ h => e.injective (Subtype.ext h))]; exact hJsum
  exact hno ⟨I, hIne, by omega, hIsum⟩

/-- Every linear plane contains at most `3 * p - 3` indices (Reiher's `η(C_p^2)` theorem). -/
lemma card_linear_plane_le_of_no_zeroSum {N r : ℕ}
    (S : Fin N → Fin 3 → ZMod p) (hno : ¬ HasBoundedZeroSum (p + r) S)
    (X : Finset (Fin N)) (φ : (Fin 3 → ZMod p) →ₗ[ZMod p] ZMod p) (hφ : φ ≠ 0)
    (hX : ∀ x ∈ X, φ (S x) = 0) :
    X.card ≤ 3 * p - 3 := by
  by_contra hgt; push Not at hgt
  let w : Fin 3 → ZMod p := fun j => φ (Pi.single j 1)
  have hw : w ≠ 0 := by
    intro h0; apply hφ; apply LinearMap.ext; intro v; rw [linearMap_eq_dot φ v]
    have : ∀ j, φ (Pi.single j 1) = 0 := fun j => congrFun h0 j
    simp [this]
  obtain ⟨e⟩ : Nonempty (Fin X.card ≃ X) := ⟨(Fintype.equivFinOfCardEq (by simp)).symm⟩
  let S' : Fin X.card → Fin 3 → ZMod p := fun i => S (e i).val
  have hplane : ∀ i : Fin X.card, ∑ j : Fin 3, w j * S' i j = 0 := fun i => by
    rw [← linearMap_eq_dot φ (S' i)]
    exact hX (e i).val (e i).property
  obtain ⟨J, hJne, hJle, hJsum⟩ := hasBoundedZeroSum_of_linear_plane p S' w hw hplane (by omega)
  let I : Finset (Fin N) := J.image fun i => (e i).val
  have hIcard : I.card = J.card := Finset.card_image_of_injective J (fun _ _ h => e.injective (Subtype.ext h))
  have hIne : I.Nonempty := hJne.image _
  have hIsum : ∑ x ∈ I, S x = 0 := by
    rw [Finset.sum_image (fun _ _ _ _ h => e.injective (Subtype.ext h))]; exact hJsum
  exact hno ⟨I, hIne, by omega, hIsum⟩

/-- Every 1D linear line contains at most `p - 1` indices (direct prefix-sum pigeonhole in `ZMod p`). -/
lemma card_line_le_of_no_zeroSum {N r : ℕ}
    (S : Fin N → Fin 3 → ZMod p) (hno : ¬ HasBoundedZeroSum (p + r) S)
    (X : Finset (Fin N)) (hX : hRank p S X ≤ 1) :
    X.card ≤ p - 1 := by
  by_cases hX0 : X = ∅
  · simp [hX0]
  have hne : X.Nonempty := Finset.nonempty_iff_ne_empty.mpr hX0
  obtain ⟨x₀, hx₀⟩ := hne
  have hx₀_ne : S x₀ ≠ 0 := fun h0 => hno ⟨{x₀}, ⟨x₀, Finset.mem_singleton_self _⟩,
    by have := (Fact.out : p.Prime).two_le; simp; omega, by simpa using h0⟩
  have hcol : ∀ x ∈ X, ∃ c : ZMod p, S x = c • S x₀ := by
    intro x hx
    have hsub : Submodule.span (ZMod p) ({S x₀} : Set (Fin 3 → ZMod p)) ≤
        Submodule.span (ZMod p) (S '' (X : Set (Fin N))) := by
      rw [Submodule.span_le]; rintro _ rfl; exact Submodule.subset_span ⟨x₀, hx₀, rfl⟩
    have hdim1 : Module.finrank (ZMod p) (Submodule.span (ZMod p) ({S x₀} : Set (Fin 3 → ZMod p))) = 1 :=
      finrank_span_singleton hx₀_ne
    have hdim_le : Module.finrank (ZMod p) (Submodule.span (ZMod p) (S '' (X : Set (Fin N)))) ≤ 1 := hX
    have heq := Submodule.eq_of_le_of_finrank_eq hsub (by have := Submodule.finrank_mono hsub; omega)
    have hmem : S x ∈ Submodule.span (ZMod p) ({S x₀} : Set (Fin 3 → ZMod p)) := by
      rw [heq]; exact Submodule.subset_span ⟨x, hx, rfl⟩
    rw [Submodule.mem_span_singleton] at hmem
    obtain ⟨c, hc⟩ := hmem
    exact ⟨c, hc.symm⟩
  by_contra hgt; push Not at hgt
  choose c hc using hcol
  let c' : Fin N → ZMod p := fun x => if hx : x ∈ X then c x hx else 0
  have hXc' : ∀ x ∈ X, S x = c' x • S x₀ := fun x hx => by
    dsimp only [c']; split_ifs; exact hc x hx
  -- Take a p-element subset Y ⊆ X and apply pigeonhole on its p + 1 prefix sums in ZMod p!
  obtain ⟨Y, hYX, hYcard⟩ := Finset.exists_subset_card_eq (show p ≤ X.card by omega)
  obtain ⟨e⟩ : Nonempty (Fin p ≃ Y) := ⟨(Fintype.equivFinOfCardEq (by simp [hYcard])).symm⟩
  let seq : Fin p → ZMod p := fun j => c' (e j).val
  let psum : Fin (p + 1) → ZMod p := fun k =>
    ∑ j ∈ (Finset.univ : Finset (Fin p)).filter (fun j => j.val < k.val), seq j
  have hnotinj : ¬ Function.Injective psum := by
    intro hinj
    have := Fintype.card_le_of_injective psum hinj
    rw [Fintype.card_fin, ZMod.card] at this; omega
  rw [Function.Injective] at hnotinj; push Not at hnotinj
  obtain ⟨k₁, k₂, hpeq, hkne⟩ := hnotinj
  wlog hlt_k : k₁.val < k₂.val generalizing k₁ k₂
  · exact this k₂ k₁ hpeq.symm hkne.symm (by omega)
  let K : Finset (Fin p) := (Finset.univ : Finset (Fin p)).filter fun j => k₁.val ≤ j.val ∧ j.val < k₂.val
  have hKne : K.Nonempty := ⟨⟨k₁.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, hlt_k⟩⟩
  have hKle : K.card ≤ p := (Finset.card_le_univ K).trans (by simp)
  have hKsum : ∑ j ∈ K, seq j = 0 := by
    have hsplit : ((Finset.univ : Finset (Fin p)).filter (fun j => j.val < k₂.val)) =
        ((Finset.univ : Finset (Fin p)).filter (fun j => j.val < k₁.val)) ∪ K := by
      ext j; simp only [K, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    have hdisj : Disjoint ((Finset.univ : Finset (Fin p)).filter (fun j => j.val < k₁.val)) K := by
      rw [Finset.disjoint_left]; intro j h1 h2
      have a := (Finset.mem_filter.mp h1).2; have b := (Finset.mem_filter.mp h2).2; omega
    have hsum2 : psum k₂ = psum k₁ + ∑ j ∈ K, seq j := by
      dsimp only [psum]; rw [hsplit, Finset.sum_union hdisj]
    linear_combination hsum2.symm.trans hpeq.symm
  let I : Finset (Fin N) := K.image fun j => (e j).val
  have hIcard : I.card = K.card := Finset.card_image_of_injective K (fun _ _ h => e.injective (Subtype.ext h))
  have hIne : I.Nonempty := hKne.image _
  have hIsum : ∑ x ∈ I, S x = 0 := by
    rw [Finset.sum_image (fun _ _ _ _ h => e.injective (Subtype.ext h))]
    have h1 : ∀ j ∈ K, S (e j).val = seq j • S x₀ := fun j _ => hXc' (e j).val (hYX (e j).property)
    rw [Finset.sum_congr rfl h1, ← Finset.sum_smul, hKsum, zero_smul]
  exact hno ⟨I, hIne, by omega, hIsum⟩

/-- Unified `hlow` check for `reserve_descent_exists_packing`:
Whenever `M + L + z = 2 * p - 1`, `2 * z ≤ p + 1`, and `hno : ¬ HasBoundedZeroSum (p + r) S`,
every `X ⊆ R` with `hRank p S X < 3` has `deficiency p M L S X ≤ 0`. -/
lemma hlow_of_no_zeroSum {N r M L z : ℕ}
    (S : Fin N → Fin 3 → ZMod p) (hno : ¬ HasBoundedZeroSum (p + r) S)
    (hMLz : M + L + z = 2 * p - 1) (hzp : 2 * z ≤ p + 1)
    (R : Finset (Fin N)) :
    ∀ X ⊆ R, hRank p S X < 3 → deficiency p M L S X ≤ 0 := by
  intro X _ hh
  have hhl : hRank p S X ≤ lRank p S X := hRank_le_lRank S X
  unfold deficiency
  rcases Nat.lt_succ_iff.mp (show hRank p S X < 2 + 1 from hh) with hle2
  rcases Nat.eq_or_lt_of_le hle2 with h2 | hlt2
  · have hlt3 : Module.finrank (ZMod p) (Submodule.span (ZMod p) (S '' (X : Set (Fin N)))) < 3 := by
      change hRank p S X < 3; omega
    have h_ex_phi : ∃ φ : (Fin 3 → ZMod p) →ₗ[ZMod p] ZMod p, φ ≠ 0 ∧ ∀ x ∈ X, φ (S x) = 0 := by
      let W := Submodule.span (ZMod p) (S '' (X : Set (Fin N)))
      have hq_dim : 0 < Module.finrank (ZMod p) ((Fin 3 → ZMod p) ⧸ W) := by
        have h1 := Submodule.finrank_quotient_add_finrank W
        rw [Module.finrank_fin_fun] at h1; have hWlt : Module.finrank (ZMod p) W < 3 := hlt3; omega
      let bQ := Module.finBasis (ZMod p) ((Fin 3 → ZMod p) ⧸ W)
      let idx0 : Fin (Module.finrank (ZMod p) ((Fin 3 → ZMod p) ⧸ W)) := ⟨0, hq_dim⟩
      let ψ : ((Fin 3 → ZMod p) ⧸ W) →ₗ[ZMod p] ZMod p :=
        (LinearMap.proj idx0).comp bQ.equivFun.toLinearMap
      let φ : (Fin 3 → ZMod p) →ₗ[ZMod p] ZMod p := ψ.comp W.mkQ
      refine ⟨φ, ?_, fun x hx => ?_⟩
      · intro h0
        obtain ⟨u, hu⟩ := Submodule.mkQ_surjective W (bQ idx0)
        have h1 : φ u = 0 := by rw [h0]; rfl
        have h2' : ψ (bQ idx0) = 1 := by simp [ψ, bQ.equivFun_self]
        rw [show φ u = ψ (bQ idx0) from by simp [φ, hu]] at h1
        exact one_ne_zero (h2'.symm.trans h1)
      · have hmem : S x ∈ W := Submodule.subset_span ⟨x, hx, rfl⟩
        simp [φ, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero W).mpr hmem]
    obtain ⟨φ, hφ, hXφ⟩ := h_ex_phi
    have hXle := card_linear_plane_le_of_no_zeroSum S hno X φ hφ hXφ
    have hM2 : (M : ℤ) * (hRank p S X : ℤ) = 2 * (M : ℤ) := by rw [h2]; ring
    have hL2 : 2 * (L : ℤ) ≤ (L : ℤ) * (lRank p S X : ℤ) := by
      have : (2 : ℤ) ≤ (lRank p S X : ℤ) := by exact_mod_cast (h2 ▸ hhl)
      nlinarith
    omega
  · by_cases hX0 : X = ∅
    · subst hX0
      have hh0 : hRank p S ∅ = 0 := by simp [hRank, matroidRank]
      have hl0 : lRank p S ∅ = 0 := by simp [lRank, matroidRank]
      simp [hh0, hl0]
    · have hne : X.Nonempty := Finset.nonempty_iff_ne_empty.mpr hX0
      obtain ⟨x₀, hx₀⟩ := hne
      have hx₀_ne : S x₀ ≠ 0 := fun h0 => hno ⟨{x₀}, ⟨x₀, Finset.mem_singleton_self _⟩,
        by have := (Fact.out : p.Prime).two_le; simp; omega, by simpa using h0⟩
      have h1_le : 1 ≤ hRank p S X := by
        have hsub : Submodule.span (ZMod p) ({S x₀} : Set (Fin 3 → ZMod p)) ≤
            Submodule.span (ZMod p) (S '' (X : Set (Fin N))) := by
          rw [Submodule.span_le]; rintro _ rfl; exact Submodule.subset_span ⟨x₀, hx₀, rfl⟩
        have := Submodule.finrank_mono hsub
        rw [finrank_span_singleton hx₀_ne] at this; exact this
      have hXle := card_line_le_of_no_zeroSum S hno X (by omega)
      have hM1 : (M : ℤ) ≤ (M : ℤ) * (hRank p S X : ℤ) := by
        have : (1 : ℤ) ≤ (hRank p S X : ℤ) := by exact_mod_cast h1_le
        nlinarith
      have hL1 : (L : ℤ) ≤ (L : ℤ) * (lRank p S X : ℤ) := by
        have : (1 : ℤ) ≤ (lRank p S X : ℤ) := by exact_mod_cast (h1_le.trans hhl)
        nlinarith
      omega

/-- Helper: given any `v₀ ∉ W` in a finite-dimensional `ZMod p`-vector space `Fin d → ZMod p`,
there exists a linear functional `ψ : (Fin d → ZMod p) →ₗ ZMod p` with `ψ v₀ = 1` and `ψ|_W = 0`. -/
lemma exists_dual_eq_one_of_notMem {d : ℕ} (W : Submodule (ZMod p) (Fin d → ZMod p))
    {v₀ : Fin d → ZMod p} (hv₀ : v₀ ∉ W) :
    ∃ ψ : (Fin d → ZMod p) →ₗ[ZMod p] ZMod p, ψ v₀ = 1 ∧ ∀ v ∈ W, ψ v = 0 := by
  let q0 : (Fin d → ZMod p) ⧸ W := W.mkQ v₀
  have hq0 : q0 ≠ 0 := fun h => hv₀ ((Submodule.Quotient.mk_eq_zero W).mp h)
  let bQ := Module.finBasis (ZMod p) ((Fin d → ZMod p) ⧸ W)
  have ⟨idx, hidx⟩ : ∃ idx, bQ.equivFun q0 idx ≠ 0 := by
    by_contra hall; push Not at hall
    exact hq0 (bQ.equivFun.injective (by rw [map_zero]; exact funext hall))
  let ψQ : ((Fin d → ZMod p) ⧸ W) →ₗ[ZMod p] ZMod p :=
    (bQ.equivFun q0 idx)⁻¹ • ((LinearMap.proj idx).comp bQ.equivFun.toLinearMap)
  refine ⟨ψQ.comp W.mkQ, ?_, fun v hv => ?_⟩
  · change (bQ.equivFun q0 idx)⁻¹ * (bQ.equivFun q0 idx) = 1
    exact inv_mul_cancel₀ hidx
  · simp [ψQ, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero W).mpr hv]

/-- If `phi2 p 0 ∉ span(phi2 '' R)`, there exists `w : Fin 10 → ZMod p` such that
`Q := quadFormOfDual p w` has `Q.q0 = 1`, `∀ x ∈ R, Q.eval (S x) = 0`, and `lRank p S R ≤ 9`. -/
lemma exists_dual_quadForm_of_not_mem_phi2 {α : Type*} [DecidableEq α] (hp3 : 3 ≤ p)
    (S : α → Fin 3 → ZMod p) (R : Finset α)
    (hnot : phi2 p 0 ∉ Submodule.span (ZMod p) (Set.range fun x : R => phi2 p (S x.val))) :
    lRank p S R ≤ 9 ∧ ∃ w : Fin 10 → ZMod p,
      (quadFormOfDual p w).q0 = 1 ∧ ∀ x ∈ R, (quadFormOfDual p w).eval (S x) = 0 := by
  let V := Submodule.span (ZMod p) ((fun a => phi2 p (S a)) '' (R : Set α))
  have hnotV : phi2 p 0 ∉ V := by
    have hrange_eq : Set.range (fun x : R => phi2 p (S x.val)) = (fun a => phi2 p (S a)) '' (R : Set α) := by
      ext v; simp
    dsimp only [V]; rwa [← hrange_eq]
  have hV_ne_top : V ≠ ⊤ := fun htop => hnotV (by rw [htop]; trivial)
  have hV_lt10 : Module.finrank (ZMod p) V < 10 := by
    have hle := Submodule.finrank_le V
    rw [Module.finrank_fin_fun] at hle
    by_contra hge; push Not at hge
    exact hV_ne_top (Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_fin_fun]; omega))
  obtain ⟨ψ, hψ_phi0, hψ_V⟩ := exists_dual_eq_one_of_notMem V hnotV
  let w : Fin 10 → ZMod p := fun i => ψ (Pi.single i 1)
  have hψ_eq : ∀ v : Fin 10 → ZMod p, ψ v = ∑ i : Fin 10, w i * v i := fun v => by
    have hv : v = ∑ i : Fin 10, v i • Pi.single i 1 := by
      funext j; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hv]
    rw [map_sum]
    apply Finset.sum_congr rfl; intro i _
    rw [map_smul, smul_eq_mul, mul_comm]
  have hq0_eq : (quadFormOfDual p w).q0 = 1 := by
    have h1 := hψ_phi0
    rw [hψ_eq] at h1
    have h0 : quadEval p w 0 = 1 := h1
    rw [← quadFormOfDual_eval hp3 w 0] at h0
    simpa [QuadForm.eval] using h0
  refine ⟨by change Module.finrank (ZMod p) V ≤ 9; omega, w, hq0_eq, fun x hx => ?_⟩
  rw [quadFormOfDual_eval hp3 w (S x)]
  change ∑ i : Fin 10, w i * phi2 p (S x) i = 0
  rw [← hψ_eq]
  exact hψ_V _ (Submodule.subset_span ⟨x, hx, rfl⟩)

/-- If `Q = quadFormOfDual p w` vanishes on `Y` and `lRank p S Y ≤ 8`, there exists a SECOND
quadric `Q₂ : QuadForm p` vanishing on `Y` that is linearly independent of `Q`. -/
lemma exists_indep_quadForm_of_lRank_le_eight {α : Type*} [DecidableEq α] (hp3 : 3 ≤ p)
    (S : α → Fin 3 → ZMod p) (Y : Finset α)
    (w : Fin 10 → ZMod p) (hYQ : ∀ x ∈ Y, (quadFormOfDual p w).eval (S x) = 0)
    (hlY : lRank p S Y ≤ 8) :
    ∃ Q₂ : QuadForm p, (∀ x ∈ Y, Q₂.eval (S x) = 0) ∧
      ∀ c : ZMod p, ∃ x : Fin 3 → ZMod p, Q₂.eval x ≠ c * (quadFormOfDual p w).eval x := by
  classical
  let V := Submodule.span (ZMod p) ((fun a => phi2 p (S a)) '' (Y : Set α))
  let bV := Module.finBasis (ZMod p) V
  let evalMap : (Fin 10 → ZMod p) →ₗ[ZMod p] (Fin (Module.finrank (ZMod p) V) → ZMod p) :=
    { toFun := fun u k => ∑ i : Fin 10, u i * (bV k).val i
      map_add' := fun u₁ u₂ => by funext k; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c u => by funext k; simp [Finset.mul_sum, mul_assoc] }
  have hker_ge2 : 2 ≤ Module.finrank (ZMod p) (LinearMap.ker evalMap) := by
    have hrn := LinearMap.finrank_range_add_finrank_ker evalMap
    rw [Module.finrank_fin_fun] at hrn
    have hrg := Submodule.finrank_le (LinearMap.range evalMap)
    rw [Module.finrank_fin_fun] at hrg
    have hVle8 : Module.finrank (ZMod p) V ≤ 8 := hlY
    omega
  have hw_ker : w ∈ LinearMap.ker evalMap := by
    rw [LinearMap.mem_ker]; funext k
    have hmem : (bV k).val ∈ V := (bV k).property
    let ψ : (Fin 10 → ZMod p) →ₗ[ZMod p] ZMod p :=
      { toFun := fun v => ∑ i : Fin 10, w i * v i
        map_add' := fun a b => by simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun c a => by simp [Finset.mul_sum, mul_left_comm] }
    have hV_le : V ≤ LinearMap.ker ψ := by
      rw [Submodule.span_le]; rintro _ ⟨x, hx, rfl⟩
      change ψ (phi2 p (S x)) = 0
      have h0 := hYQ x hx; rw [quadFormOfDual_eval hp3] at h0; exact h0
    exact LinearMap.mem_ker.mp (hV_le hmem)
  obtain ⟨w₂_sub, hw₂_not⟩ : ∃ u : LinearMap.ker evalMap,
      u ∉ Submodule.span (ZMod p) ({⟨w, hw_ker⟩} : Set (LinearMap.ker evalMap)) := by
    by_contra h; push Not at h
    have htop : Submodule.span (ZMod p) ({⟨w, hw_ker⟩} : Set (LinearMap.ker evalMap)) = ⊤ :=
      Submodule.eq_top_iff'.mpr h
    have hle := finrank_span_le_card (R := ZMod p) ({⟨w, hw_ker⟩} : Set (LinearMap.ker evalMap))
    rw [htop, finrank_top] at hle
    have hc : ({⟨w, hw_ker⟩} : Set (LinearMap.ker evalMap)).toFinset.card ≤ 1 := by simp
    have hle1 : Module.finrank (ZMod p) (LinearMap.ker evalMap) ≤ 1 := hle.trans hc
    omega
  let w₂ : Fin 10 → ZMod p := w₂_sub.val
  have hw₂_eval : ∀ x ∈ Y, (quadFormOfDual p w₂).eval (S x) = 0 := by
    intro x hx
    rw [quadFormOfDual_eval hp3]
    have hmem : phi2 p (S x) ∈ V := Submodule.subset_span ⟨x, hx, rfl⟩
    let v : V := ⟨phi2 p (S x), hmem⟩
    have hv_rep := bV.sum_repr v
    have hval : phi2 p (S x) = ∑ k, bV.repr v k • (bV k).val := by
      have h1 : (∑ k, bV.repr v k • bV k).val = phi2 p (S x) := congrArg Subtype.val hv_rep
      simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower] at h1
      exact h1.symm
    change ∑ i : Fin 10, w₂ i * phi2 p (S x) i = 0
    rw [hval]
    simp_rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero; intro k _
    have hk := congrFun (LinearMap.mem_ker.mp w₂_sub.property) k
    simp only [evalMap, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at hk
    have hfact : ∑ i : Fin 10, w₂ i * (bV.repr v k * (bV k).val i) =
        bV.repr v k * ∑ i : Fin 10, w₂ i * (bV k).val i := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
    rw [hfact, hk, mul_zero]
  refine ⟨quadFormOfDual p w₂, hw₂_eval, fun c => ?_⟩
  by_contra hprop; push Not at hprop
  have hdiff0 : ∀ x : Fin 3 → ZMod p, (quadFormOfDual p (w₂ - c • w)).eval x = 0 := by
    intro x
    rw [quadFormOfDual_eval hp3]
    have hlin : quadEval p (w₂ - c • w) x = quadEval p w₂ x - c * quadEval p w x := by
      unfold quadEval; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_mul,
        Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]
    rw [hlin, ← quadFormOfDual_eval hp3 w₂ x, ← quadFormOfDual_eval hp3 w x, hprop x, sub_self]
  let Qd := quadFormOfDual p (w₂ - c • w)
  have h2 : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod hp3
  have hq0 : Qd.q0 = 0 := by have := hdiff0 0; simpa [QuadForm.eval] using this
  have hA_diag : ∀ i : Fin 3, Qd.A i i = 0 ∧ Qd.b i = 0 := by
    intro i
    have hp1 := hdiff0 (Pi.single i 1)
    have hm1 := hdiff0 (Pi.single i (-1))
    have hcalc : ∀ t : ZMod p, Qd.eval (Pi.single i t) = Qd.b i * t + Qd.A i i * t * t := by
      intro t
      unfold QuadForm.eval; rw [hq0, zero_add]
      have h1 : ∑ j : Fin 3, Qd.b j * (Pi.single i t : Fin 3 → ZMod p) j = Qd.b i * t := by
        rw [Finset.sum_eq_single i]; · simp
        · intro j _ hji; simp [Pi.single_eq_of_ne hji]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      have h2' : ∑ j : Fin 3, ∑ k : Fin 3, Qd.A j k * (Pi.single i t : Fin 3 → ZMod p) j * (Pi.single i t : Fin 3 → ZMod p) k = Qd.A i i * t * t := by
        rw [Finset.sum_eq_single i]
        · rw [Finset.sum_eq_single i]; · simp
          · intro k _ hki; simp [Pi.single_eq_of_ne hki]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        · intro j _ hji; simp [Pi.single_eq_of_ne hji]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      rw [h1, h2']
    rw [hcalc 1] at hp1; rw [hcalc (-1)] at hm1
    have hA : Qd.A i i = 0 := (mul_eq_zero.mp (show 2 * Qd.A i i = 0 by linear_combination hp1 + hm1)).resolve_left h2
    have hb : Qd.b i = 0 := (mul_eq_zero.mp (show 2 * Qd.b i = 0 by linear_combination hp1 - hm1)).resolve_left h2
    exact ⟨hA, hb⟩
  have hA_off : ∀ i j : Fin 3, i ≠ j → Qd.A i j = 0 := by
    intro i j hij
    have h1 := hdiff0 (Pi.single i 1 + Pi.single j 1)
    have heval : Qd.eval (Pi.single i 1 + Pi.single j 1) = 2 * Qd.A i j := by
      unfold QuadForm.eval; rw [hq0, zero_add]
      have hlin : ∑ k : Fin 3, Qd.b k * ((Pi.single i 1 + Pi.single j 1 : Fin 3 → ZMod p)) k = 0 := by
        apply Finset.sum_eq_zero; intro k _; rw [(hA_diag k).2, zero_mul]
      rw [hlin, zero_add]
      have h00 := (hA_diag 0).1; have h11 := (hA_diag 1).1; have h22 := (hA_diag 2).1
      have hsym := Qd.symm
      match i, j with
      | 0, 0 | 1, 1 | 2, 2 => exact absurd rfl hij
      | 0, 1 => simp [Fin.sum_univ_three, h00, h11, hsym 1 0]; ring
      | 1, 0 => simp [Fin.sum_univ_three, h00, h11, hsym 0 1]; ring
      | 0, 2 => simp [Fin.sum_univ_three, h00, h22, hsym 2 0]; ring
      | 2, 0 => simp [Fin.sum_univ_three, h00, h22, hsym 0 2]; ring
      | 1, 2 => simp [Fin.sum_univ_three, h11, h22, hsym 2 1]; ring
      | 2, 1 => simp [Fin.sum_univ_three, h11, h22, hsym 1 2]; ring
    rw [heval] at h1
    exact (mul_eq_zero.mp h1).resolve_left h2
  have hQd_zero : Qd = quadFormOfDual p 0 := by
    have hq0' : Qd.q0 = (quadFormOfDual p 0).q0 := by simpa [quadFormOfDual] using hq0
    have hb' : Qd.b = (quadFormOfDual p 0).b := by
      funext i; rw [(hA_diag i).2]; match i with
      | 0 => simp [quadFormOfDual]
      | 1 => simp [quadFormOfDual]
      | 2 => simp [quadFormOfDual]
    have hA' : Qd.A = (quadFormOfDual p 0).A := by
      funext i j
      by_cases hij : i = j
      · subst hij; rw [(hA_diag i).1]; match i with
        | 0 => simp [quadFormOfDual]
        | 1 => simp [quadFormOfDual]
        | 2 => simp [quadFormOfDual]
      · rw [hA_off i j hij]; match i, j with
        | 0, 0 | 1, 1 | 2, 2 => exact absurd rfl hij
        | 0, 1 | 1, 0 | 0, 2 | 2, 0 | 1, 2 | 2, 1 => change (0 : ZMod p) = (2 : ZMod p)⁻¹ * 0; simp
    cases hQ : Qd with | mk q0 b A symm =>
      rw [hQ] at hq0' hb' hA'
      exact (QuadForm.mk.injEq ..).mpr ⟨hq0', hb', hA'⟩
  have hw_eq : w₂ - c • w = 0 := quadFormOfDual_injective hp3 hQd_zero
  have hw₂_eq : w₂_sub = c • (⟨w, hw_ker⟩ : LinearMap.ker evalMap) := by
    apply Subtype.ext; exact sub_eq_zero.mp hw_eq
  exact hw₂_not (hw₂_eq ▸ Submodule.smul_mem _ c (Submodule.subset_span (Set.mem_singleton _)))

omit [Fact p.Prime] in
/-- Pigeonhole on fibers of `S`: if `(z - 1) * (Y.image S).card < Y.card`, then some `a` occurs
at least `z` times in `Y`. -/
lemma exists_repeated_of_card_gt_supp {α : Type*} [DecidableEq α] {z : ℕ}
    (S : α → Fin 3 → ZMod p) (Y : Finset α)
    (hgt : (z - 1) * (Y.image S).card < Y.card) :
    ∃ (B : Finset α) (a : Fin 3 → ZMod p), B ⊆ Y ∧ B.card = z ∧ ∀ x ∈ B, S x = a := by
  have hpart : Y.card = ∑ a ∈ Y.image S, (Y.filter fun x => S x = a).card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext x; simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
      constructor
      · intro hx; exact ⟨S x, ⟨x, hx, rfl⟩, hx, rfl⟩
      · rintro ⟨_, _, hx, _⟩; exact hx
    · intro a₁ _ a₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro x h1 h2; exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hex : ∃ a ∈ Y.image S, z ≤ (Y.filter fun x => S x = a).card := by
    by_contra hall; push Not at hall
    have hle : ∑ a ∈ Y.image S, (Y.filter fun x => S x = a).card ≤ (z - 1) * (Y.image S).card := by
      calc _ ≤ ∑ _a ∈ Y.image S, (z - 1) := Finset.sum_le_sum fun a ha => by have := hall a ha; omega
        _ = (Y.image S).card * (z - 1) := by simp
        _ = (z - 1) * (Y.image S).card := mul_comm _ _
    omega
  obtain ⟨a, _, ha_ge⟩ := hex
  obtain ⟨B, hBsub, hBcard⟩ := Finset.exists_subset_card_eq ha_ge
  exact ⟨B, a, hBsub.trans (Finset.filter_subset _ _), hBcard, fun x hx => (Finset.mem_filter.mp (hBsub hx)).2⟩

/-- Greedily peel `t` shortest-cardinality affine-zero-span blocks `P_0, ..., P_{t-1}` from `U`
(each of size `≤ 4`, `1 - H(P_i) ∈ J^2`). -/
lemma peel_shortest_aff_blocks {α : Type*} [DecidableEq α] (p : ℕ) [Fact p.Prime]
    (t : ℕ) (U : Finset α) (hU : 4 * p - 3 + 4 * t ≤ U.card) (S : α → Fin 3 → ZMod p) :
    (∃ I ⊆ U, I.card = p ∧ ∑ x ∈ I, S x = 0) ∨
    (∃ (P : Fin t → Finset α) (μ : Fin t → α → ZMod p) (R : Finset α),
      (∀ i, P i ⊆ U) ∧ R ⊆ U ∧ (∀ i, Disjoint (P i) R) ∧
      Pairwise (fun i j => Disjoint (P i) (P j)) ∧
      (∀ i, (P i).card ≤ 4) ∧
      R.card + ∑ i : Fin t, (P i).card = U.card ∧
      (∀ i, 1 - ∑ x ∈ P i, μ i x • AddMonoidAlgebra.single (S x) (1 : ZMod p) ∈ (augIdeal p p 3) ^ 2) ∧
      (∀ i, ∀ T ⊆ R, T.card < (P i).card →
        phi1 p 0 ∉ Submodule.span (ZMod p) (Set.range fun x : T => phi1 p (S x.val)))) := by
  classical
  induction t generalizing U with
  | zero =>
    right
    exact ⟨Fin.elim0, Fin.elim0, U, fun i => i.elim0, Finset.Subset.rfl, fun i => i.elim0,
      fun i => i.elim0, fun i => i.elim0, by simp, fun i => i.elim0, fun i => i.elim0⟩
  | succ t ih =>
    by_cases hmem : phi1 p 0 ∈ Submodule.span (ZMod p) (Set.range fun x : U => phi1 p (S x.val))
    · have hUne : U.Nonempty := Finset.card_pos.mp (by omega)
      have hex_sub : ∃ n, ∃ C : Finset α, C ⊆ U ∧ C.card = n ∧
          phi1 p 0 ∈ Submodule.span (ZMod p) (Set.range fun x : C => phi1 p (S x.val)) := by
        obtain ⟨B, hBU, _, _, hBspan⟩ :=
          peel_linear_basis U hUne (fun x => phi1 p (S x)) (fun x _ => phi1_ne_zero p (S x))
        have hsub : Submodule.span (ZMod p) (Set.range fun x : U => phi1 p (S x.val)) ≤
            Submodule.span (ZMod p) (Set.range fun x : B => phi1 p (S x.val)) := by
          rw [Submodule.span_le]; rintro _ ⟨⟨u, hu⟩, rfl⟩
          obtain ⟨c, hc⟩ := hBspan u hu
          change phi1 p (S u) ∈ _; rw [← hc]
          exact Submodule.sum_mem _ fun x hx => Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨x, hx⟩, rfl⟩)
        exact ⟨B.card, B, hBU, rfl, hsub hmem⟩
      let m := Nat.find hex_sub
      obtain ⟨P₀, hP₀U, hP₀card, hP₀mem⟩ := Nat.find_spec hex_sub
      have hP₀le4 : P₀.card ≤ 4 := by
        obtain ⟨B, hBU, _, hBle, hBspan⟩ :=
          peel_linear_basis U hUne (fun x => phi1 p (S x)) (fun x _ => phi1_ne_zero p (S x))
        have hsub : Submodule.span (ZMod p) (Set.range fun x : U => phi1 p (S x.val)) ≤
            Submodule.span (ZMod p) (Set.range fun x : B => phi1 p (S x.val)) := by
          rw [Submodule.span_le]; rintro _ ⟨⟨u, hu⟩, rfl⟩
          obtain ⟨c, hc⟩ := hBspan u hu
          change phi1 p (S u) ∈ _; rw [← hc]
          exact Submodule.sum_mem _ fun x hx => Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨x, hx⟩, rfl⟩)
        have hmin : m ≤ B.card := Nat.find_min' hex_sub ⟨B, hBU, rfl, hsub hmem⟩
        omega
      rw [Finsupp.mem_span_range_iff_exists_finsupp] at hP₀mem
      rcases hP₀mem with ⟨f, hf⟩
      let μ₀ : α → ZMod p := fun x => if hx : x ∈ P₀ then f ⟨x, hx⟩ else 0
      have hμ₀ : ∑ x ∈ P₀, μ₀ x • phi1 p (S x) = phi1 p 0 := by
        rw [← hf, Finsupp.sum_fintype f (fun i a => a • phi1 p (S i.val)) (fun _ => zero_smul _ _)]
        rw [← Finset.sum_attach P₀ (fun x => μ₀ x • phi1 p (S x))]
        exact Finset.sum_congr rfl fun x _ => by simp [μ₀, x.property]
      have hP₀J : 1 - ∑ x ∈ P₀, μ₀ x • AddMonoidAlgebra.single (S x) (1 : ZMod p) ∈ (augIdeal p p 3) ^ 2 := by
        have h2 := block_sub_single_mem_pow2 p P₀ μ₀ S 0 (phi1_eq_implies_degLt3_2 p P₀ μ₀ S 0 hμ₀)
        have hneg := ((augIdeal p p 3) ^ 2).neg_mem h2
        have heq : -((∑ x ∈ P₀, μ₀ x • AddMonoidAlgebra.single (S x) (1 : ZMod p)) -
            AddMonoidAlgebra.single (0 : Fin 3 → ZMod p) (1 : ZMod p)) =
            1 - ∑ x ∈ P₀, μ₀ x • AddMonoidAlgebra.single (S x) (1 : ZMod p) := by
          rw [AddMonoidAlgebra.one_def]; abel
        rwa [heq] at hneg
      let U₁ := U \ P₀
      have hU₁card : U₁.card + P₀.card = U.card := Finset.card_sdiff_add_card_eq_card hP₀U
      rcases ih U₁ (by omega) with ⟨I, hIU₁, hIcard, hIsum⟩ | ⟨P', μ', R, hP'U₁, hRU₁, hP'R, hP'disj, hP'le4, hsum', hP'J, hmin'⟩
      · exact Or.inl ⟨I, hIU₁.trans Finset.sdiff_subset, hIcard, hIsum⟩
      · right
        refine ⟨Fin.cons P₀ P', Fin.cons μ₀ μ', R, ?_, hRU₁.trans Finset.sdiff_subset, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro i; rcases i.eq_zero_or_eq_succ with rfl | ⟨j, rfl⟩
          · simpa using hP₀U
          · simpa using (hP'U₁ j).trans Finset.sdiff_subset
        · intro i; rcases i.eq_zero_or_eq_succ with rfl | ⟨j, rfl⟩
          · exact Disjoint.mono_right hRU₁ disjoint_sdiff_self_right
          · exact hP'R j
        · intro i j hij
          rcases i.eq_zero_or_eq_succ with rfl | ⟨i', rfl⟩ <;> rcases j.eq_zero_or_eq_succ with rfl | ⟨j', rfl⟩
          · exact absurd rfl hij
          · exact Disjoint.mono_right (hP'U₁ j') disjoint_sdiff_self_right
          · exact (Disjoint.mono_right (hP'U₁ i') disjoint_sdiff_self_right).symm
          · exact hP'disj (fun h => hij (congrArg Fin.succ h))
        · intro i; rcases i.eq_zero_or_eq_succ with rfl | ⟨j, rfl⟩
          · simpa using hP₀le4
          · simpa using hP'le4 j
        · rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]; omega
        · intro i; rcases i.eq_zero_or_eq_succ with rfl | ⟨j, rfl⟩
          · simpa using hP₀J
          · simpa using hP'J j
        · intro i T hTR hTlt
          rcases i.eq_zero_or_eq_succ with rfl | ⟨j, rfl⟩
          · simp only [Fin.cons_zero] at hTlt
            intro hTmem
            have hTlt_m : T.card < m := by omega
            exact Nat.find_min hex_sub hTlt_m ⟨T, hTR.trans (hRU₁.trans Finset.sdiff_subset), rfl, hTmem⟩
          · exact hmin' j T hTR hTlt
    · -- phi1 p 0 ∉ span(phi1 '' U) → U lies in an affine hyperplane → Reiher gives a p-element zero-sum!
      have hU_ge : 4 * p - 3 ≤ U.card := by omega
      let V := Submodule.span (ZMod p) (Set.range fun x : U => phi1 p (S x.val))
      obtain ⟨ψ, hψ0, hψV⟩ := exists_dual_eq_one_of_notMem V hmem
      have hψU : ∀ x ∈ U, ψ (phi1 p (S x)) = 0 := fun x hx => hψV _ (Submodule.subset_span ⟨⟨x, hx⟩, rfl⟩)
      let w : Fin 4 → ZMod p := fun i => ψ (Pi.single i 1)
      have hψ_eq : ∀ v : Fin 4 → ZMod p, ψ v = ∑ i : Fin 4, w i * v i := fun v => by
        have hv : v = ∑ i : Fin 4, v i • Pi.single i 1 := by funext j; simp [Finset.sum_apply, Pi.single_apply]
        conv_lhs => rw [hv]; rw [map_sum]
        apply Finset.sum_congr rfl; intro i _; rw [map_smul, smul_eq_mul, mul_comm]
      have hw0 : w 0 = 1 := by
        have h1 := hψ0; rw [hψ_eq] at h1
        have hp0 : phi1 p 0 = Pi.single 0 1 := by
          funext i; match i with | 0 => simp [phi1, coeff3] | 1 => simp [phi1, coeff3] | 2 => simp [phi1, coeff3] | 3 => simp [phi1, coeff3]
        rw [hp0, Finset.sum_eq_single (0 : Fin 4)] at h1
        · simpa using h1
        · intro i _ hi0; simp [Pi.single_eq_of_ne hi0]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      let w3 : Fin 3 → ZMod p := ![w 1, w 2, w 3]
      have hU_aff : ∀ x ∈ U, ∑ j : Fin 3, w3 j * S x j = -1 := by
        intro x hx
        have h0 := hψU x hx; rw [hψ_eq] at h0
        have hp : phi1 p (S x) = ![1, S x 0, S x 1, S x 2] := by
          funext i; match i with
          | 0 => exact coeff3_zero_zero_zero (S x)
          | 1 => exact coeff3_unit_0 (S x)
          | 2 => exact coeff3_unit_1 (S x)
          | 3 => exact coeff3_unit_2 (S x)
        rw [hp, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_zero] at h0
        simp only [Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, add_zero, hw0, one_mul,
          Fin.succ_zero_eq_one, Fin.succ_one_eq_two] at h0
        have h3eq : (Fin.succ (2 : Fin 3)) = (3 : Fin 4) := rfl
        rw [h3eq] at h0
        simp only [Fin.sum_univ_three, w3, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
        linear_combination h0
      have hw3_ne : w3 ≠ 0 := by
        intro h0
        obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp (by have := (Fact.out : p.Prime).two_le; omega : 0 < U.card)
        have h1 := hU_aff x₀ hx₀
        rw [h0] at h1; simp at h1
      obtain ⟨e⟩ : Nonempty (Fin U.card ≃ U) := ⟨(Fintype.equivFinOfCardEq (by simp)).symm⟩
      let S' : Fin U.card → Fin 3 → ZMod p := fun i => S (e i).val
      obtain ⟨J, hJcard, hJsum⟩ :=
        hasExactZeroSum_of_affine_plane p S' w3 hw3_ne (-1) (fun i => hU_aff (e i).val (e i).property) hU_ge
      left
      refine ⟨J.image (fun i => (e i).val), ?_, ?_, ?_⟩
      · intro x hx; rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩; exact (e i).property
      · rw [Finset.card_image_of_injective J (fun _ _ h => e.injective (Subtype.ext h)), hJcard]
      · rw [Finset.sum_image (fun _ _ _ _ h => e.injective (Subtype.ext h))]; exact hJsum

/-- **Master Reserve-Descent + Quadric-Geometry Contradiction (all odd primes `p`)** -/
theorem quadric_reserve_contradiction {N r d M L z F : ℕ} (hp3 : 3 ≤ p)
    (S : Fin N → Fin 3 → ZMod p) (hno : ¬ HasBoundedZeroSum (p + r) S)
    (hMLz : M + L + z = 2 * p - 1) (hM_lt : M ≤ p - 1) (hMd : M ≤ d + 2)
    (hz : 1 ≤ z) (hFz : z ≤ F) (hzp : 2 * z ≤ p + 1)
    (hdrop : (0 : ℤ) < (F : ℤ) - 9 * ((z : ℤ) - 1) + (M : ℤ))
    (P_blk : Fin r → Finset (Fin N)) (P_c : Fin r → Fin N → ZMod p)
    (hPdisj : Pairwise (fun i j => Disjoint (P_blk i) (P_blk j)))
    (hPmem : ∏ i : Fin r,
        (1 - ∑ x ∈ P_blk i, P_c i x • AddMonoidAlgebra.single (S x) (1 : ZMod p)) ∈
      (augIdeal p p 3) ^ d)
    (R : Finset (Fin N)) (hRPdisj : ∀ i : Fin r, Disjoint R (P_blk i))
    (hnot_phi2 : phi2 p 0 ∉ Submodule.span (ZMod p) (Set.range fun x : R => phi2 p (S x.val)))
    (hR_gt_2planes : 2 * (4 * p - 4) < R.card)
    (hR_ge_F : 3 * M + 9 * L + F ≤ R.card)
    (hgeom_all : ∀ (w : Fin 10 → ZMod p) (Y : Finset (Fin N)) (j : ℕ),
      (quadFormOfDual p w).q0 = 1 → 3 ≤ (quadFormOfDual p w).homogRank →
      (∀ x ∈ R, (quadFormOfDual p w).eval (S x) = 0) →
      Y ⊆ R → hRank p S Y = 3 → j + lRank p S Y ≤ 9 →
      (Y.card : ℤ) ≥ 3 * (M : ℤ) + (L : ℤ) * (lRank p S Y : ℤ) + (F : ℤ) - (j : ℤ) * ((z : ℤ) - 1) →
      (z - 1) * (Y.image S).card < Y.card) :
    False := by
  obtain ⟨hlR, w, hQ0, hRQ⟩ := exists_dual_quadForm_of_not_mem_phi2 hp3 S R hnot_phi2
  let Q := quadFormOfDual p w
  have hrk : 3 ≤ Q.homogRank := by
    by_contra hlt; push Not at hlt
    have hle := card_le_two_affine_planes_of_homogRank_le_two hp3 Q hQ0 (by omega) S R hRQ
      (fun φ c hφ => card_affine_plane_le_of_no_zeroSum S hno R φ c hφ)
    omega
  have hF_def : (F : ℤ) ≤ deficiency p M L S R := by
    unfold deficiency
    have hhR : hRank p S R ≤ 3 := matroidRank_le_dim S R
    have hM3 : (M : ℤ) * (hRank p S R : ℤ) ≤ 3 * (M : ℤ) := by
      have : (hRank p S R : ℤ) ≤ 3 := by exact_mod_cast hhR
      nlinarith
    have hL9 : (L : ℤ) * (lRank p S R : ℤ) ≤ 9 * (L : ℤ) := by
      have : (lRank p S R : ℤ) ≤ 9 := by exact_mod_cast hlR
      nlinarith
    omega
  obtain ⟨B, a, I_lin, I_quad, hBR, hBcard, hBa, hIlin_sub, hIquad_sub, hIlin_disj, hIquad_disj,
      hI_cross, hspan_lin, hspan_quad⟩ :=
    reserve_descent_exists_packing S R hz hFz hlR hF_def
      (hlow_of_no_zeroSum S hno hMLz hzp R) hdrop
      (fun Y j hYR hhY hjl hYcard =>
        exists_repeated_of_card_gt_supp S Y (hgeom_all w Y j hQ0 hrk hRQ hYR hhY hjl hYcard))
  exact reserve_ep_contradiction S hno hMLz hM_lt hMd P_blk P_c hPdisj hPmem
    R B a hRPdisj hBR hBcard hBa I_lin I_quad hIlin_sub hIquad_sub hIlin_disj hIquad_disj
    hI_cross hspan_lin hspan_quad

/-- Helper: in `hgeom_all` when `j ≥ 1` (`lRank Y ≤ 8`), deduce `(z - 1) * |supp Y| < |Y|` via cubic bound `5*p`. -/
lemma hgeom_cubic_of_j_pos {N r M L z F : ℕ} (hp3 : 3 ≤ p)
    (S : Fin N → Fin 3 → ZMod p) (hno : ¬ HasBoundedZeroSum (p + r) S)
    (R Y : Finset (Fin N)) (w : Fin 10 → ZMod p) (j : ℕ)
    (hrk : 3 ≤ (quadFormOfDual p w).homogRank)
    (hRQ : ∀ x ∈ R, (quadFormOfDual p w).eval (S x) = 0)
    (hYR : Y ⊆ R) (hhY : hRank p S Y = 3) (hjl : j + lRank p S Y ≤ 9) (hj : 1 ≤ j) (hz1 : 1 ≤ z)
    (hYcard : (Y.card : ℤ) ≥ 3 * (M : ℤ) + (L : ℤ) * (lRank p S Y : ℤ) + (F : ℤ) - (j : ℤ) * ((z : ℤ) - 1))
    (hgt_aff : ∀ l : ℕ, 3 ≤ l → l ≤ 4 →
      (4 * (p : ℤ) - 4) < 3 * (M : ℤ) + (L : ℤ) * (l : ℤ) + (F : ℤ) - ((9 - l : ℕ) : ℤ) * ((z : ℤ) - 1))
    (hgt_cubic : ∀ l : ℕ, 5 ≤ l → l ≤ 8 →
      (((z - 1) * (5 * p) : ℕ) : ℤ) < 3 * (M : ℤ) + (L : ℤ) * (l : ℤ) + (F : ℤ) - ((9 - l : ℕ) : ℤ) * ((z : ℤ) - 1)) :
    (z - 1) * (Y.image S).card < Y.card := by
  have hl3 : 3 ≤ lRank p S Y := hhY ▸ hRank_le_lRank S Y
  have hl8 : lRank p S Y ≤ 8 := by omega
  have hj_le : (j : ℤ) ≤ ((9 - lRank p S Y : ℕ) : ℤ) := by omega
  have hY_lb : 3 * (M : ℤ) + (L : ℤ) * (lRank p S Y : ℤ) + (F : ℤ) -
      ((9 - lRank p S Y : ℕ) : ℤ) * ((z : ℤ) - 1) ≤ (Y.card : ℤ) := by
    have hz0 : (0 : ℤ) ≤ (z : ℤ) - 1 := by omega
    have hmul := mul_le_mul_of_nonneg_right hj_le hz0
    linarith
  have hl5 : 5 ≤ lRank p S Y := by
    by_contra hlt5; push Not at hlt5
    have hgt40 : 4 * p - 4 < Y.card := by
      have h1 := hgt_aff (lRank p S Y) hl3 (by omega)
      have h2 : (4 * (p : ℤ) - 4) < (Y.card : ℤ) := lt_of_lt_of_le h1 hY_lb
      omega
    have hl5' := lRank_ge_five_of_card_gt_affine_plane (p := p) S Y hgt40
      (fun v => card_point_le_of_no_zeroSum S hno Y v)
      (fun φ c hφ => card_affine_plane_le_of_no_zeroSum S hno Y φ c hφ)
    omega
  obtain ⟨Q₂, hYQ₂, hindep⟩ :=
    exists_indep_quadForm_of_lRank_le_eight hp3 S Y w (fun x hx => hRQ x (hYR hx)) hl8
  have hsupp_le : (Y.image S).card ≤ 5 * p :=
    card_inter_two_quadrics_le hp3 (quadFormOfDual p w) Q₂ hrk hindep
      (fun v hv => by rcases Finset.mem_image.mp hv with ⟨x, hx, rfl⟩; exact hRQ x (hYR hx))
      (fun v hv => by rcases Finset.mem_image.mp hv with ⟨x, hx, rfl⟩; exact hYQ₂ x hx)
  have hgt5p := hgt_cubic (lRank p S Y) hl5 hl8
  have hlt_5p : (z - 1) * (5 * p) < Y.card := by
    have : (((z - 1) * (5 * p) : ℕ) : ℤ) < (Y.card : ℤ) := lt_of_lt_of_le hgt5p hY_lb
    exact_mod_cast this
  have hmul : (z - 1) * (Y.image S).card ≤ (z - 1) * (5 * p) := Nat.mul_le_mul_left _ hsupp_le
  omega

/-- Helper: product of `m` blocks in `J^a` and `n` blocks in `J^b` lies in `J^(a*m + b*n)`. -/
lemma prod_blocks_mem_augIdeal_pow {N m n a b : ℕ}
    (S : Fin N → Fin 3 → ZMod p)
    (A_blk : Fin m → Finset (Fin N)) (A_c : Fin m → Fin N → ZMod p)
    (B_blk : Fin n → Finset (Fin N)) (B_c : Fin n → Fin N → ZMod p)
    (hA : ∀ i, 1 - ∑ x ∈ A_blk i, A_c i x • AddMonoidAlgebra.single (S x) (1 : ZMod p) ∈ (augIdeal p p 3) ^ a)
    (hB : ∀ j, 1 - ∑ x ∈ B_blk j, B_c j x • AddMonoidAlgebra.single (S x) (1 : ZMod p) ∈ (augIdeal p p 3) ^ b) :
    (∏ i : Fin (m + n),
      (1 - ∑ x ∈ Fin.append A_blk B_blk i,
        Fin.append A_c B_c i x • AddMonoidAlgebra.single (S x) (1 : ZMod p))) ∈
      (augIdeal p p 3) ^ (a * m + b * n) := by
  rw [Fin.prod_univ_add]
  have h1 : (∏ i : Fin m, (1 - ∑ x ∈ A_blk i, A_c i x • AddMonoidAlgebra.single (S x) (1 : ZMod p))) ∈
      (augIdeal p p 3) ^ (a * m) := by
    have h := prod_mem_ideal_pow_deg (augIdeal p p 3) (Finset.univ : Finset (Fin m))
      (fun i => 1 - ∑ x ∈ A_blk i, A_c i x • AddMonoidAlgebra.single (S x) (1 : ZMod p))
      (fun _ => a) (fun i _ => hA i)
    simpa [mul_comm] using h
  have h2 : (∏ j : Fin n, (1 - ∑ x ∈ B_blk j, B_c j x • AddMonoidAlgebra.single (S x) (1 : ZMod p))) ∈
      (augIdeal p p 3) ^ (b * n) := by
    have h := prod_mem_ideal_pow_deg (augIdeal p p 3) (Finset.univ : Finset (Fin n))
      (fun j => 1 - ∑ x ∈ B_blk j, B_c j x • AddMonoidAlgebra.single (S x) (1 : ZMod p))
      (fun _ => b) (fun j _ => hB j)
    simpa [mul_comm] using h
  have heq1 : (∏ i : Fin m, (1 - ∑ x ∈ Fin.append A_blk B_blk (Fin.castAdd n i),
      Fin.append A_c B_c (Fin.castAdd n i) x • AddMonoidAlgebra.single (S x) (1 : ZMod p))) =
      ∏ i : Fin m, (1 - ∑ x ∈ A_blk i, A_c i x • AddMonoidAlgebra.single (S x) (1 : ZMod p)) := by
    apply Finset.prod_congr rfl; intro i _; simp [Fin.append_left]
  have heq2 : (∏ j : Fin n, (1 - ∑ x ∈ Fin.append A_blk B_blk (Fin.natAdd m j),
      Fin.append A_c B_c (Fin.natAdd m j) x • AddMonoidAlgebra.single (S x) (1 : ZMod p))) =
      ∏ j : Fin n, (1 - ∑ x ∈ B_blk j, B_c j x • AddMonoidAlgebra.single (S x) (1 : ZMod p)) := by
    apply Finset.prod_congr rfl; intro j _; simp [Fin.append_right]
  rw [heq1, heq2, pow_add]
  exact Ideal.mul_mem_mul h1 h2

/-- Helper: `Pairwise Disjoint` for `Fin.append A_blk B_blk`. -/
lemma pairwise_disjoint_append {α : Type*} [DecidableEq α] {m n : ℕ}
    {A : Fin m → Finset α} {B : Fin n → Finset α}
    (hA : Pairwise fun i j => Disjoint (A i) (A j))
    (hB : Pairwise fun i j => Disjoint (B i) (B j))
    (hAB : ∀ i j, Disjoint (A i) (B j)) :
    Pairwise fun i j => Disjoint (Fin.append A B i) (Fin.append A B j) := by
  intro i j
  refine Fin.addCases (fun i' => ?_) (fun i' => ?_) i <;>
  refine Fin.addCases (fun j' => ?_) (fun j' => ?_) j <;> intro hij
  · simp only [Fin.append_left]
    exact hA (fun h => hij (by rw [h]))
  · simp only [Fin.append_left, Fin.append_right]
    exact hAB i' j'
  · simp only [Fin.append_left, Fin.append_right]
    exact (hAB j' i').symm
  · simp only [Fin.append_right]
    exact hB (fun h => hij (by rw [h]))

/-- Helper: lift a zero-sum-free condition on `S : Fin N → G` to multiplicity-free `Y.image S`. -/
lemma no_zeroSum_on_image {N r : ℕ}
    (S : Fin N → Fin 3 → ZMod p) (hno : ¬ HasBoundedZeroSum (p + r) S) (Y : Finset (Fin N)) :
    ∀ T : Finset (Fin 3 → ZMod p), T ⊆ Y.image S → T.Nonempty → T.card ≤ p → ∑ v ∈ T, v ≠ 0 := by
  intro T hT hTne hTcard hTsum
  have hpick : ∀ v ∈ T, ∃ x ∈ Y, S x = v := fun v hv => Finset.mem_image.mp (hT hv)
  choose g hgY hgS using hpick
  let I := T.attach.image fun v => g v.val v.property
  have hinj : Function.Injective (fun v : T => g v.val v.property) := by
    intro v₁ v₂ h
    dsimp only at h
    apply Subtype.ext
    rw [← hgS v₁.val v₁.property, ← hgS v₂.val v₂.property, h]
  have hIcard : I.card = T.card := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_attach]
  have hIsum : ∑ x ∈ I, S x = 0 := by
    rw [Finset.sum_image (fun a _ b _ h => hinj h)]
    have h1 : ∑ v ∈ T.attach, S (g v.val v.property) = ∑ v ∈ T.attach, v.val :=
      Finset.sum_congr rfl fun v _ => hgS v.val v.property
    rw [h1, Finset.sum_attach T (fun v => v)]; exact hTsum
  exact hno ⟨I, Finset.card_pos.mp (by rw [hIcard]; exact Finset.card_pos.mpr hTne),
    by omega, hIsum⟩

end GeneralReserveEngine

/-! ### Part 2: `Reserve143` for `p = 11`: `s_{≤ 14}(C_11^3) ≤ 141` & `s_{≤ 15}(C_11^3) ≤ 127` -/

local instance instFactPrimeElevenB : Fact (Nat.Prime 11) := ⟨by decide⟩

/-- **Theorem (`r = 3`):** `s_{≤ 14}(C_11^3) ≤ 141`. -/
theorem sLeConstant_eleven_14_le : sLeConstant 14 (Fin 3 → ZMod 11) ≤ 141 := by
  refine Nat.sInf_le ?_
  intro S
  by_contra hno
  obtain ⟨b, hb_le3, Q_blk, Q_lam, U, _, _, hQU_disj, hQ_disj, _, hU_card, hQ_sum, _, hstop⟩ :=
    peel_phi2_zero_upto 11 3 (Finset.univ : Finset (Fin 141)) S
  have hU_card' : 141 - 10 * b ≤ U.card := by simpa using hU_card
  have hQ_J3 : ∀ j : Fin b,
      1 - ∑ x ∈ Q_blk j, Q_lam j x • AddMonoidAlgebra.single (S x) (1 : ZMod 11) ∈ (augIdeal 11 11 3) ^ 3 := by
    intro j
    have h3 := block_sub_single_mem_pow3 11 (Q_blk j) (Q_lam j) S 0
      (phi2_eq_implies_degLt3_3 11 (Q_blk j) (Q_lam j) S 0 (hQ_sum j))
    have hneg := ((augIdeal 11 11 3) ^ 3).neg_mem h3
    have heq : -((∑ x ∈ Q_blk j, Q_lam j x • AddMonoidAlgebra.single (S x) (1 : ZMod 11)) -
        AddMonoidAlgebra.single (0 : Fin 3 → ZMod 11) (1 : ZMod 11)) =
        1 - ∑ x ∈ Q_blk j, Q_lam j x • AddMonoidAlgebra.single (S x) (1 : ZMod 11) := by
      rw [AddMonoidAlgebra.one_def]; abel
    rwa [heq] at hneg
  by_cases hb3 : b = 3
  · subst hb3
    rcases peel_r_zero_blocks_or_zeroSum_reiher 11 11 U (by omega) S with
      ⟨I, _, hIcard, hIsum⟩ | ⟨C_blk, C_μ, _, hCU, _, _, hC_disj, _, hC_J2⟩
    · exact hno ⟨I, Finset.card_pos.mp (by omega), by omega, hIsum⟩
    · have hQC_disj : ∀ i j, Disjoint (Q_blk i) (C_blk j) := fun i j =>
        Disjoint.mono_right (hCU j) (hQU_disj i)
      exact direct_product_contradiction (p := 11) (r := 3) (tot := 3 + 11) S hno (by omega)
        (Fin.append Q_blk C_blk) (Fin.append Q_lam C_μ)
        (pairwise_disjoint_append hQ_disj hC_disj hQC_disj)
        (by simpa using prod_blocks_mem_augIdeal_pow S Q_blk Q_lam C_blk C_μ hQ_J3 hC_J2)
  · have hnot_U : phi2 11 0 ∉ Submodule.span (ZMod 11) (Set.range fun x : U => phi2 11 (S x.val)) :=
      hstop (by omega)
    rcases peel_r_zero_blocks_or_zeroSum_reiher 11 (3 - b) U (by omega) S with
      ⟨I, _, hIcard, hIsum⟩ | ⟨C_blk, C_μ, R, hCU, hRU, hCR_disj, hC_disj, hR_card, hC_J2⟩
    · exact hno ⟨I, Finset.card_pos.mp (by omega), by omega, hIsum⟩
    · have hnot_R : phi2 11 0 ∉ Submodule.span (ZMod 11) (Set.range fun x : R => phi2 11 (S x.val)) := by
        intro hmem; apply hnot_U
        have hsub : Submodule.span (ZMod 11) (Set.range fun x : R => phi2 11 (S x.val)) ≤
            Submodule.span (ZMod 11) (Set.range fun x : U => phi2 11 (S x.val)) := by
          rw [Submodule.span_le]; rintro _ ⟨⟨x, hx⟩, rfl⟩
          exact Submodule.subset_span ⟨⟨x, hRU hx⟩, rfl⟩
        exact hsub hmem
      have htot3 : b + (3 - b) = 3 := by omega
      let e3 : Fin 3 ≃ Fin (b + (3 - b)) := finCongr htot3.symm
      let P_blk : Fin 3 → Finset (Fin 141) := fun i => Fin.append Q_blk C_blk (e3 i)
      let P_c : Fin 3 → Fin 141 → ZMod 11 := fun i => Fin.append Q_lam C_μ (e3 i)
      have hQC_disj : ∀ i j, Disjoint (Q_blk i) (C_blk j) := fun i j =>
        Disjoint.mono_right (hCU j) (hQU_disj i)
      have hPdisj : Pairwise fun i j => Disjoint (P_blk i) (P_blk j) := fun i j hij =>
        pairwise_disjoint_append hQ_disj hC_disj hQC_disj (fun h => hij (e3.injective h))
      have hRPdisj : ∀ i : Fin 3, Disjoint R (P_blk i) := fun i => by
        dsimp only [P_blk]
        refine Fin.addCases (fun i' => ?_) (fun i' => ?_) (e3 i)
        · simp only [Fin.append_left]; exact (Disjoint.mono_right hRU (hQU_disj i')).symm
        · simp only [Fin.append_right]; exact (hCR_disj i').symm
      have hPmem : (∏ i : Fin 3, (1 - ∑ x ∈ P_blk i, P_c i x • AddMonoidAlgebra.single (S x) (1 : ZMod 11))) ∈
          (augIdeal 11 11 3) ^ (6 + b) := by
        have hprod := prod_blocks_mem_augIdeal_pow S Q_blk Q_lam C_blk C_μ hQ_J3 hC_J2
        have hdeg : 3 * b + 2 * (3 - b) = 6 + b := by omega
        rw [hdeg] at hprod
        have heq : (∏ i : Fin 3, (1 - ∑ x ∈ P_blk i, P_c i x • AddMonoidAlgebra.single (S x) (1 : ZMod 11))) =
            ∏ i : Fin (b + (3 - b)), (1 - ∑ x ∈ Fin.append Q_blk C_blk i,
              Fin.append Q_lam C_μ i x • AddMonoidAlgebra.single (S x) (1 : ZMod 11)) :=
          Equiv.prod_comp e3 (fun j => 1 - ∑ x ∈ Fin.append Q_blk C_blk j, Fin.append Q_lam C_μ j x • AddMonoidAlgebra.single (S x) (1 : ZMod 11))
        rw [heq]; exact hprod
      have hR_ge : 3 * (8 + b) + 9 * (11 - b) + 6 ≤ R.card := by omega
      exact quadric_reserve_contradiction (p := 11) (r := 3) (d := 6 + b)
        (M := 8 + b) (L := 11 - b) (z := 2) (F := 6) (by decide) S hno
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        P_blk P_c hPdisj hPmem R hRPdisj hnot_R (by omega) hR_ge
        (fun w Y j hQ0 hrk hRQ hYR hhY hjl hYcard => by
          by_cases hj0 : j = 0
          · have hle111 : (Y.image S).card ≤ 111 :=
              lemmaA_eleven_mult_free_le_111 (quadFormOfDual 11 w) hQ0 hrk (Y.image S)
                (fun v hv => by rcases Finset.mem_image.mp hv with ⟨x, hx, rfl⟩; exact hRQ x (hYR hx))
                (no_zeroSum_on_image (r := 3) S hno Y)
            have hl3 : 3 ≤ lRank 11 S Y := hhY ▸ hRank_le_lRank S Y
            have hgt40 : 4 * 11 - 4 < Y.card := by
              subst hj0
              have hb2 : b ≤ 2 := by omega
              have hM_ge : (8 : ℤ) ≤ ((8 + b : ℕ) : ℤ) := by omega
              have hL_ge : (9 : ℤ) ≤ ((11 - b : ℕ) : ℤ) := by omega
              have h3 : (3 : ℤ) ≤ (lRank 11 S Y : ℤ) := by exact_mod_cast hl3
              have hmul : 9 * (3 : ℤ) ≤ ((11 - b : ℕ) : ℤ) * (lRank 11 S Y : ℤ) := by nlinarith
              omega
            have hl5 : 5 ≤ lRank 11 S Y :=
              lRank_ge_five_of_card_gt_affine_plane (p := 11) S Y hgt40
                (fun v => card_point_le_of_no_zeroSum (r := 3) S hno Y v)
                (fun φ c hφ => card_affine_plane_le_of_no_zeroSum (r := 3) S hno Y φ c hφ)
            by_cases hl9 : lRank 11 S Y = 9
            · subst hj0; rw [hl9] at hYcard; omega
            · obtain ⟨Q₂, hYQ₂, hindep⟩ :=
                exists_indep_quadForm_of_lRank_le_eight (by decide) S Y w (fun x hx => hRQ x (hYR hx)) (by omega)
              have h55 : (Y.image S).card ≤ 5 * 11 :=
                card_inter_two_quadrics_le (by decide) (quadFormOfDual 11 w) Q₂ hrk hindep
                  (fun v hv => by rcases Finset.mem_image.mp hv with ⟨x, hx, rfl⟩; exact hRQ x (hYR hx))
                  (fun v hv => by rcases Finset.mem_image.mp hv with ⟨x, hx, rfl⟩; exact hYQ₂ x hx)
              subst hj0
              have hL_ge : (9 : ℤ) ≤ ((11 - b : ℕ) : ℤ) := by omega
              have h5 : (5 : ℤ) ≤ (lRank 11 S Y : ℤ) := by exact_mod_cast hl5
              have hmul : 9 * (5 : ℤ) ≤ ((11 - b : ℕ) : ℤ) * (lRank 11 S Y : ℤ) := by nlinarith
              omega
          · exact hgeom_cubic_of_j_pos (r := 3) (by decide) S hno R Y w j hrk hRQ hYR hhY hjl
              (by omega) (by omega) hYcard
              (fun l hl3 hl4 => by
                have hL_ge : (9 : ℤ) ≤ ((11 - b : ℕ) : ℤ) := by omega
                have hmul : 9 * (l : ℤ) ≤ ((11 - b : ℕ) : ℤ) * (l : ℤ) := by nlinarith
                omega)
              (fun l hl5 hl8 => by
                have hL_ge : (9 : ℤ) ≤ ((11 - b : ℕ) : ℤ) := by omega
                have hmul : 9 * (l : ℤ) ≤ ((11 - b : ℕ) : ℤ) * (l : ℤ) := by nlinarith
                omega))

/-- **Theorem (`r = 4`):** `s_{≤ 15}(C_11^3) ≤ 127`. -/
theorem sLeConstant_eleven_15_le : sLeConstant 15 (Fin 3 → ZMod 11) ≤ 127 := by
  refine Nat.sInf_le ?_
  intro S
  by_contra hno
  rcases peel_shortest_aff_blocks 11 4 (Finset.univ : Finset (Fin 127)) (by simp) S with
    ⟨I, _, hIcard, hIsum⟩ | ⟨P_blk, P_μ, R, _, _, hPR_disj, hP_disj, hP_le4, hR_sum, hP_J2, hP_min⟩
  · exact hno ⟨I, Finset.card_pos.mp (by omega), by omega, hIsum⟩
  have hsum_le16 : ∑ i : Fin 4, (P_blk i).card ≤ 16 := by
    calc ∑ i : Fin 4, (P_blk i).card ≤ ∑ _i : Fin 4, 4 := Finset.sum_le_sum fun i _ => hP_le4 i
      _ = 16 := by decide
  have hR_ge111 : 111 ≤ R.card := by simp at hR_sum; omega
  have hPmem : (∏ i : Fin 4, (1 - ∑ x ∈ P_blk i, P_μ i x • AddMonoidAlgebra.single (S x) (1 : ZMod 11))) ∈
      (augIdeal 11 11 3) ^ 8 := by
    have h := prod_mem_ideal_pow_deg (augIdeal 11 11 3) (Finset.univ : Finset (Fin 4))
      (fun i => 1 - ∑ x ∈ P_blk i, P_μ i x • AddMonoidAlgebra.single (S x) (1 : ZMod 11))
      (fun _ => 2) (fun i _ => hP_J2 i)
    simpa using h
  by_cases hphi2_R : phi2 11 0 ∈ Submodule.span (ZMod 11) (Set.range fun x : R => phi2 11 (S x.val))
  · obtain ⟨k, hk_le1, Q_blk, Q_lam, U, hQR, hUR, hQU_disj, hQ_disj, _, hU_card, hQ_sum, _, hstop⟩ :=
      peel_phi2_zero_upto 11 1 R S
    have hk1 : k = 1 := by
      by_contra hne; have hk0 : k = 0 := by omega
      have hU_eq : U = R := Finset.eq_of_subset_of_card_le hUR (by rw [hk0] at hU_card; simpa using hU_card)
      exact hstop (by omega) (hU_eq ▸ hphi2_R)
    subst hk1
    have hQ_J3 : ∀ j : Fin 1,
        1 - ∑ x ∈ Q_blk j, Q_lam j x • AddMonoidAlgebra.single (S x) (1 : ZMod 11) ∈ (augIdeal 11 11 3) ^ 3 := by
      intro j
      have h3 := block_sub_single_mem_pow3 11 (Q_blk j) (Q_lam j) S 0
        (phi2_eq_implies_degLt3_3 11 (Q_blk j) (Q_lam j) S 0 (hQ_sum j))
      have hneg := ((augIdeal 11 11 3) ^ 3).neg_mem h3
      have heq : -((∑ x ∈ Q_blk j, Q_lam j x • AddMonoidAlgebra.single (S x) (1 : ZMod 11)) -
          AddMonoidAlgebra.single (0 : Fin 3 → ZMod 11) (1 : ZMod 11)) =
          1 - ∑ x ∈ Q_blk j, Q_lam j x • AddMonoidAlgebra.single (S x) (1 : ZMod 11) := by
        rw [AddMonoidAlgebra.one_def]; abel
      rwa [heq] at hneg
    rcases peel_r_zero_blocks_or_zeroSum_reiher 11 10 U (by omega) S with
      ⟨I, _, hIcard, hIsum⟩ | ⟨C_blk, C_μ, _, hCU, _, _, hC_disj, _, hC_J2⟩
    · exact hno ⟨I, Finset.card_pos.mp (by omega), by omega, hIsum⟩
    · have hPC_disj : ∀ i j, Disjoint (P_blk i) (C_blk j) := fun i j =>
        Disjoint.mono_right ((hCU j).trans hUR) (hPR_disj i)
      let PC_blk := Fin.append P_blk C_blk
      let PC_μ := Fin.append P_μ C_μ
      have hPC_J2 : ∀ j : Fin (4 + 10),
          1 - ∑ x ∈ PC_blk j, PC_μ j x • AddMonoidAlgebra.single (S x) (1 : ZMod 11) ∈ (augIdeal 11 11 3) ^ 2 := by
        intro j; refine Fin.addCases (fun i => ?_) (fun i => ?_) j
        · simpa [PC_blk, PC_μ] using hP_J2 i
        · simpa [PC_blk, PC_μ] using hC_J2 i
      have hPCQ_disj : ∀ i j, Disjoint (PC_blk i) (Q_blk j) := fun i j => by
        refine Fin.addCases (fun i' => ?_) (fun i' => ?_) i
        · simp only [PC_blk, Fin.append_left]; exact Disjoint.mono_right (hQR j) (hPR_disj i')
        · simp only [PC_blk, Fin.append_right]; exact (Disjoint.mono_right (hCU i') (hQU_disj j)).symm
      exact direct_product_contradiction (p := 11) (r := 4) (tot := (4 + 10) + 1) S hno (by omega)
        (Fin.append PC_blk Q_blk) (Fin.append PC_μ Q_lam)
        (pairwise_disjoint_append (pairwise_disjoint_append hP_disj hC_disj hPC_disj) hQ_disj hPCQ_disj)
        (by simpa using prod_blocks_mem_augIdeal_pow S PC_blk PC_μ Q_blk Q_lam hPC_J2 hQ_J3)
  · have hRPdisj : ∀ i : Fin 4, Disjoint R (P_blk i) := fun i => (hPR_disj i).symm
    by_cases hR113 : 113 ≤ R.card
    · exact quadric_reserve_contradiction (p := 11) (r := 4) (d := 8)
        (M := 10) (L := 9) (z := 2) (F := 2) (by decide) S hno
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        P_blk P_μ hP_disj hPmem R hRPdisj hphi2_R (by omega) (by omega)
        (fun w Y j hQ0 hrk hRQ hYR hhY hjl hYcard => by
          by_cases hj0 : j = 0
          · have hle111 : (Y.image S).card ≤ 111 :=
              lemmaA_eleven_mult_free_le_111 (quadFormOfDual 11 w) hQ0 hrk (Y.image S)
                (fun v hv => by rcases Finset.mem_image.mp hv with ⟨x, hx, rfl⟩; exact hRQ x (hYR hx))
                (no_zeroSum_on_image (r := 4) S hno Y)
            have hl3 : 3 ≤ lRank 11 S Y := hhY ▸ hRank_le_lRank S Y
            have hgt40 : 4 * 11 - 4 < Y.card := by subst hj0; omega
            have hl5 : 5 ≤ lRank 11 S Y :=
              lRank_ge_five_of_card_gt_affine_plane (p := 11) S Y hgt40
                (fun v => card_point_le_of_no_zeroSum (r := 4) S hno Y v)
                (fun φ c hφ => card_affine_plane_le_of_no_zeroSum (r := 4) S hno Y φ c hφ)
            by_cases hl9 : lRank 11 S Y = 9
            · subst hj0; rw [hl9] at hYcard; omega
            · obtain ⟨Q₂, hYQ₂, hindep⟩ :=
                exists_indep_quadForm_of_lRank_le_eight (by decide) S Y w (fun x hx => hRQ x (hYR hx)) (by omega)
              have h55 : (Y.image S).card ≤ 5 * 11 :=
                card_inter_two_quadrics_le (by decide) (quadFormOfDual 11 w) Q₂ hrk hindep
                  (fun v hv => by rcases Finset.mem_image.mp hv with ⟨x, hx, rfl⟩; exact hRQ x (hYR hx))
                  (fun v hv => by rcases Finset.mem_image.mp hv with ⟨x, hx, rfl⟩; exact hYQ₂ x hx)
              subst hj0; omega
          · exact hgeom_cubic_of_j_pos (r := 4) (by decide) S hno R Y w j hrk hRQ hYR hhY hjl
              (by omega) (by omega) hYcard
              (fun l hl3 hl4 => by omega) (fun l hl5 hl8 => by omega))
    · have hex4 : ∃ i₀ : Fin 4, (P_blk i₀).card = 4 := by
        by_contra hall; push Not at hall
        have hle12 : ∑ i : Fin 4, (P_blk i).card ≤ 12 := by
          calc ∑ i : Fin 4, (P_blk i).card ≤ ∑ _i : Fin 4, 3 :=
                Finset.sum_le_sum fun i _ => by have := hP_le4 i; have := hall i; omega
            _ = 12 := by decide
        simp at hR_sum; omega
      obtain ⟨i₀, hi₀⟩ := hex4
      have hno_span_le3 : ∀ T ⊆ R, T.card ≤ 3 →
          phi1 11 0 ∉ Submodule.span (ZMod 11) (Set.range fun x : T => phi1 11 (S x.val)) :=
        fun T hTR hTle3 => hP_min i₀ T hTR (by omega)
      exact quadric_reserve_contradiction (p := 11) (r := 4) (d := 8)
        (M := 10) (L := 8) (z := 3) (F := 9) (by decide) S hno
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        P_blk P_μ hP_disj hPmem R hRPdisj hphi2_R (by omega) (by omega)
        (fun w Y j _ hrk hRQ hYR hhY hjl hYcard => by
          have hsupp31 : (Y.image S).card ≤ 3 * 11 - 2 := by
            refine card_supp_radial_planes_le (by decide) (quadFormOfDual 11 w) hrk
              (fun v hv => by rcases Finset.mem_image.mp hv with ⟨x, hx, rfl⟩; exact hRQ x (hYR hx))
              (fun h0 => by
                rcases Finset.mem_image.mp h0 with ⟨x, hx, hx0⟩
                exact hno ⟨{x}, ⟨x, Finset.mem_singleton_self _⟩, by simp, by simpa using hx0⟩)
              (fun u hu v hv huv ⟨c₁, c₂, hc12, hsum⟩ => by
                rcases Finset.mem_image.mp hu with ⟨x, hxY, rfl⟩
                rcases Finset.mem_image.mp hv with ⟨y, hyY, rfl⟩
                have hxy : x ≠ y := fun h => huv (by rw [h])
                apply hno_span_le3 {x, y}
                  (fun a ha => by simp only [Finset.mem_insert, Finset.mem_singleton] at ha; rcases ha with rfl | rfl <;> exact hYR (by assumption))
                  (by rw [Finset.card_pair hxy]; decide)
                have hphi : c₁ • phi1 11 (S x) + c₂ • phi1 11 (S y) = phi1 11 0 := by
                  funext k; match k with
                  | 0 => simp [phi1, coeff3, hc12]
                  | 1 => simpa [phi1, coeff3] using congrFun hsum 0
                  | 2 => simpa [phi1, coeff3] using congrFun hsum 1
                  | 3 => simpa [phi1, coeff3] using congrFun hsum 2
                rw [← hphi]
                exact Submodule.add_mem _
                  (Submodule.smul_mem _ c₁ (Submodule.subset_span ⟨⟨x, Finset.mem_insert_self _ _⟩, rfl⟩))
                  (Submodule.smul_mem _ c₂ (Submodule.subset_span ⟨⟨y, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩, rfl⟩)))
              (fun u hu v hv w' hw' huv huw hvw ⟨c₁, c₂, c₃, hc123, hsum⟩ => by
                rcases Finset.mem_image.mp hu with ⟨x, hxY, rfl⟩
                rcases Finset.mem_image.mp hv with ⟨y, hyY, rfl⟩
                rcases Finset.mem_image.mp hw' with ⟨z, hzY, rfl⟩
                have hxy : x ≠ y := fun h => huv (by rw [h])
                have hxz : x ≠ z := fun h => huw (by rw [h])
                have hyz : y ≠ z := fun h => hvw (by rw [h])
                apply hno_span_le3 {x, y, z}
                  (fun a ha => by simp only [Finset.mem_insert, Finset.mem_singleton] at ha; rcases ha with rfl | rfl | rfl <;> exact hYR (by assumption))
                  (by rw [Finset.card_insert_of_notMem (by simp [hxy, hxz]), Finset.card_pair hyz])
                have hphi : c₁ • phi1 11 (S x) + c₂ • phi1 11 (S y) + c₃ • phi1 11 (S z) = phi1 11 0 := by
                  funext k; match k with
                  | 0 => simp [phi1, coeff3, hc123]
                  | 1 => simpa [phi1, coeff3] using congrFun hsum 0
                  | 2 => simpa [phi1, coeff3] using congrFun hsum 1
                  | 3 => simpa [phi1, coeff3] using congrFun hsum 2
                rw [← hphi]
                exact Submodule.add_mem _ (Submodule.add_mem _
                  (Submodule.smul_mem _ c₁ (Submodule.subset_span ⟨⟨x, Finset.mem_insert_self _ _⟩, rfl⟩))
                  (Submodule.smul_mem _ c₂ (Submodule.subset_span ⟨⟨y, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩, rfl⟩)))
                  (Submodule.smul_mem _ c₃ (Submodule.subset_span ⟨⟨z, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩, rfl⟩)))
          have hl3 : 3 ≤ lRank 11 S Y := hhY ▸ hRank_le_lRank S Y
          have hgt40 : 4 * 11 - 4 < Y.card := by omega
          have hl5 : 5 ≤ lRank 11 S Y :=
            lRank_ge_five_of_card_gt_affine_plane (p := 11) S Y hgt40
              (fun v => card_point_le_of_no_zeroSum (r := 4) S hno Y v)
              (fun φ c hφ => card_affine_plane_le_of_no_zeroSum (r := 4) S hno Y φ c hφ)
          omega)

/-! ### Part 3: Unconditional `D_k(C_11^3) ≤ 11 * k + 55` (`A(11) = 55`, `c(11) = 35`) -/

/-- **Unconditional `p = 11` Linear Bound (`A(11) = 55`, `c(11) = 35`):**
`D_k(C_11^3) ≤ 11 * k + 55` for all `k ≥ 10`. -/
theorem kDavenport_eleven_linear_55 :
    ∀ k : ℕ, 10 ≤ k → kDavenport k (Fin 3 → ZMod 11) ≤ 11 * k + 55 := by
  have hD6 : kDavenport 6 (Fin 3 → ZMod 11) ≤ 111 := by
    have h := kDavenport_bsp_iter 11 (by omega) 4; norm_num at h; exact h
  have hD7 : kDavenport 7 (Fin 3 → ZMod 11) ≤ 126 := by
    have h := kDavenport_succ_le_of_sLe_le (G := Fin 3 → ZMod 11) (k := 6) (L := 15) (B := 127)
      (sLeConstant_set_nonempty_zmod_cube (by omega)) sLeConstant_eleven_15_le
    exact h.trans (by omega)
  have hD8 : kDavenport 8 (Fin 3 → ZMod 11) ≤ 140 := by
    have h := kDavenport_succ_le_of_sLe_le (G := Fin 3 → ZMod 11) (k := 7) (L := 14) (B := 141)
      (sLeConstant_set_nonempty_zmod_cube (by omega)) sLeConstant_eleven_14_le
    exact h.trans (by omega)
  have hD9 : kDavenport 9 (Fin 3 → ZMod 11) ≤ 153 := by
    have h := kDavenport_succ_le_of_sLe_le (G := Fin 3 → ZMod 11) (k := 8) (L := 13) (B := 153)
      (sLeConstant_set_nonempty_zmod_cube (by omega)) sLeConstant_eleven_13_le
    exact h.trans (by omega)
  have hD10 : kDavenport 10 (Fin 3 → ZMod 11) ≤ 165 := by
    have h := kDavenport_succ_le_of_sLe_le (G := Fin 3 → ZMod 11) (k := 9) (L := 12) (B := 161)
      (sLeConstant_set_nonempty_zmod_cube (by omega)) sLeConstant_eleven_12_le
    exact h.trans (by omega)
  have hη : sLeConstant 11 (Fin 3 → ZMod 11) ≤ 173 := etaConstant_eleven_le_173
  exact kDavenport_linear_of_base (G := Fin 3 → ZMod 11) (k₀ := 10) (p := 11) (A := 55) (B := 173)
    (sLeConstant_set_nonempty_zmod_cube le_rfl) hD10 hη (by omega)

end DavenportC53
