/-
Copyright (c) 2026 Chucheng Xiang. All rights reserved.
Released under MIT license as described in the file LICENSE.
Ported to Lean v4.36.0 module system from xccElephant/davenport-c53-lean (MIT).
-/
module

public import Mathlib
public import DavenportC53.Defs

@[expose] public section

open scoped BigOperators

/-!
# Inductive Method and Freeze–Schmid Proposition 3.1

This module establishes:
1. `davenportConstant_mul_le` (Inductive Method):
   `D(C_{pm}^3) ≤ D_{D(C_m^3)}(C_p^3)` for all `p, m ≥ 1`.
2. `kDavenport_succ_le` (Freeze–Schmid Proposition 3.1):
   `D_{k+1}(G) ≤ max (D_k(G) + L) (s_{≤ L}(G) - 1)` for any finite abelian group `G`
   (whenever `{l | ∀ S : Fin l → G, HasBoundedZeroSum L S}` is nonempty).
3. `sLeConstant_set_nonempty_of_nsmul_eq_zero`: nonemptiness of the defining set of `sLeConstant L G`
   whenever `1 ≤ L` and `∀ g : G, L • g = 0` (so `sLeConstant L G` always satisfies its defining
   property for `L ≥ exp(G)`).
4. `kDavenport_linear_of_base`: clean induction yielding `D_k(G) ≤ p * k + A` for all `k ≥ k₀`.
-/

namespace DavenportC53

section InductiveMethod

/-- Multiplication by `p` as an additive group homomorphism `ZMod m →+ ZMod (p * m)`. -/
def mulLeftHomZMod (p m : ℕ) [NeZero m] [NeZero (p * m)] : ZMod m →+ ZMod (p * m) where
  toFun x := (p * x.val : ℕ)
  map_zero' := by simp
  map_add' x y := by
    have hmod : (x + y).val = (x.val + y.val) % m := ZMod.val_add x y
    rw [hmod]
    have hdiv : p * ((x.val + y.val) % m) + p * m * ((x.val + y.val) / m) = p * (x.val + y.val) := by
      have := Nat.mod_add_div (x.val + y.val) m
      calc p * ((x.val + y.val) % m) + p * m * ((x.val + y.val) / m)
          = p * ((x.val + y.val) % m + m * ((x.val + y.val) / m)) := by ring
        _ = p * (x.val + y.val) := by rw [this]
    have hcast := congrArg (Nat.cast (R := ZMod (p * m))) hdiv
    simp only [Nat.cast_add, Nat.cast_mul] at hcast
    have hpm : (p : ZMod (p * m)) * (m : ZMod (p * m)) = 0 := by
      rw [← Nat.cast_mul, ZMod.natCast_self]
    rw [hpm, zero_mul, add_zero, mul_add] at hcast
    simpa [Nat.cast_mul] using hcast

/-- If `y : ZMod (p * m)` projects to `0` in `ZMod p`, then `y = mulLeftHomZMod p m (y.val / p)`. -/
lemma mulLeftHomZMod_div_eq {p m : ℕ} [NeZero p] [NeZero m] [NeZero (p * m)]
    (y : ZMod (p * m)) (hy : ZMod.castHom (dvd_mul_right p m) (ZMod p) y = 0) :
    mulLeftHomZMod p m ((y.val / p : ℕ) : ZMod m) = y := by
  have hp : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hdvd : p ∣ y.val := by
    have hcast : (y.val : ZMod p) = 0 := by
      have h1 : ZMod.castHom (dvd_mul_right p m) (ZMod p) (y.val : ZMod (p * m)) = (y.val : ZMod p) := by
        simp
      rw [ZMod.natCast_zmod_val] at h1
      rw [← h1, hy]
    exact (ZMod.natCast_eq_zero_iff y.val p).mp hcast
  have hlt : y.val / p < m := by
    have hy_lt : y.val < p * m := y.val_lt
    exact (Nat.div_lt_iff_lt_mul hp).mpr (by nlinarith)
  dsimp [mulLeftHomZMod]
  rw [ZMod.val_natCast_of_lt hlt, Nat.mul_div_cancel' hdvd, ZMod.natCast_zmod_val]

/-- **Lemma 2 (Inductive Method)**: For all `p, m ≥ 1`,
`D(C_{pm}^3) ≤ D_{D(C_m^3)}(C_p^3)`. -/
theorem davenportConstant_mul_le (p m : ℕ) [NeZero p] [NeZero m] :
    letI : NeZero (p * m) := ⟨mul_ne_zero (NeZero.ne p) (NeZero.ne m)⟩
    Constant53.davenportConstant (Fin 3 → ZMod (p * m)) ≤
      kDavenport (Constant53.davenportConstant (Fin 3 → ZMod m)) (Fin 3 → ZMod p) := by
  let : NeZero (p * m) := ⟨mul_ne_zero (NeZero.ne p) (NeZero.ne m)⟩
  set k := Constant53.davenportConstant (Fin 3 → ZMod m)
  set l := kDavenport k (Fin 3 → ZMod p)
  apply davenportConstant_le_of_forall
  intro S
  let π : (Fin 3 → ZMod (p * m)) →+ (Fin 3 → ZMod p) :=
    AddMonoidHom.pi fun c =>
      (ZMod.castHom (dvd_mul_right p m) (ZMod p)).toAddMonoidHom.comp (Pi.evalAddMonoidHom _ c)
  let μ : (Fin 3 → ZMod m) →+ (Fin 3 → ZMod (p * m)) :=
    AddMonoidHom.pi fun c => (mulLeftHomZMod p m).comp (Pi.evalAddMonoidHom _ c)
  obtain ⟨f, hne, hsum, hdisj⟩ := hasDisjointZeroSums_of_kDavenport_le (G := Fin 3 → ZMod p) le_rfl (π ∘ S)
  let g : Fin k → (Fin 3 → ZMod (p * m)) := fun j => ∑ x ∈ f j, S x
  let T : Fin k → (Fin 3 → ZMod m) := fun j c => ((g j c).val / p : ℕ)
  have hμT : ∀ j : Fin k, μ (T j) = g j := by
    intro j
    ext c
    have hπ : π (g j) = 0 := by
      dsimp [g]
      rw [map_sum]
      exact hsum j
    have hc : ZMod.castHom (dvd_mul_right p m) (ZMod p) (g j c) = 0 := by
      have := congrArg (fun v : Fin 3 → ZMod p => v c) hπ
      simpa [π] using this
    exact mulLeftHomZMod_div_eq (g j c) hc
  obtain ⟨J, hJne, hJsum⟩ := hasZeroSum_of_davenportConstant_le (G := Fin 3 → ZMod m) le_rfl T
  refine ⟨J.biUnion f, ?_, ?_⟩
  · rcases hJne with ⟨j, hj⟩
    rcases hne j with ⟨x, hx⟩
    exact ⟨x, Finset.mem_biUnion.mpr ⟨j, hj, hx⟩⟩
  · rw [Finset.sum_biUnion (fun a _ b _ hab => hdisj hab)]
    have hsum_eq : ∑ j ∈ J, ∑ x ∈ f j, S x = ∑ j ∈ J, μ (T j) :=
      Finset.sum_congr rfl fun j _ => (hμT j).symm
    rw [hsum_eq, ← map_sum, hJsum, map_zero]

end InductiveMethod

section FreezeSchmid

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- If `1 ≤ L` and every element of `G` satisfies `L • g = 0`, then `{l | ∀ S : Fin l → G, HasBoundedZeroSum L S}`
is nonempty (witnessed by `(L - 1) * |G| + 1` via pigeonhole). -/
lemma sLeConstant_set_nonempty_of_nsmul_eq_zero {L : ℕ} (hL : 1 ≤ L) (hexp : ∀ g : G, L • g = 0) :
    {l : ℕ | ∀ S : Fin l → G, HasBoundedZeroSum L S}.Nonempty := by
  classical
  refine ⟨(L - 1) * Fintype.card G + 1, fun S => ?_⟩
  have hcard : Fintype.card G * (L - 1) < Fintype.card (Fin ((L - 1) * Fintype.card G + 1)) := by
    simp only [Fintype.card_fin]
    nlinarith
  obtain ⟨g, hg⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card S hcard
  have hle : L ≤ (Finset.univ.filter (fun i => S i = g)).card := by omega
  obtain ⟨I, hIsub, hIcard⟩ := Finset.exists_subset_card_eq hle
  refine ⟨I, Finset.card_pos.mp (by omega), le_of_eq hIcard, ?_⟩
  have hconst : ∑ i ∈ I, S i = ∑ _i ∈ I, g :=
    Finset.sum_congr rfl fun i hi => (Finset.mem_filter.mp (hIsub hi)).2
  rw [hconst, Finset.sum_const, hIcard, hexp g]

/-- For `G = Fin 3 → ZMod p` (`p ≥ 1`), if `L ≥ p`, then the defining set of `sLeConstant L G`
is nonempty. -/
lemma sLeConstant_set_nonempty_zmod_cube {p L : ℕ} [NeZero p] (hpL : p ≤ L) :
    {l : ℕ | ∀ S : Fin l → (Fin 3 → ZMod p), HasBoundedZeroSum L S}.Nonempty := by
  have hp : 1 ≤ p := Nat.pos_of_ne_zero (NeZero.ne p)
  obtain ⟨B, hB⟩ := sLeConstant_set_nonempty_of_nsmul_eq_zero (G := Fin 3 → ZMod p) hp (fun g => by
    ext i; simp [nsmul_eq_mul])
  refine ⟨B, fun S => ?_⟩
  obtain ⟨I, hne, hcard, hsum⟩ := hB S
  exact ⟨I, hne, hcard.trans hpL, hsum⟩

/-- Helper: given a `Finset` `R ⊆ Fin n` of size `≥ D_k(G)`, `S` restricted to `R` has `k` pairwise
disjoint nonempty zero-sum subsequences all contained in `R`. -/
lemma exists_disjoint_zeroSums_subset {k n : ℕ} {S : Fin n → G} {R : Finset (Fin n)}
    (hR : kDavenport k G ≤ R.card) :
    ∃ f : Fin k → Finset (Fin n),
      (∀ i, f i ⊆ R) ∧ (∀ i, (f i).Nonempty) ∧
      (∀ i, ∑ x ∈ f i, S x = 0) ∧ Pairwise (fun i j => Disjoint (f i) (f j)) := by
  let e : Fin R.card ≃ R := (Fintype.equivFinOfCardEq (by simp)).symm
  let SR : Fin R.card → G := fun i => S (e i).val
  obtain ⟨f, hne, hsum, hdisj⟩ := hasDisjointZeroSums_of_kDavenport_le (G := G) hR SR
  let emb : Fin R.card ↪ Fin n :=
    ⟨fun i => (e i).val, fun a b h => e.injective (Subtype.ext h)⟩
  refine ⟨fun i => (f i).map emb, ?_, ?_, ?_, ?_⟩
  · intro i x hx
    rcases Finset.mem_map.mp hx with ⟨u, _, rfl⟩
    exact (e u).property
  · intro i; exact (hne i).map
  · intro i; rw [Finset.sum_map]; exact hsum i
  · intro i j hij; exact (Finset.disjoint_map emb).mpr (hdisj hij)

/-- **Lemma 3 (Freeze–Schmid Proposition 3.1)**:
For any finite abelian group `G`, `k : ℕ`, `L : ℕ`, if the defining set of `sLeConstant L G`
is nonempty, then
`D_{k+1}(G) ≤ max (D_k(G) + L) (s_{≤ L}(G) - 1)`. -/
theorem kDavenport_succ_le {k L : ℕ}
    (hne_set : {l : ℕ | ∀ S : Fin l → G, HasBoundedZeroSum L S}.Nonempty) :
    kDavenport (k + 1) G ≤ max (kDavenport k G + L) (sLeConstant L G - 1) := by
  set M := max (kDavenport k G + L) (sLeConstant L G - 1)
  have hM₁ : kDavenport k G + L ≤ M := le_max_left _ _
  have hM₂ : sLeConstant L G ≤ M + 1 := by
    have : sLeConstant L G - 1 ≤ M := le_max_right _ _
    omega
  apply kDavenport_le_of_forall
  intro S
  -- Append -∑ S to form T : Fin (M + 1) → G with total sum 0
  let T : Fin (M + 1) → G := Fin.snoc S (-(∑ x : Fin M, S x))
  have hTsum : ∑ x : Fin (M + 1), T x = 0 := by
    rw [Fin.sum_univ_castSucc]
    simp [T]
  -- Extract a nonempty zero-sum subsequence U of T with |U| ≤ L
  have hmem := Nat.sInf_mem hne_set
  obtain ⟨U, hUne, hUcard, hUsum⟩ :=
    hasBoundedZeroSum_mono hM₂ (hmem (fun i => T (Fin.castLE hM₂ i)))
  by_cases hlast : Fin.last M ∈ U
  · -- Case A: the appended element Fin.last M is in U.
    -- Then R := (Finset.univ \ U) lives entirely inside Fin M, has sum 0, and |R| ≥ D_k(G) + 1.
    let R : Finset (Fin M) := Finset.univ.filter (fun x : Fin M => x.castSucc ∉ U)
    have hRcard : kDavenport k G + 1 ≤ R.card := by
      -- Map U \ {Fin.last M} into Fin M
      have hcard_eq : R.card + (U.erase (Fin.last M)).card = M := by
        have hbij : (U.erase (Fin.last M)).card =
            (Finset.univ.filter (fun x : Fin M => x.castSucc ∈ U)).card := by
          refine Finset.card_bij (fun y hy => ⟨y.val, ?_⟩) ?_ ?_ ?_
          · rw [Finset.mem_erase] at hy
            have := y.isLt
            have hne' : y.val ≠ M := fun h => hy.1 (Fin.ext h)
            omega
          · intro y hy
            rw [Finset.mem_erase] at hy
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            have heq : (⟨y.val, by
                have := y.isLt
                have hne' : y.val ≠ M := fun h => hy.1 (Fin.ext h)
                omega⟩ : Fin M).castSucc = y := Fin.ext rfl
            rw [heq]; exact hy.2
          · intro a _ b _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
          · intro x hx
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
            refine ⟨x.castSucc, ?_, Fin.ext rfl⟩
            rw [Finset.mem_erase]
            exact ⟨Fin.castSucc_ne_last x, hx⟩
        rw [hbij]
        have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin M)))
          (p := fun x : Fin M => x.castSucc ∉ U)
        simp only [not_not, Finset.card_univ, Fintype.card_fin] at hpart
        exact hpart
      have hUerase : (U.erase (Fin.last M)).card + 1 = U.card :=
        Finset.card_erase_add_one hlast
      omega
    have hRsum : ∑ x ∈ R, S x = 0 := by
      have hcompl : ∑ y ∈ Finset.univ \ U, T y = 0 := by
        have hsplit := Finset.sum_sdiff (Finset.subset_univ U) (f := T)
        rw [hUsum, add_zero] at hsplit
        rw [hsplit, hTsum]
      have hbij : ∑ x ∈ R, S x = ∑ y ∈ Finset.univ \ U, T y := by
        refine Finset.sum_bij (fun x _ => x.castSucc) ?_ ?_ ?_ ?_
        · intro x hx
          simp only [R, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff] at hx ⊢
          exact hx
        · intro a _ b _ h; exact Fin.castSucc_injective M h
        · intro y hy
          rw [Finset.mem_sdiff] at hy
          have hne' : y ≠ Fin.last M := fun h => hy.2 (h ▸ hlast)
          refine ⟨⟨y.val, by have := y.isLt; have : y.val ≠ M := fun h => hne' (Fin.ext h); omega⟩,
            ?_, Fin.ext rfl⟩
          simp only [R, Finset.mem_filter, Finset.mem_univ, true_and]
          have hcast : (⟨y.val, by have := y.isLt; have : y.val ≠ M := fun h => hne' (Fin.ext h); omega⟩ : Fin M).castSucc = y := Fin.ext rfl
          rw [hcast]
          exact hy.2
        · intro x _; simp [T]
      rw [hbij, hcompl]
    -- Pick one element x₀ ∈ R; R \ {x₀} has size ≥ D_k(G), so it has k disjoint zero-sums f_0..f_{k-1}
    have hRne : R.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨x₀, hx₀⟩ := hRne
    have hR'_card : kDavenport k G ≤ (R.erase x₀).card := by
      have := Finset.card_erase_add_one hx₀; omega
    obtain ⟨f, hfsub, hfne, hfsum, hfdisj⟩ := exists_disjoint_zeroSums_subset (S := S) hR'_card
    let unionF : Finset (Fin M) := Finset.univ.biUnion f
    let lastSet : Finset (Fin M) := R \ unionF
    have hunion_sub : unionF ⊆ R := by
      intro x hx
      rcases Finset.mem_biUnion.mp hx with ⟨i, _, hxi⟩
      exact Finset.erase_subset x₀ R (hfsub i hxi)
    have hx₀_not : x₀ ∉ unionF := by
      intro hx
      rcases Finset.mem_biUnion.mp hx with ⟨i, _, hxi⟩
      exact (Finset.mem_erase.mp (hfsub i hxi)).1 rfl
    refine ⟨Fin.snoc f lastSet, ?_, ?_, ?_⟩
    · intro i
      refine Fin.lastCases ?_ ?_ i
      · simp only [Fin.snoc_last]
        exact ⟨x₀, Finset.mem_sdiff.mpr ⟨hx₀, hx₀_not⟩⟩
      · intro j; simp only [Fin.snoc_castSucc]; exact hfne j
    · intro i
      refine Fin.lastCases ?_ ?_ i
      · simp only [Fin.snoc_last]
        have hsplit := Finset.sum_sdiff hunion_sub (f := S)
        have hunion_sum : ∑ x ∈ unionF, S x = 0 := by
          dsimp [unionF]
          rw [Finset.sum_biUnion (fun a _ b _ hab => hfdisj hab)]
          exact Finset.sum_eq_zero fun j _ => hfsum j
        rw [hunion_sum, add_zero] at hsplit
        rw [hsplit, hRsum]
      · intro j; simp only [Fin.snoc_castSucc]; exact hfsum j
    · intro i j hij
      have hdisj_last : ∀ a : Fin k, Disjoint (f a) lastSet := by
        intro a
        rw [Finset.disjoint_left]
        intro x hxa hxl
        rw [Finset.mem_sdiff] at hxl
        exact hxl.2 (Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ a, hxa⟩)
      revert hij
      refine Fin.lastCases ?_ ?_ i
      · refine Fin.lastCases (fun h => absurd rfl h) (fun b _ => by simpa using (hdisj_last b).symm) j
      · intro a
        refine Fin.lastCases (fun _ => by simpa using hdisj_last a) ?_ j
        intro b hab
        have hab' : a ≠ b := fun h => hab (by rw [h])
        simpa using hfdisj hab'
  · -- Case B: Fin.last M ∉ U.
    -- Then U lives entirely in Fin M, and R := Finset.univ \ U_M has size M - |U| ≥ D_k(G).
    let UM : Finset (Fin M) := Finset.univ.filter (fun x : Fin M => x.castSucc ∈ U)
    let R : Finset (Fin M) := Finset.univ \ UM
    have hUM_card : UM.card = U.card := by
      refine Finset.card_bij (fun x _ => x.castSucc) ?_ ?_ ?_
      · intro x hx; exact (Finset.mem_filter.mp hx).2
      · intro a _ b _ h; exact Fin.castSucc_injective M h
      · intro y hy
        have hne' : y ≠ Fin.last M := fun h => hlast (h ▸ hy)
        refine ⟨⟨y.val, by have := y.isLt; have : y.val ≠ M := fun h => hne' (Fin.ext h); omega⟩,
          ?_, Fin.ext rfl⟩
        simp only [UM, Finset.mem_filter, Finset.mem_univ, true_and]
        have hcast : (⟨y.val, by have := y.isLt; have : y.val ≠ M := fun h => hne' (Fin.ext h); omega⟩ : Fin M).castSucc = y := Fin.ext rfl
        rw [hcast]
        exact hy
    have hUM_ne : UM.Nonempty := Finset.card_pos.mp (hUM_card ▸ hUne.card_pos)
    have hUM_sum : ∑ x ∈ UM, S x = 0 := by
      have hbij : ∑ x ∈ UM, S x = ∑ y ∈ U, T y := by
        refine Finset.sum_bij (fun x _ => x.castSucc) ?_ ?_ ?_ ?_
        · intro x hx; exact (Finset.mem_filter.mp hx).2
        · intro a _ b _ h; exact Fin.castSucc_injective M h
        · intro y hy
          have hne' : y ≠ Fin.last M := fun h => hlast (h ▸ hy)
          refine ⟨⟨y.val, by have := y.isLt; have : y.val ≠ M := fun h => hne' (Fin.ext h); omega⟩,
            ?_, Fin.ext rfl⟩
          simp only [UM, Finset.mem_filter, Finset.mem_univ, true_and]
          have hcast : (⟨y.val, by have := y.isLt; have : y.val ≠ M := fun h => hne' (Fin.ext h); omega⟩ : Fin M).castSucc = y := Fin.ext rfl
          rw [hcast]
          exact hy
        · intro x _; simp [T]
      rw [hbij, hUsum]
    have hRcard : kDavenport k G ≤ R.card := by
      dsimp [R]
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ UM), Finset.card_univ, Fintype.card_fin,
          hUM_card]
      omega
    obtain ⟨f, hfsub, hfne, hfsum, hfdisj⟩ := exists_disjoint_zeroSums_subset (S := S) hRcard
    refine ⟨Fin.snoc f UM, ?_, ?_, ?_⟩
    · intro i
      refine Fin.lastCases (by simp [hUM_ne]) (fun j => by simp [hfne j]) i
    · intro i
      refine Fin.lastCases (by simp [hUM_sum]) (fun j => by simp [hfsum j]) i
    · intro i j hij
      have hdisj_last : ∀ a : Fin k, Disjoint (f a) UM := by
        intro a
        rw [Finset.disjoint_left]
        intro x hxa hxu
        have := hfsub a hxa
        rw [Finset.mem_sdiff] at this
        exact this.2 hxu
      revert hij
      refine Fin.lastCases ?_ ?_ i
      · refine Fin.lastCases (fun h => absurd rfl h) (fun b _ => by simpa using (hdisj_last b).symm) j
      · intro a
        refine Fin.lastCases (fun _ => by simpa using hdisj_last a) ?_ j
        intro b hab
        have hab' : a ≠ b := fun h => hab (by rw [h])
        simpa using hfdisj hab'

/-- Convenient corollary: if `sLeConstant L G ≤ B`, then `D_{k+1}(G) ≤ max (D_k(G) + L) (B - 1)`. -/
lemma kDavenport_succ_le_of_sLe_le {k L B : ℕ}
    (hne_set : {l : ℕ | ∀ S : Fin l → G, HasBoundedZeroSum L S}.Nonempty)
    (hB : sLeConstant L G ≤ B) :
    kDavenport (k + 1) G ≤ max (kDavenport k G + L) (B - 1) := by
  have h := kDavenport_succ_le (G := G) (k := k) hne_set
  omega

/-- Iterated step lemma: if `D_{k₀}(G) ≤ D₀`, `s_{≤ L}(G) ≤ B`, and `B - 1 ≤ D₀ + L`,
then `D_{k₀ + t}(G) ≤ D₀ + t * L` for all `t : ℕ`. -/
lemma kDavenport_add_le_of_step {k₀ D₀ L B : ℕ}
    (hne_set : {l : ℕ | ∀ S : Fin l → G, HasBoundedZeroSum L S}.Nonempty)
    (hD₀ : kDavenport k₀ G ≤ D₀) (hB : sLeConstant L G ≤ B) (hguard : B - 1 ≤ D₀ + L) :
    ∀ t : ℕ, kDavenport (k₀ + t) G ≤ D₀ + t * L := by
  intro t
  induction t with
  | zero => simpa using hD₀
  | succ t ih =>
    have hstep := kDavenport_succ_le_of_sLe_le (G := G) (k := k₀ + t) hne_set hB
    have h1 : k₀ + (t + 1) = (k₀ + t) + 1 := by omega
    rw [h1]
    have hmul : D₀ + (t + 1) * L = (D₀ + t * L) + L := by ring
    rw [hmul]
    omega

/-- Linear stabilization lemma: if `D_{k₀}(G) ≤ p * k₀ + A` and `s_{≤ p}(G) - 1 ≤ p * (k₀ + 1) + A`,
then `D_k(G) ≤ p * k + A` for all `k ≥ k₀`. -/
lemma kDavenport_linear_of_base {k₀ p A B : ℕ}
    (hne_set : {l : ℕ | ∀ S : Fin l → G, HasBoundedZeroSum p S}.Nonempty)
    (hbase : kDavenport k₀ G ≤ p * k₀ + A)
    (hB : sLeConstant p G ≤ B)
    (hguard : B - 1 ≤ p * (k₀ + 1) + A) :
    ∀ k : ℕ, k₀ ≤ k → kDavenport k G ≤ p * k + A := by
  intro k hk
  have h := kDavenport_add_le_of_step (G := G) (k₀ := k₀) (D₀ := p * k₀ + A) (L := p) (B := B)
    hne_set hbase hB (by nlinarith) (k - k₀)
  have h1 : k₀ + (k - k₀) = k := by omega
  rw [h1] at h
  have h2 : p * k₀ + A + (k - k₀) * p = p * k + A := by
    have : (k - k₀) * p + k₀ * p = k * p := by rw [← Nat.add_mul, Nat.sub_add_cancel hk]
    linarith
  linarith

end FreezeSchmid

end DavenportC53
