/-
Copyright (c) 2026 Chucheng Xiang. All rights reserved.
Released under MIT license as described in the file LICENSE.
Ported to Lean v4.36.0 module system from xccElephant/davenport-c53-lean (MIT).
-/
module

public import Mathlib
public import DavenportC53.Defs
public import DavenportC53.GroupRingOlson
public import DavenportC53.FreezeSchmid
public import DavenportC53.DoubleDavenport
public import DavenportC53.HanZhang

@[expose] public section

open scoped BigOperators

/-!
# Local `k`-Fold Davenport Bounds for Small Primes and Universal Prime Bound

This module establishes:
1. Exact local bounds for `p = 2` (`kDavenport_two_linear`: `D_k(C_2^3) ≤ 2 * k + 3` for `k ≥ 2`)
   and `p = 3` (`kDavenport_three_linear`: `D_k(C_3^3) ≤ 3 * k + 6` for `k ≥ 3`, via Bhowmik–
   Schlage-Puchta and Zhang 2023 Theorem 1.6).
2. Iterated Bhowmik–Schlage-Puchta ladder `kDavenport_bsp_iter` for odd primes `p ≥ 5`.
3. Universal `J^2`-interpolation closed-form bound `kDavenport_universal_phase2`:
   `D_k(C_p^3) ≤ p * k + (355 * p - 507) / 54` for every prime `p ≥ 7` and `k ≥ 12`.
-/

namespace DavenportC53

section PrimeTwo

lemma add_self_zmod2 (x : Fin 3 → ZMod 2) : x + x = 0 := by
  ext i
  simp only [Pi.add_apply, Pi.zero_apply]
  generalize x i = a
  fin_cases a <;> decide

/-- `s_{≤ 3}(C_2^3) ≤ 5` by elementary pigeonhole. -/
theorem sLeConstant_two_three_le :
    sLeConstant 3 (Fin 3 → ZMod 2) ≤ 5 := by
  apply sLeConstant_le_of_forall
  intro S
  by_cases h0 : ∃ i : Fin 5, S i = 0
  · rcases h0 with ⟨i, hi⟩
    exact ⟨{i}, Finset.singleton_nonempty i, by simp, by simp [hi]⟩
  push Not at h0
  by_cases hdup : ∃ i j : Fin 5, i ≠ j ∧ S i = S j
  · rcases hdup with ⟨i, j, hij, heq⟩
    refine ⟨{i, j}, ⟨i, Finset.mem_insert_self i _⟩, ?_, ?_⟩
    · rw [Finset.card_pair hij]; omega
    · rw [Finset.sum_pair hij, heq, add_self_zmod2]
  push Not at hdup
  have hinj : Function.Injective S := fun a b h => by
    by_contra hab; exact hdup a b hab h
  let A : Finset (Fin 3 → ZMod 2) := (Finset.univ.erase (0 : Fin 5)).image S
  let B : Finset (Fin 3 → ZMod 2) := (Finset.univ.erase (0 : Fin 5)).image (fun i => S 0 + S i)
  let U : Finset (Fin 3 → ZMod 2) := (Finset.univ.erase 0).erase (S 0)
  have hAU : A ⊆ U := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
    rw [Finset.mem_erase] at hi
    simp only [U, Finset.mem_erase, Finset.mem_univ, and_true]
    exact ⟨fun h => hi.1 (hinj h), h0 i⟩
  have hBU : B ⊆ U := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
    rw [Finset.mem_erase] at hi
    simp only [U, Finset.mem_erase, Finset.mem_univ, and_true]
    refine ⟨fun h => h0 i (add_left_cancel (show S 0 + S i = S 0 + 0 by rw [h, add_zero])),
      fun h => hi.1 (hinj ?_)⟩
    have h1 : S i = -S 0 := eq_neg_of_add_eq_zero_right h
    have h2 : -S 0 = S 0 := (eq_neg_of_add_eq_zero_left (add_self_zmod2 (S 0))).symm
    rw [h1, h2]
  have hAcard : A.card = 4 := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin]
  have hBcard : B.card = 4 := by
    have hinjB : Function.Injective (fun i : Fin 5 => S 0 + S i) := fun a b h => hinj (add_left_cancel h)
    rw [Finset.card_image_of_injective _ hinjB, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin]
  have hUcard : U.card = 6 := by
    have hmem : S 0 ∈ (Finset.univ : Finset (Fin 3 → ZMod 2)).erase 0 :=
      Finset.mem_erase.mpr ⟨h0 0, Finset.mem_univ _⟩
    rw [Finset.card_erase_of_mem hmem, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ]
    decide
  have hnotdisj : ¬ Disjoint A B := by
    intro hdisj
    have hle : (A ∪ B).card ≤ U.card := Finset.card_le_card (Finset.union_subset hAU hBU)
    rw [Finset.card_union_of_disjoint hdisj, hAcard, hBcard, hUcard] at hle
    omega
  rw [Finset.not_disjoint_iff] at hnotdisj
  rcases hnotdisj with ⟨x, hxA, hxB⟩
  rcases Finset.mem_image.mp hxA with ⟨i, hi, rfl⟩
  rcases Finset.mem_image.mp hxB with ⟨j, hj, hji⟩
  rw [Finset.mem_erase] at hi hj
  have hij : i ≠ j := by
    intro h; subst h
    have : S 0 + S i = 0 + S i := by rw [hji, zero_add]
    exact h0 0 (add_right_cancel this)
  refine ⟨{0, i, j}, ⟨0, Finset.mem_insert_self 0 _⟩, ?_, ?_⟩
  · calc ({0, i, j} : Finset (Fin 5)).card
        ≤ ({i, j} : Finset (Fin 5)).card + 1 := Finset.card_insert_le _ _
      _ ≤ 3 := by rw [Finset.card_pair hij]
  · have h0not : (0 : Fin 5) ∉ ({i, j} : Finset (Fin 5)) := by
      simp [Ne.symm hi.1, Ne.symm hj.1]
    rw [Finset.sum_insert h0not, Finset.sum_pair hij]
    calc S 0 + (S i + S j) = (S 0 + S j) + S i := by abel
      _ = S i + S i := by rw [hji]
      _ = 0 := add_self_zmod2 (S i)

/-- `η(C_2^3) = s_{≤ 2}(C_2^3) ≤ 8` by pigeonhole on the 7 nonzero elements of `C_2^3`. -/
theorem etaConstant_two_le :
    etaConstant 2 (Fin 3 → ZMod 2) ≤ 8 := by
  apply sLeConstant_le_of_forall
  intro S
  by_cases h0 : ∃ i : Fin 8, S i = 0
  · rcases h0 with ⟨i, hi⟩
    exact ⟨{i}, Finset.singleton_nonempty i, by simp, by simp [hi]⟩
  push Not at h0
  have hcard : Fintype.card {x : Fin 3 → ZMod 2 // x ≠ 0} < Fintype.card (Fin 8) := by
    have : Fintype.card {x : Fin 3 → ZMod 2 // x ≠ 0} = 7 := by decide
    simp [this]
  obtain ⟨i, j, hij, heq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun k : Fin 8 => (⟨S k, h0 k⟩ : {x : Fin 3 → ZMod 2 // x ≠ 0})) hcard
  have hSij : S i = S j := congrArg Subtype.val heq
  refine ⟨{i, j}, ⟨i, Finset.mem_insert_self i _⟩, ?_, ?_⟩
  · rw [Finset.card_pair hij]
  · rw [Finset.sum_pair hij, hSij, add_self_zmod2]

/-- `D_k(C_2^3) ≤ 2 * k + 3` for all `k ≥ 2`. -/
theorem kDavenport_two_linear :
    ∀ k : ℕ, 2 ≤ k → kDavenport k (Fin 3 → ZMod 2) ≤ 2 * k + 3 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hD1 : kDavenport 1 (Fin 3 → ZMod 2) ≤ 4 := by
    rw [← davenportConstant_eq_kDavenport_one, davenportConstant_prime 2]
  have hD2 : kDavenport 2 (Fin 3 → ZMod 2) ≤ 7 := by
    have h := kDavenport_succ_le_of_sLe_le (G := Fin 3 → ZMod 2) (k := 1) (L := 3) (B := 5)
      (sLeConstant_set_nonempty_zmod_cube (by omega)) sLeConstant_two_three_le
    exact h.trans (by omega)
  exact kDavenport_linear_of_base (G := Fin 3 → ZMod 2) (k₀ := 2) (p := 2) (A := 3) (B := 8)
    (sLeConstant_set_nonempty_zmod_cube le_rfl) hD2 etaConstant_two_le (by omega)

end PrimeTwo

section PrimeThree

/-- **Shiwen Zhang (2023) Theorem 1.6 at `p = 3`**: `s_{≤ 4}(C_3^3) ≤ 10`, proved in 20 lines
from Olson's congruence at `r = 0, 1, 2, 3`. -/
theorem sLeConstant_three_four_le :
    sLeConstant 4 (Fin 3 → ZMod 3) ≤ 10 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  apply sLeConstant_le_of_forall
  intro S
  by_contra hno
  unfold HasBoundedZeroSum at hno
  push Not at hno
  have hlow : ∀ j : ℕ, 1 ≤ j → j ≤ 4 → zeroSumCount S j = 0 := by
    intro j hj1 hj4
    unfold zeroSumCount
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro I _ hI
    exact hno I (Finset.card_pos.mp (by omega)) (by omega) hI.2
  have hsplit_zero : ∀ j : ℕ, 8 ≤ j → j ≤ 9 → zeroSumCount S j = 0 := by
    intro j hj8 hj9
    unfold zeroSumCount
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro Z _ hZ
    obtain ⟨z₀, hz₀⟩ : Z.Nonempty := Finset.card_pos.mp (by omega)
    let Z' := Z.erase z₀
    have hZ'_card : 7 ≤ Z'.card := by
      have h1 : Z'.card + 1 = Z.card := Finset.card_erase_add_one hz₀
      omega
    let e : Fin Z'.card ≃ Z' := (Fintype.equivFinOfCardEq (by simp)).symm
    have hD : Constant53.davenportConstant (Fin 3 → ZMod 3) ≤ Z'.card := by
      rw [davenportConstant_prime 3]; omega
    obtain ⟨Y₀, hY₀ne, hY₀sum⟩ :=
      hasZeroSum_of_davenportConstant_le (G := Fin 3 → ZMod 3) hD (fun i => S (e i).val)
    let emb : Fin Z'.card ↪ Fin 10 := ⟨fun i => (e i).val, fun a b h => e.injective (Subtype.ext h)⟩
    let Y : Finset (Fin 10) := Y₀.map emb
    have hYsub' : Y ⊆ Z' := fun x hx => by
      rcases Finset.mem_map.mp hx with ⟨i, _, rfl⟩; exact (e i).property
    have hYsub : Y ⊆ Z := hYsub'.trans (Finset.erase_subset z₀ Z)
    have hYne : Y.Nonempty := hY₀ne.map
    have hYsum : ∑ x ∈ Y, S x = 0 := by rw [Finset.sum_map]; exact hY₀sum
    let W : Finset (Fin 10) := Z \ Y
    have hWne : W.Nonempty := ⟨z₀, Finset.mem_sdiff.mpr ⟨hz₀, fun hx => (Finset.mem_erase.mp (hYsub' hx)).1 rfl⟩⟩
    have hWsum : ∑ x ∈ W, S x = 0 := by
      have hsp := Finset.sum_sdiff hYsub (f := S)
      rw [hYsum, add_zero] at hsp; rw [hsp, hZ.2]
    have hcards : Y.card + W.card = j := by
      rw [Finset.card_sdiff_of_subset hYsub, hZ.1]
      have := Finset.card_le_card hYsub; omega
    by_cases hYle : Y.card ≤ 4
    · exact hno Y hYne hYle hYsum
    · exact hno W hWne (by omega) hWsum
  have hN0 : zeroSumCount S 0 = 1 := by
    unfold zeroSumCount
    have : Finset.univ.filter (fun I : Finset (Fin 10) => I.card = 0 ∧ ∑ x ∈ I, S x = 0) = {∅} := by
      ext I; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Finset.card_eq_zero]
      exact ⟨And.left, by rintro rfl; exact ⟨rfl, Finset.sum_empty⟩⟩
    rw [this, Finset.card_singleton]
  have hN10_le : zeroSumCount S 10 ≤ 1 := by
    unfold zeroSumCount
    have hsub : Finset.univ.filter (fun I : Finset (Fin 10) => I.card = 10 ∧ ∑ x ∈ I, S x = 0) ⊆ {Finset.univ} := by
      intro I hI
      rw [Finset.mem_filter] at hI
      rw [Finset.mem_singleton]
      exact Finset.eq_univ_of_card I (by simpa using hI.2.1)
    exact (Finset.card_le_card hsub).trans (by simp)
  have hOlson : ∀ m ≤ 3,
      (Nat.choose 10 m : ZMod 3) -
      (Nat.choose 5 m : ZMod 3) * (zeroSumCount S 5 : ZMod 3) +
      (Nat.choose 4 m : ZMod 3) * (zeroSumCount S 6 : ZMod 3) -
      (Nat.choose 3 m : ZMod 3) * (zeroSumCount S 7 : ZMod 3) +
      (Nat.choose 0 m : ZMod 3) * (zeroSumCount S 10 : ZMod 3) = 0 := by
    intro m hm
    have h := olson_zeroSumCount_congruence 3 10 m (by omega) (by omega) S
    have hr11 : Finset.range 11 = {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10} := by decide
    rw [hr11] at h
    repeat rw [Finset.sum_insert (by decide)] at h
    rw [Finset.sum_singleton] at h
    rw [hN0, hlow 1 (by omega) (by omega), hlow 2 (by omega) (by omega),
        hlow 3 (by omega) (by omega), hlow 4 (by omega) (by omega),
        hsplit_zero 8 (by omega) (by omega), hsplit_zero 9 (by omega) (by omega)] at h
    have hp5 : (-1 : ZMod 3) ^ 5 = -1 := by ring
    have hp6 : (-1 : ZMod 3) ^ 6 = 1 := by ring
    have hp7 : (-1 : ZMod 3) ^ 7 = -1 := by ring
    have hp10 : (-1 : ZMod 3) ^ 10 = 1 := by ring
    rw [hp5, hp6, hp7, hp10] at h
    simp only [Nat.sub_zero, pow_zero, one_mul, Nat.cast_one, mul_one, Nat.cast_zero, mul_zero,
      zero_add] at h
    linear_combination h
  set n5 : ZMod 3 := (zeroSumCount S 5 : ZMod 3)
  set n6 : ZMod 3 := (zeroSumCount S 6 : ZMod 3)
  set n7 : ZMod 3 := (zeroSumCount S 7 : ZMod 3)
  set n10 : ZMod 3 := (zeroSumCount S 10 : ZMod 3)
  have eq0 : 1 - n5 + n6 - n7 + n10 = 0 := by have h := hOlson 0 (by omega); norm_num at h; exact h
  have eq1 : (10 : ZMod 3) - 5 * n5 + 4 * n6 - 3 * n7 = 0 := by
    have h := hOlson 1 (by omega); norm_num at h; exact h
  have eq2 : (45 : ZMod 3) - 10 * n5 + 6 * n6 - 3 * n7 = 0 := by
    have h := hOlson 2 (by omega)
    have c10 : Nat.choose 10 2 = 45 := by decide
    have c5 : Nat.choose 5 2 = 10 := by decide
    have c4 : Nat.choose 4 2 = 6 := by decide
    have c3 : Nat.choose 3 2 = 3 := by decide
    rw [c10, c5, c4, c3] at h; norm_num at h; exact h
  have eq3 : (120 : ZMod 3) - 10 * n5 + 4 * n6 - n7 = 0 := by
    have h := hOlson 3 (by omega)
    have c10 : Nat.choose 10 3 = 120 := by decide
    have c5 : Nat.choose 5 3 = 10 := by decide
    have c4 : Nat.choose 4 3 = 4 := by decide
    have c3 : Nat.choose 3 3 = 1 := by decide
    rw [c10, c5, c4, c3] at h; norm_num at h; exact h
  have hn10 : n10 = 2 := by
    have h3 : (3 : ZMod 3) = 0 := ZMod.natCast_self 3
    have hn5 : n5 = 0 := by linear_combination -eq2 + (15 - 3 * n5 + 2 * n6 - n7) * h3
    have hn6 : n6 = 2 := by linear_combination eq1 - (4 - 2 * n5 + n6 - n7) * h3 - hn5
    have hn7 : n7 = 2 := by linear_combination -eq3 + (40 - 3 * n5 + n6) * h3 - hn5 + hn6
    linear_combination eq0 + hn5 - hn6 + hn7 - h3
  have h01 : zeroSumCount S 10 = 0 ∨ zeroSumCount S 10 = 1 := by omega
  rcases h01 with h | h
  · have : (0 : ZMod 3) = (2 : ZMod 3) := by
      rw [← hn10]; dsimp [n10]; rw [h]; simp
    have hmod : 0 ≡ 2 [MOD 3] := (ZMod.natCast_eq_natCast_iff 0 2 3).mp (by simpa using this)
    exact absurd hmod (by decide)
  · have : (1 : ZMod 3) = (2 : ZMod 3) := by
      rw [← hn10]; dsimp [n10]; rw [h]; simp
    have hmod : 1 ≡ 2 [MOD 3] := (ZMod.natCast_eq_natCast_iff 1 2 3).mp (by simpa using this)
    exact absurd hmod (by decide)

/-- Finite 16-case sign check for `𝔽_3^2` cap sets. -/
lemma zmod3_signs_zero_triple (a b c d : ZMod 3)
    (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) (hc : c = 1 ∨ c = -1) (hd : d = 1 ∨ d = -1) :
    a • (![1, 0] : Fin 2 → ZMod 3) + b • ![0, 1] + c • ![1, 1] = 0 ∨
    a • (![1, 0] : Fin 2 → ZMod 3) + b • ![0, 1] + d • ![1, 2] = 0 ∨
    a • (![1, 0] : Fin 2 → ZMod 3) + c • ![1, 1] + d • ![1, 2] = 0 ∨
    b • (![0, 1] : Fin 2 → ZMod 3) + c • ![1, 1] + d • ![1, 2] = 0 := by
  decide +revert

/-- Cap set bound in `𝔽_3^2`: any subset `C ⊆ Fin 2 → ZMod 3` of size `≥ 5` contains 3 distinct
elements summing to `0`. -/
lemma cap_set_f3_sq (C : Finset (Fin 2 → ZMod 3)) (hC : 5 ≤ C.card) :
    ∃ x ∈ C, ∃ y ∈ C, ∃ z ∈ C, x ≠ y ∧ y ≠ z ∧ x ≠ z ∧ x + y + z = 0 := by
  have hCne : C.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨c₀, hc₀⟩ := hCne
  let C' : Finset (Fin 2 → ZMod 3) := C.image (fun x => x - c₀)
  have hC'card : 5 ≤ C'.card := by
    rw [Finset.card_image_of_injective _ (fun a b h => sub_left_inj.mp h)]; exact hC
  have h0C' : (0 : Fin 2 → ZMod 3) ∈ C' := Finset.mem_image.mpr ⟨c₀, hc₀, sub_self c₀⟩
  suffices h : ∃ a ∈ C', ∃ b ∈ C', ∃ c ∈ C', a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ a + b + c = 0 by
    rcases h with ⟨_, ha, _, hb, _, hc, hab, hbc, hac, hsum⟩
    rcases Finset.mem_image.mp ha with ⟨x, hx, rfl⟩
    rcases Finset.mem_image.mp hb with ⟨y, hy, rfl⟩
    rcases Finset.mem_image.mp hc with ⟨z, hz, rfl⟩
    refine ⟨x, hx, y, hy, z, hz, fun h => hab (by rw [h]), fun h => hbc (by rw [h]),
      fun h => hac (by rw [h]), ?_⟩
    have h3 : c₀ + c₀ + c₀ = 0 := by
      ext i; simp only [Pi.add_apply, Pi.zero_apply]; generalize c₀ i = a; fin_cases a <;> decide
    calc x + y + z = (x - c₀) + (y - c₀) + (z - c₀) + (c₀ + c₀ + c₀) := by abel
      _ = 0 := by rw [hsum, h3, add_zero]
  by_cases hopp : ∃ u ∈ C', u ≠ 0 ∧ -u ∈ C'
  · rcases hopp with ⟨u, hu, hu0, hneg⟩
    have hune : u ≠ -u := by
      intro h
      have h2 : u + u = 0 := by rw [← add_neg_cancel u, ← h]
      apply hu0; ext i
      have hi := congrArg (fun f : Fin 2 → ZMod 3 => f i) h2
      simp only [Pi.add_apply, Pi.zero_apply] at hi
      generalize hxi : u i = a at hi ⊢
      fin_cases a
      · rfl
      · exact absurd hi (by decide)
      · exact absurd hi (by decide)
    exact ⟨0, h0C', u, hu, -u, hneg, Ne.symm hu0, hune, fun h => hu0 (neg_eq_zero.mp h.symm), by simp⟩
  push Not at hopp
  let v₁ : Fin 2 → ZMod 3 := ![1, 0]
  let v₂ : Fin 2 → ZMod 3 := ![0, 1]
  let v₃ : Fin 2 → ZMod 3 := ![1, 1]
  let v₄ : Fin 2 → ZMod 3 := ![1, 2]
  have hcover : ∀ u : Fin 2 → ZMod 3, u ≠ 0 →
      u = v₁ ∨ u = -v₁ ∨ u = v₂ ∨ u = -v₂ ∨ u = v₃ ∨ u = -v₃ ∨ u = v₄ ∨ u = -v₄ := by
    decide
  have hpair_mem : ∀ w : Fin 2 → ZMod 3, w ≠ 0 →
      (C'.filter (fun u => u = w ∨ u = -w)).card ≤ 1 := by
    intro w hw
    rw [Finset.card_le_one]
    intro a ha b hb
    rw [Finset.mem_filter] at ha hb
    rcases ha.2 with ha' | ha' <;> rcases hb.2 with hb' | hb'
    · rw [ha', hb']
    · exact absurd (hb' ▸ hb.1) (hopp w (ha' ▸ ha.1) hw)
    · exact absurd (ha' ▸ ha.1) (hopp w (hb' ▸ hb.1) hw)
    · rw [ha', hb']
  let P₁ := C'.filter (fun u => u = v₁ ∨ u = -v₁)
  let P₂ := C'.filter (fun u => u = v₂ ∨ u = -v₂)
  let P₃ := C'.filter (fun u => u = v₃ ∨ u = -v₃)
  let P₄ := C'.filter (fun u => u = v₄ ∨ u = -v₄)
  have hsub : C'.erase 0 ⊆ P₁ ∪ P₂ ∪ P₃ ∪ P₄ := by
    intro u hu
    rw [Finset.mem_erase] at hu
    simp only [Finset.mem_union, P₁, P₂, P₃, P₄, Finset.mem_filter]
    rcases hcover u hu.1 with h | h | h | h | h | h | h | h <;> tauto
  have hcard4 : 4 ≤ (C'.erase 0).card := by
    have := Finset.card_erase_add_one h0C'; omega
  have hP1 : P₁.card ≤ 1 := hpair_mem v₁ (by decide)
  have hP2 : P₂.card ≤ 1 := hpair_mem v₂ (by decide)
  have hP3 : P₃.card ≤ 1 := hpair_mem v₃ (by decide)
  have hP4 : P₄.card ≤ 1 := hpair_mem v₄ (by decide)
  have hsum_le : (C'.erase 0).card ≤ P₁.card + P₂.card + P₃.card + P₄.card := by
    calc (C'.erase 0).card
        ≤ (P₁ ∪ P₂ ∪ P₃ ∪ P₄).card := Finset.card_le_card hsub
      _ ≤ (P₁ ∪ P₂ ∪ P₃).card + P₄.card := Finset.card_union_le _ _
      _ ≤ (P₁ ∪ P₂).card + P₃.card + P₄.card := by linarith [Finset.card_union_le (P₁ ∪ P₂) P₃]
      _ ≤ P₁.card + P₂.card + P₃.card + P₄.card := by linarith [Finset.card_union_le P₁ P₂]
  obtain ⟨u₁, hu₁⟩ : P₁.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨u₂, hu₂⟩ : P₂.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨u₃, hu₃⟩ : P₃.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨u₄, hu₄⟩ : P₄.Nonempty := Finset.card_pos.mp (by omega)
  rw [Finset.mem_filter] at hu₁ hu₂ hu₃ hu₄
  have hex_sign : ∀ (u v : Fin 2 → ZMod 3), (u = v ∨ u = -v) → ∃ s : ZMod 3, (s = 1 ∨ s = -1) ∧ u = s • v := by
    intro u v huv
    rcases huv with rfl | rfl
    · exact ⟨1, Or.inl rfl, by simp⟩
    · exact ⟨-1, Or.inr rfl, by simp⟩
  obtain ⟨s₁, hs₁, rfl⟩ := hex_sign u₁ v₁ hu₁.2
  obtain ⟨s₂, hs₂, rfl⟩ := hex_sign u₂ v₂ hu₂.2
  obtain ⟨s₃, hs₃, rfl⟩ := hex_sign u₃ v₃ hu₃.2
  obtain ⟨s₄, hs₄, rfl⟩ := hex_sign u₄ v₄ hu₄.2
  have hne12 : s₁ • v₁ ≠ s₂ • v₂ := by rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl <;> decide
  have hne13 : s₁ • v₁ ≠ s₃ • v₃ := by rcases hs₁ with rfl | rfl <;> rcases hs₃ with rfl | rfl <;> decide
  have hne14 : s₁ • v₁ ≠ s₄ • v₄ := by rcases hs₁ with rfl | rfl <;> rcases hs₄ with rfl | rfl <;> decide
  have hne23 : s₂ • v₂ ≠ s₃ • v₃ := by rcases hs₂ with rfl | rfl <;> rcases hs₃ with rfl | rfl <;> decide
  have hne24 : s₂ • v₂ ≠ s₄ • v₄ := by rcases hs₂ with rfl | rfl <;> rcases hs₄ with rfl | rfl <;> decide
  have hne34 : s₃ • v₃ ≠ s₄ • v₄ := by rcases hs₃ with rfl | rfl <;> rcases hs₄ with rfl | rfl <;> decide
  rcases zmod3_signs_zero_triple s₁ s₂ s₃ s₄ hs₁ hs₂ hs₃ hs₄ with h | h | h | h
  · exact ⟨s₁ • v₁, hu₁.1, s₂ • v₂, hu₂.1, s₃ • v₃, hu₃.1, hne12, hne23, hne13, h⟩
  · exact ⟨s₁ • v₁, hu₁.1, s₂ • v₂, hu₂.1, s₄ • v₄, hu₄.1, hne12, hne24, hne14, h⟩
  · exact ⟨s₁ • v₁, hu₁.1, s₃ • v₃, hu₃.1, s₄ • v₄, hu₄.1, hne13, hne34, hne14, h⟩
  · exact ⟨s₂ • v₂, hu₂.1, s₃ • v₃, hu₃.1, s₄ • v₄, hu₄.1, hne23, hne34, hne24, h⟩

/-- Any coset of a linear plane `P = {x : Fin 3 → ZMod 3 | v · x = c}` (`v ≠ 0`) is in
affine-line-preserving bijection with `Fin 2 → ZMod 3`, so any subset of size `≥ 5`
contains 3 distinct elements summing to `0`. -/
lemma cap_set_plane_f3 (v : Fin 3 → ZMod 3) (hv : v ≠ 0) (c : ZMod 3)
    (C : Finset (Fin 3 → ZMod 3)) (hCplane : ∀ x ∈ C, ∑ i : Fin 3, v i * x i = c)
    (hC : 5 ≤ C.card) :
    ∃ x ∈ C, ∃ y ∈ C, ∃ z ∈ C, x ≠ y ∧ y ≠ z ∧ x ≠ z ∧ x + y + z = 0 := by
  have hk : ∃ k : Fin 3, v k ≠ 0 := by
    by_contra hall; push Not at hall; exact hv (funext hall)
  obtain ⟨k, hvk⟩ := hk
  let proj : (Fin 3 → ZMod 3) → (Fin 2 → ZMod 3) := fun x i => x (k.succAbove i)
  have hinj : Set.InjOn proj C := by
    intro x hx y hy hxy
    have hother : ∀ j : Fin 3, j ≠ k → x j = y j := by
      intro j hjk
      obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hjk
      exact congrArg (fun g => g i) hxy
    have hdot : ∑ j : Fin 3, v j * x j = ∑ j : Fin 3, v j * y j := by
      rw [hCplane x hx, hCplane y hy]
    have hkx : v k * x k = v k * y k := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k),
          ← Finset.add_sum_erase _ _ (Finset.mem_univ k)] at hdot
      have hrest : ∑ j ∈ Finset.univ.erase k, v j * x j = ∑ j ∈ Finset.univ.erase k, v j * y j :=
        Finset.sum_congr rfl fun j hj => by rw [hother j (Finset.ne_of_mem_erase hj)]
      rw [hrest] at hdot
      exact add_right_cancel hdot
    have hkeq : x k = y k := mul_left_cancel₀ hvk hkx
    ext j
    by_cases hjk : j = k
    · rwa [hjk]
    · exact hother j hjk
  have hcard : 5 ≤ (C.image proj).card := by
    rw [Finset.card_image_of_injOn hinj]; exact hC
  obtain ⟨_, ha, _, hb, _, hc', hab, hbc, hac, hsum⟩ := cap_set_f3_sq (C.image proj) hcard
  rcases Finset.mem_image.mp ha with ⟨x, hx, rfl⟩
  rcases Finset.mem_image.mp hb with ⟨y, hy, rfl⟩
  rcases Finset.mem_image.mp hc' with ⟨z, hz, rfl⟩
  refine ⟨x, hx, y, hy, z, hz, fun h => hab (by rw [h]), fun h => hbc (by rw [h]),
    fun h => hac (by rw [h]), ?_⟩
  have hother : ∀ j : Fin 3, j ≠ k → (x + y + z) j = 0 := by
    intro j hjk
    obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hjk
    have := congrArg (fun g : Fin 2 → ZMod 3 => g i) hsum
    simpa [proj] using this
  have hsum_dot : ∑ j : Fin 3, v j * (x + y + z) j = 0 := by
    have h1 : ∑ j : Fin 3, v j * (x + y + z) j =
        (∑ j : Fin 3, v j * x j) + (∑ j : Fin 3, v j * y j) + (∑ j : Fin 3, v j * z j) := by
      simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
    rw [h1, hCplane x hx, hCplane y hy, hCplane z hz]
    fin_cases c <;> decide
  rw [Finset.sum_eq_single k] at hsum_dot
  · have hkz : (x + y + z) k = 0 := (mul_eq_zero.mp hsum_dot).resolve_left hvk
    ext j
    by_cases hjk : j = k
    · rwa [hjk]
    · exact hother j hjk
  · intro j _ hjk; rw [hother j hjk, mul_zero]
  · intro h; exact absurd (Finset.mem_univ k) h

/-- Every subset `A ⊆ 𝔽_3^3 \ {0}` with `A ∩ (-A) = ∅` and no 3 distinct elements summing to `0`
has cardinality at most `8`. -/
lemma cap_set_f3_cube_le_eight (A : Finset (Fin 3 → ZMod 3))
    (h0 : (0 : Fin 3 → ZMod 3) ∉ A)
    (hopp : ∀ x ∈ A, -x ∉ A)
    (h3 : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x ≠ y → y ≠ z → x ≠ z → x + y + z ≠ 0) :
    A.card ≤ 8 := by
  have hplane_le3 : ∀ v : Fin 3 → ZMod 3, v ≠ 0 →
      (A.filter (fun x => ∑ i : Fin 3, v i * x i = 0)).card ≤ 3 := by
    intro v hv
    by_contra hgt
    push Not at hgt
    let C := insert (0 : Fin 3 → ZMod 3) (A.filter (fun x => ∑ i : Fin 3, v i * x i = 0))
    have h0not : (0 : Fin 3 → ZMod 3) ∉ A.filter (fun x => ∑ i : Fin 3, v i * x i = 0) :=
      fun h => h0 (Finset.mem_filter.mp h).1
    have hCcard : 5 ≤ C.card := by rw [Finset.card_insert_of_notMem h0not]; omega
    have hCplane : ∀ x ∈ C, ∑ i : Fin 3, v i * x i = 0 := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · simp
      · exact (Finset.mem_filter.mp hx').2
    obtain ⟨x, hx, y, hy, z, hz, hxy, hyz, hxz, hsum⟩ := cap_set_plane_f3 v hv 0 C hCplane hCcard
    rcases Finset.mem_insert.mp hx with rfl | hx' <;>
    rcases Finset.mem_insert.mp hy with rfl | hy' <;>
    rcases Finset.mem_insert.mp hz with rfl | hz'
    · exact hxy rfl
    · exact hxy rfl
    · exact hxz rfl
    · rw [zero_add] at hsum
      exact hopp y (Finset.mem_filter.mp hy').1 (by rw [← eq_neg_of_add_eq_zero_right hsum]; exact (Finset.mem_filter.mp hz').1)
    · exact hyz rfl
    · rw [add_zero] at hsum
      exact hopp x (Finset.mem_filter.mp hx').1 (by rw [← eq_neg_of_add_eq_zero_right hsum]; exact (Finset.mem_filter.mp hz').1)
    · rw [add_zero] at hsum
      exact hopp x (Finset.mem_filter.mp hx').1 (by rw [← eq_neg_of_add_eq_zero_right hsum]; exact (Finset.mem_filter.mp hy').1)
    · exact h3 x (Finset.mem_filter.mp hx').1 y (Finset.mem_filter.mp hy').1 z (Finset.mem_filter.mp hz').1 hxy hyz hxz hsum
  have horth_count : ∀ x : Fin 3 → ZMod 3, x ≠ 0 →
      ((Finset.univ.erase (0 : Fin 3 → ZMod 3)).filter (fun v => ∑ i : Fin 3, v i * x i = 0)).card = 8 := by
    decide
  have hcross_count : ∀ a x : Fin 3 → ZMod 3, a ≠ 0 → x ≠ 0 → x ≠ a → x ≠ -a →
      ((Finset.univ.erase (0 : Fin 3 → ZMod 3)).filter
        (fun v => ∑ i : Fin 3, v i * a i = 0 ∧ ∑ i : Fin 3, v i * x i = 0)).card = 2 := by
    decide
  by_contra hgt
  push Not at hgt
  have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨a, ha⟩ := hAne
  have ha0 : a ≠ 0 := fun h => h0 (h ▸ ha)
  have hdouble_a :
      ∑ v ∈ (Finset.univ.erase (0 : Fin 3 → ZMod 3)).filter (fun v => ∑ i : Fin 3, v i * a i = 0),
        ((A.erase a).filter (fun x => ∑ i : Fin 3, v i * x i = 0)).card =
      2 * (A.erase a).card := by
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    have hinner : ∀ x ∈ A.erase a,
        ∑ v ∈ (Finset.univ.erase (0 : Fin 3 → ZMod 3)).filter (fun v => ∑ i : Fin 3, v i * a i = 0),
          (if ∑ i : Fin 3, v i * x i = 0 then 1 else 0) = 2 := by
      intro x hx
      rw [Finset.mem_erase] at hx
      rw [← Finset.card_filter, Finset.filter_filter]
      exact hcross_count a x ha0 (fun h => h0 (h ▸ hx.2)) hx.1 (fun h => hopp a ha (h ▸ hx.2))
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul, mul_comm]
  have hle2_each : ∀ v ∈ (Finset.univ.erase (0 : Fin 3 → ZMod 3)).filter (fun v => ∑ i : Fin 3, v i * a i = 0),
      ((A.erase a).filter (fun x => ∑ i : Fin 3, v i * x i = 0)).card ≤ 2 := by
    intro v hv
    rw [Finset.mem_filter, Finset.mem_erase] at hv
    have hle3 := hplane_le3 v hv.1.1
    have hamem : a ∈ A.filter (fun x => ∑ i : Fin 3, v i * x i = 0) := Finset.mem_filter.mpr ⟨ha, hv.2⟩
    have heq : (A.erase a).filter (fun x => ∑ i : Fin 3, v i * x i = 0) =
        (A.filter (fun x => ∑ i : Fin 3, v i * x i = 0)).erase a := by
      ext x; simp [Finset.mem_filter, Finset.mem_erase]; tauto
    rw [heq]
    have := Finset.card_erase_add_one hamem
    omega
  have hsum_ub :
      ∑ v ∈ (Finset.univ.erase (0 : Fin 3 → ZMod 3)).filter (fun v => ∑ i : Fin 3, v i * a i = 0),
        ((A.erase a).filter (fun x => ∑ i : Fin 3, v i * x i = 0)).card ≤ 16 := by
    calc _ ≤ ∑ _v ∈ (Finset.univ.erase (0 : Fin 3 → ZMod 3)).filter (fun v => ∑ i : Fin 3, v i * a i = 0), 2 :=
          Finset.sum_le_sum hle2_each
      _ = 16 := by rw [Finset.sum_const, horth_count a ha0]; rfl
  have hAcard9 : A.card = 9 := by
    have := Finset.card_erase_add_one ha; omega
  have hzero_or_three : ∀ v ∈ Finset.univ.erase (0 : Fin 3 → ZMod 3),
      (A.filter (fun x => ∑ i : Fin 3, v i * x i = 0)).card = 0 ∨
      (A.filter (fun x => ∑ i : Fin 3, v i * x i = 0)).card = 3 := by
    intro v hv
    by_cases hne : (A.filter (fun x => ∑ i : Fin 3, v i * x i = 0)).Nonempty
    · right
      obtain ⟨a', ha'⟩ := hne
      rw [Finset.mem_filter] at ha'
      have ha'0 : a' ≠ 0 := fun h => h0 (h ▸ ha'.1)
      have hdouble_a' :
          ∑ w ∈ (Finset.univ.erase (0 : Fin 3 → ZMod 3)).filter (fun w => ∑ i : Fin 3, w i * a' i = 0),
            ((A.erase a').filter (fun x => ∑ i : Fin 3, w i * x i = 0)).card = 16 := by
        simp_rw [Finset.card_filter]
        rw [Finset.sum_comm]
        have hinner : ∀ x ∈ A.erase a',
            ∑ w ∈ (Finset.univ.erase (0 : Fin 3 → ZMod 3)).filter (fun w => ∑ i : Fin 3, w i * a' i = 0),
              (if ∑ i : Fin 3, w i * x i = 0 then 1 else 0) = 2 := by
          intro x hx
          rw [Finset.mem_erase] at hx
          rw [← Finset.card_filter, Finset.filter_filter]
          exact hcross_count a' x ha'0 (fun h => h0 (h ▸ hx.2)) hx.1 (fun h => hopp a' ha'.1 (h ▸ hx.2))
        rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul]
        have := Finset.card_erase_add_one ha'.1; omega
      have hle2' : ∀ w ∈ (Finset.univ.erase (0 : Fin 3 → ZMod 3)).filter (fun w => ∑ i : Fin 3, w i * a' i = 0),
          ((A.erase a').filter (fun x => ∑ i : Fin 3, w i * x i = 0)).card ≤ 2 := by
        intro w hw
        rw [Finset.mem_filter, Finset.mem_erase] at hw
        have hle3 := hplane_le3 w hw.1.1
        have hamem : a' ∈ A.filter (fun x => ∑ i : Fin 3, w i * x i = 0) := Finset.mem_filter.mpr ⟨ha'.1, hw.2⟩
        have heq : (A.erase a').filter (fun x => ∑ i : Fin 3, w i * x i = 0) =
            (A.filter (fun x => ∑ i : Fin 3, w i * x i = 0)).erase a' := by
          ext x; simp [Finset.mem_filter, Finset.mem_erase]; tauto
        rw [heq]
        have := Finset.card_erase_add_one hamem; omega
      have hv_mem : v ∈ (Finset.univ.erase (0 : Fin 3 → ZMod 3)).filter (fun w => ∑ i : Fin 3, w i * a' i = 0) :=
        Finset.mem_filter.mpr ⟨hv, ha'.2⟩
      have hsum_eq :
          ∑ w ∈ (Finset.univ.erase (0 : Fin 3 → ZMod 3)).filter (fun w => ∑ i : Fin 3, w i * a' i = 0),
            ((A.erase a').filter (fun x => ∑ i : Fin 3, w i * x i = 0)).card =
          ∑ _w ∈ (Finset.univ.erase (0 : Fin 3 → ZMod 3)).filter (fun w => ∑ i : Fin 3, w i * a' i = 0), 2 := by
        rw [hdouble_a', Finset.sum_const, horth_count a' ha'0]; rfl
      have hv2 : ((A.erase a').filter (fun x => ∑ i : Fin 3, v i * x i = 0)).card = 2 := by
        by_contra hlt2
        have hlt : ((A.erase a').filter (fun x => ∑ i : Fin 3, v i * x i = 0)).card < 2 := by
          have := hle2' v hv_mem; omega
        have hstrict := Finset.sum_lt_sum hle2' ⟨v, hv_mem, hlt⟩
        omega
      have hamem : a' ∈ A.filter (fun x => ∑ i : Fin 3, v i * x i = 0) := Finset.mem_filter.mpr ⟨ha'.1, ha'.2⟩
      have heq : (A.erase a').filter (fun x => ∑ i : Fin 3, v i * x i = 0) =
          (A.filter (fun x => ∑ i : Fin 3, v i * x i = 0)).erase a' := by
        ext x; simp [Finset.mem_filter, Finset.mem_erase]; tauto
      rw [heq] at hv2
      have := Finset.card_erase_add_one hamem; omega
    · left; exact Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hne)
  have htot_sum :
      ∑ v ∈ Finset.univ.erase (0 : Fin 3 → ZMod 3),
        (A.filter (fun x => ∑ i : Fin 3, v i * x i = 0)).card = 72 := by
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    have hinner : ∀ x ∈ A,
        ∑ v ∈ Finset.univ.erase (0 : Fin 3 → ZMod 3),
          (if ∑ i : Fin 3, v i * x i = 0 then 1 else 0) = 8 := by
      intro x hx
      rw [← Finset.card_filter]
      exact horth_count x (fun h => h0 (h ▸ hx))
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, hAcard9]; rfl
  have hex_disj : ∃ v₀ ∈ Finset.univ.erase (0 : Fin 3 → ZMod 3),
      (A.filter (fun x => ∑ i : Fin 3, v₀ i * x i = 0)).card = 0 := by
    by_contra hall
    push Not at hall
    have h3all : ∀ v ∈ Finset.univ.erase (0 : Fin 3 → ZMod 3),
        (A.filter (fun x => ∑ i : Fin 3, v i * x i = 0)).card = 3 := fun v hv =>
      (hzero_or_three v hv).resolve_left (hall v hv)
    rw [Finset.sum_congr rfl h3all, Finset.sum_const] at htot_sum
    have hcard26 : (Finset.univ.erase (0 : Fin 3 → ZMod 3)).card = 26 := by decide
    rw [hcard26] at htot_sum
    norm_num at htot_sum
  obtain ⟨v₀, hv₀mem, hv₀zero⟩ := hex_disj
  have hv₀ne : v₀ ≠ 0 := (Finset.mem_erase.mp hv₀mem).1
  let A₁ := A.filter (fun x => ∑ i : Fin 3, v₀ i * x i = 1)
  let A₂ := A.filter (fun x => ∑ i : Fin 3, v₀ i * x i = 2)
  have hpart : A = A₁ ∪ A₂ := by
    ext x
    simp only [Finset.mem_union, A₁, A₂, Finset.mem_filter]
    constructor
    · intro hx
      have hne0 : ∑ i : Fin 3, v₀ i * x i ≠ 0 := by
        intro h0'
        have hmem : x ∈ A.filter (fun x => ∑ i : Fin 3, v₀ i * x i = 0) := Finset.mem_filter.mpr ⟨hx, h0'⟩
        rw [Finset.card_eq_zero] at hv₀zero; simp [hv₀zero] at hmem
      have hval : ∀ z : ZMod 3, z = 0 ∨ z = 1 ∨ z = 2 := by decide
      rcases hval (∑ i : Fin 3, v₀ i * x i) with h | h | h
      · exact absurd h hne0
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr ⟨hx, h⟩
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
  have hcard_sum : 9 ≤ A₁.card + A₂.card := by
    rw [← hAcard9, hpart]; exact Finset.card_union_le A₁ A₂
  by_cases h1 : 5 ≤ A₁.card
  · obtain ⟨x, hx, y, hy, z, hz, hxy, hyz, hxz, hsum⟩ :=
      cap_set_plane_f3 v₀ hv₀ne 1 A₁ (fun x hx => (Finset.mem_filter.mp hx).2) h1
    exact h3 x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1 z (Finset.mem_filter.mp hz).1 hxy hyz hxz hsum
  · have h2 : 5 ≤ A₂.card := by omega
    obtain ⟨x, hx, y, hy, z, hz, hxy, hyz, hxz, hsum⟩ :=
      cap_set_plane_f3 v₀ hv₀ne 2 A₂ (fun x hx => (Finset.mem_filter.mp hx).2) h2
    exact h3 x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1 z (Finset.mem_filter.mp hz).1 hxy hyz hxz hsum

/-- `η(C_3^3) ≤ 17` from the cap-set bound `|A| ≤ 8` in `𝔽_3^3`. -/
theorem etaConstant_three_le :
    etaConstant 3 (Fin 3 → ZMod 3) ≤ 17 := by
  apply sLeConstant_le_of_forall
  intro S
  by_contra hno
  unfold HasBoundedZeroSum at hno
  push Not at hno
  let A : Finset (Fin 3 → ZMod 3) := Finset.univ.image S
  have h0 : (0 : Fin 3 → ZMod 3) ∉ A := by
    intro h
    rcases Finset.mem_image.mp h with ⟨i, _, hi⟩
    exact hno {i} (Finset.singleton_nonempty i) (by simp) (by simp [hi])
  have hopp : ∀ x ∈ A, -x ∉ A := by
    intro x hx hneg
    rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp hneg with ⟨j, _, hj⟩
    have hij : i ≠ j := by
      intro h; subst h
      have h2 : S i + S i = 0 := by
        calc S i + S i = S i + (-S i) := by rw [← hj]
          _ = 0 := add_neg_cancel (S i)
      have hSi0 : S i = 0 := by
        ext k; have hk := congrArg (fun f : Fin 3 → ZMod 3 => f k) h2
        simp only [Pi.add_apply, Pi.zero_apply] at hk
        generalize hval : S i k = a at hk ⊢
        fin_cases a
        · rfl
        · exact absurd hk (by decide)
        · exact absurd hk (by decide)
      exact h0 (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hSi0⟩)
    exact hno {i, j} ⟨i, Finset.mem_insert_self i _⟩ (by rw [Finset.card_pair hij]; omega)
      (by rw [Finset.sum_pair hij, hj, add_neg_cancel])
  have h3 : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x ≠ y → y ≠ z → x ≠ z → x + y + z ≠ 0 := by
    intro x hx y hy z hz hxy hyz hxz hsum
    rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩
    rcases Finset.mem_image.mp hz with ⟨k, _, rfl⟩
    have hij : i ≠ j := fun h => hxy (by rw [h])
    have hjk : j ≠ k := fun h => hyz (by rw [h])
    have hik : i ≠ k := fun h => hxz (by rw [h])
    have hi_not : i ∉ ({j, k} : Finset (Fin 17)) := by simp [hij, hik]
    exact hno {i, j, k} ⟨i, Finset.mem_insert_self i _⟩
      (by rw [Finset.card_insert_of_notMem hi_not, Finset.card_pair hjk])
      (by rw [Finset.sum_insert hi_not, Finset.sum_pair hjk, ← add_assoc]; exact hsum)
  have hAcard : A.card ≤ 8 := cap_set_f3_cube_le_eight A h0 hopp h3
  have hfiber : ∀ x ∈ A, (Finset.univ.filter (fun i : Fin 17 => S i = x)).card ≤ 2 := by
    intro x _
    by_contra hgt; push Not at hgt
    have hge3 : 3 ≤ (Finset.univ.filter (fun i : Fin 17 => S i = x)).card := by omega
    obtain ⟨I, hIsub, hIcard⟩ := Finset.exists_subset_card_eq hge3
    have hIsum : ∑ i ∈ I, S i = 0 := by
      have : ∑ i ∈ I, S i = ∑ _i ∈ I, x := Finset.sum_congr rfl fun i hi => (Finset.mem_filter.mp (hIsub hi)).2
      rw [this, Finset.sum_const, hIcard]
      ext k; simp only [Pi.smul_apply, nsmul_eq_mul, Pi.zero_apply]
      generalize x k = a; fin_cases a <;> decide
    exact hno I (Finset.card_pos.mp (by omega)) (by omega) hIsum
  have htot : (Finset.univ : Finset (Fin 17)).card =
      ∑ x ∈ A, (Finset.univ.filter (fun i : Fin 17 => S i = x)).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := S) (t := A) (fun i _ => Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)]
  have hle16 : (Finset.univ : Finset (Fin 17)).card ≤ 16 := by
    calc (Finset.univ : Finset (Fin 17)).card
        = ∑ x ∈ A, (Finset.univ.filter (fun i : Fin 17 => S i = x)).card := htot
      _ ≤ ∑ _x ∈ A, 2 := Finset.sum_le_sum hfiber
      _ = A.card * 2 := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ 16 := by omega
  simp at hle16

/-- `D_k(C_3^3) ≤ 3 * k + 6` for all `k ≥ 3`. -/
theorem kDavenport_three_linear :
    ∀ k : ℕ, 3 ≤ k → kDavenport k (Fin 3 → ZMod 3) ≤ 3 * k + 6 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hD1 : kDavenport 1 (Fin 3 → ZMod 3) ≤ 7 := by
    rw [← davenportConstant_eq_kDavenport_one, davenportConstant_prime 3]
  have hne4 : {l : ℕ | ∀ S : Fin l → (Fin 3 → ZMod 3), HasBoundedZeroSum 4 S}.Nonempty :=
    sLeConstant_set_nonempty_zmod_cube (by omega)
  have hD2 : kDavenport 2 (Fin 3 → ZMod 3) ≤ 11 := by
    have h := kDavenport_succ_le_of_sLe_le (G := Fin 3 → ZMod 3) (k := 1) (L := 4) (B := 10)
      hne4 sLeConstant_three_four_le
    exact h.trans (by omega)
  have hD3 : kDavenport 3 (Fin 3 → ZMod 3) ≤ 15 := by
    have h := kDavenport_succ_le_of_sLe_le (G := Fin 3 → ZMod 3) (k := 2) (L := 4) (B := 10)
      hne4 sLeConstant_three_four_le
    exact h.trans (by omega)
  exact kDavenport_linear_of_base (G := Fin 3 → ZMod 3) (k₀ := 3) (p := 3) (A := 6) (B := 17)
    (sLeConstant_set_nonempty_zmod_cube le_rfl) hD3 etaConstant_three_le (by omega)

end PrimeThree

section PrimeFiveAndLarger

/-- Helper: iterated BSP step from `D_2(C_p^3) ≤ (9p - 5)/2` using `s_{≤ (3p-1)/2}(C_p^3) ≤ 6p - 3`
for any prime `p ≥ 5`. -/
lemma kDavenport_bsp_iter (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) (t : ℕ) :
    kDavenport (2 + t) (Fin 3 → ZMod p) ≤ (9 * p - 5) / 2 + t * ((3 * p - 1) / 2) := by
  have hp_odd : Odd p := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  rcases hp_odd with ⟨m, hm⟩
  have hne : {l : ℕ | ∀ S : Fin l → (Fin 3 → ZMod p), HasBoundedZeroSum ((3 * p - 1) / 2) S}.Nonempty :=
    sLeConstant_set_nonempty_zmod_cube (by omega)
  exact kDavenport_add_le_of_step (G := Fin 3 → ZMod p) (k₀ := 2)
    (D₀ := (9 * p - 5) / 2) (L := (3 * p - 1) / 2) (B := 6 * p - 3)
    hne (kDavenport_two_le p hp5) (sLeConstant_bsp_le p (by omega)) (by omega) t

/-- **Universal Local Bound (3-step `J^2`-interpolation closed form)**:
For every prime `p ≥ 7` and `k ≥ 12`,
`D_k(C_p^3) ≤ p * k + (355 * p - 507) / 54`. -/
theorem kDavenport_universal_phase2 (p : ℕ) [Fact p.Prime] (hp7 : 7 ≤ p) :
    ∀ k : ℕ, 12 ≤ k → kDavenport k (Fin 3 → ZMod p) ≤ p * k + (355 * p - 507) / 54 := by
  have hp_odd : Odd p := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  rcases hp_odd with ⟨m, hm⟩
  have hD9 : kDavenport 9 (Fin 3 → ZMod p) ≤ 15 * p - 6 := by
    have h := kDavenport_bsp_iter p (by omega) 7
    have heq : (9 * p - 5) / 2 + 7 * ((3 * p - 1) / 2) = 15 * p - 6 := by omega
    rwa [heq] at h
  let r₂ : ℕ := (p - 6) / 3
  have hr₂ : 2 * r₂ ≤ p - 3 := by omega
  have hD10 : kDavenport 10 (Fin 3 → ZMod p) ≤ (49 * p - 24) / 3 := by
    have h := kDavenport_succ_le_of_sLe_le (G := Fin 3 → ZMod p) (k := 9) (L := p + r₂)
      (B := 19 * p - 30 - 8 * r₂) (sLeConstant_set_nonempty_zmod_cube (by omega))
      (sLeConstant_j2_interp_le p r₂ (by omega) hr₂)
    exact h.trans (by omega)
  let r₃ : ℕ := (5 * p - 27) / 27
  have hr₃ : 2 * r₃ ≤ p - 3 := by omega
  have hD11 : kDavenport 11 (Fin 3 → ZMod p) ≤ (473 * p - 243) / 27 := by
    have h := kDavenport_succ_le_of_sLe_le (G := Fin 3 → ZMod p) (k := 10) (L := p + r₃)
      (B := 19 * p - 30 - 8 * r₃) (sLeConstant_set_nonempty_zmod_cube (by omega))
      (sLeConstant_j2_interp_le p r₃ (by omega) hr₃)
    exact h.trans (by omega)
  let r₄ : ℕ := (p - 7) / 18
  have hr₄ : 2 * r₄ ≤ p - 3 := by omega
  have hD12 : kDavenport 12 (Fin 3 → ZMod p) ≤ p * 12 + (355 * p - 507) / 54 := by
    have h := kDavenport_succ_le_of_sLe_le (G := Fin 3 → ZMod p) (k := 11) (L := p + r₄)
      (B := 19 * p - 30 - 8 * r₄) (sLeConstant_set_nonempty_zmod_cube (by omega))
      (sLeConstant_j2_interp_le p r₄ (by omega) hr₄)
    exact h.trans (by omega)
  exact kDavenport_linear_of_base (G := Fin 3 → ZMod p) (k₀ := 12) (p := p)
    (A := (355 * p - 507) / 54) (B := 19 * p - 30)
    (sLeConstant_set_nonempty_zmod_cube le_rfl) hD12
    (etaConstant_cube_le p (by omega)) (by omega)

end PrimeFiveAndLarger

end DavenportC53
