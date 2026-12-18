/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import Mathlib
public import DavenportC53.Defs
public import DavenportC53.GroupRingOlson

@[expose] public section

open scoped BigOperators

/-!
# Reiher's Theorem `s(C_p^2) ≤ 4p - 3` and `η(C_p^2) ≤ 3p - 2`

Self-contained proof of Kemnitz's conjecture for prime `p` (`s(C_p^2) ≤ 4p - 3`) following
Reiher (2007) via `GroupRingOlson.olson_congruence_general`, together with the immediate
corollaries `η(C_p^2) ≤ 3p - 2`, affine-plane bound (`4p - 3`), and linear-plane bound (`3p - 2`)
inside `C_p^3`.
-/

namespace DavenportC53

section ReiherAux

/-- Count of `k`-element zero-sum subsets of a labelled subset `U : Finset α` under `S : α → G`. -/
def subZeroCount {α G : Type*} [AddCommGroup G] [DecidableEq α] [DecidableEq G]
    (S : α → G) (U : Finset α) (k : ℕ) : ℕ :=
  ((U.powersetCard k).filter (fun I => ∑ x ∈ I, S x = 0)).card

/-- Basic Olson congruence for `C_p^3` lifted to any finite labelled set `U` with `3*p - 2 ≤ |U|`:
`∑_{I ⊆ U, sum I = 0, p ∣ |I|} (-1)^|I| = 0` in `ZMod p`. -/
lemma olson_zmod_sq_len_mod_p {α : Type*} [DecidableEq α]
    (p : ℕ) [Fact p.Prime] (S : α → Fin 2 → ZMod p) (U : Finset α)
    (hU : 3 * p - 2 ≤ U.card) :
    ∑ k ∈ (Finset.range (U.card + 1)).filter (fun k => p ∣ k),
      (-1 : ZMod p) ^ k * (subZeroCount S U k : ZMod p) = 0 := by
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  let e : Fin U.card ≃ U := (Fintype.equivFinOfCardEq (Fintype.card_coe U)).symm
  let S3 : Fin U.card → Fin 3 → ZMod p := fun i => Fin.snoc (S (e i).1) 1
  have hl : 3 * (p - 1) + 1 ≤ U.card := by omega
  have hol := olson_congruence_general p 1 p 3 U.card (pow_one p).symm hl S3
  let emb : Fin U.card ↪ α := ⟨fun i => (e i).1, fun i j h => e.injective (Subtype.ext h)⟩
  have hiff : ∀ J : Finset (Fin U.card),
      (∑ i ∈ J, S3 i = 0) ↔ (∑ x ∈ J.map emb, S x = 0 ∧ p ∣ J.card) := by
    intro J
    constructor
    · intro h0
      refine ⟨?_, ?_⟩
      · rw [Finset.sum_map]
        ext idx
        have hi := congrArg (fun v : Fin 3 → ZMod p => v idx.castSucc) h0
        simp only [Finset.sum_apply, S3, Fin.snoc_castSucc, Pi.zero_apply] at hi ⊢
        exact hi
      · have hlast := congrArg (fun v : Fin 3 → ZMod p => v (Fin.last 2)) h0
        simp only [Finset.sum_apply, S3, Fin.snoc_last, Finset.sum_const, nsmul_eq_mul, mul_one,
          Pi.zero_apply] at hlast
        exact (ZMod.natCast_eq_zero_iff J.card p).mp hlast
    · rintro ⟨hsum, hdvd⟩
      rw [Finset.sum_map] at hsum
      ext idx
      refine Fin.lastCases ?_ ?_ idx
      · simp only [Finset.sum_apply, S3, Fin.snoc_last, Finset.sum_const, nsmul_eq_mul, mul_one,
          Pi.zero_apply]
        exact (ZMod.natCast_eq_zero_iff J.card p).mpr hdvd
      · intro i
        have hi := congrArg (fun v : Fin 2 → ZMod p => v i) hsum
        simp only [Finset.sum_apply, S3, Fin.snoc_castSucc, Pi.zero_apply] at hi ⊢
        exact hi
  let s0 : Finset (Finset α) := U.powerset.filter (fun I => ∑ x ∈ I, S x = 0 ∧ p ∣ I.card)
  have hbij :
      ∑ J ∈ Finset.univ.filter (fun J : Finset (Fin U.card) => ∑ i ∈ J, S3 i = 0),
        (-1 : ZMod p) ^ J.card =
      ∑ I ∈ s0, (-1 : ZMod p) ^ I.card := by
    refine Finset.sum_bij (fun J _ => J.map emb) ?_ ?_ ?_ ?_
    · intro J hJ
      rw [Finset.mem_filter] at hJ
      have hJ' := (hiff J).mp hJ.2
      simp only [s0, Finset.mem_filter, Finset.mem_powerset, Finset.card_map]
      refine ⟨?_, hJ'.1, hJ'.2⟩
      intro x hx
      rw [Finset.mem_map] at hx
      rcases hx with ⟨i, _, rfl⟩
      exact (e i).2
    · intro J₁ _ J₂ _ hEq
      exact Finset.map_injective emb hEq
    · intro I hI
      simp only [s0, Finset.mem_filter, Finset.mem_powerset] at hI
      let J : Finset (Fin U.card) := Finset.univ.filter (fun i => (e i).1 ∈ I)
      have hmap : J.map emb = I := by
        ext x
        rw [Finset.mem_map]
        constructor
        · rintro ⟨i, hi, rfl⟩
          exact (Finset.mem_filter.mp hi).2
        · intro hx
          refine ⟨e.symm ⟨x, hI.1 hx⟩, ?_, ?_⟩
          · rw [Finset.mem_filter]
            exact ⟨Finset.mem_univ _, by simpa [e.apply_symm_apply] using hx⟩
          · change (e (e.symm ⟨x, hI.1 hx⟩)).1 = x
            simp [e.apply_symm_apply]
      refine ⟨J, ?_, hmap⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ J, (hiff J).mpr ?_⟩
      rw [hmap, ← Finset.card_map emb, hmap]
      exact hI.2
    · intro J _
      rw [Finset.card_map]
  rw [hbij] at hol
  rw [← hol]
  symm
  rw [← Finset.sum_fiberwise_of_maps_to (s := s0) (g := Finset.card)
    (t := (Finset.range (U.card + 1)).filter (fun k => p ∣ k))
    (fun I hI => by
      simp only [s0, Finset.mem_filter, Finset.mem_powerset] at hI ⊢
      exact ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_card hI.1)), hI.2.2⟩)]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_filter] at hk
  have hfilt : s0.filter (fun I => I.card = k) =
      (U.powersetCard k).filter (fun I => ∑ x ∈ I, S x = 0) := by
    ext I
    simp only [s0, Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
    constructor
    · rintro ⟨⟨hIU, hsum, _⟩, hcard⟩; exact ⟨⟨hIU, hcard⟩, hsum⟩
    · rintro ⟨⟨hIU, hcard⟩, hsum⟩; exact ⟨⟨hIU, hsum, hcard ▸ hk.2⟩, hcard⟩
  rw [hfilt]
  have hconst : ∑ I ∈ (U.powersetCard k).filter (fun I => ∑ x ∈ I, S x = 0),
      (-1 : ZMod p) ^ I.card =
      ∑ _I ∈ (U.powersetCard k).filter (fun I => ∑ x ∈ I, S x = 0),
      (-1 : ZMod p) ^ k := by
    refine Finset.sum_congr rfl fun I hI => ?_
    rw [Finset.mem_filter, Finset.mem_powersetCard] at hI
    rw [hI.1.2]
  rw [hconst, Finset.sum_const, nsmul_eq_mul, mul_comm, subZeroCount]

/-- Same Olson congruence on `U` with one extra dummy element of weight `(0, 0, 1)`, requiring
`3 * p - 3 ≤ U.card`. -/
lemma olson_zmod_sq_plus_one {α : Type*} [DecidableEq α]
    (p : ℕ) [Fact p.Prime] (S : α → Fin 2 → ZMod p) (U : Finset α)
    (hU : 3 * p - 3 ≤ U.card) :
    ∑ k ∈ (Finset.range (U.card + 2)).filter (fun k => p ∣ k),
      (-1 : ZMod p) ^ k *
        ((subZeroCount S U k : ZMod p) +
          (if k = 0 then (0 : ZMod p) else (subZeroCount S U (k - 1) : ZMod p))) = 0 := by
  let S' : Option α → Fin 2 → ZMod p := fun o => match o with | none => 0 | some a => S a
  let U' : Finset (Option α) := insert none (U.image some)
  have hnone : none ∉ U.image some := by simp
  have hU'_card : U'.card = U.card + 1 := by
    rw [Finset.card_insert_of_notMem hnone, Finset.card_image_of_injective _ (Option.some_injective α)]
  have h3 : 3 * p - 2 ≤ U'.card := by omega
  have h := olson_zmod_sq_len_mod_p p S' U' h3
  rw [hU'_card] at h
  refine Eq.trans ?_ h
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  let A := (U'.powersetCard k).filter (fun I => ∑ x ∈ I, S' x = 0)
  let A₀ := A.filter (fun I => none ∉ I)
  let A₁ := A.filter (fun I => none ∈ I)
  have hcard_split : A.card = A₀.card + A₁.card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext I; simp only [A₀, A₁, Finset.mem_union, Finset.mem_filter]; tauto
    · rw [Finset.disjoint_left]; intro I h0 h1
      rw [Finset.mem_filter] at h0 h1; exact h0.2 h1.2
  have hA₀ : subZeroCount S U k = A₀.card := by
    unfold subZeroCount
    refine Finset.card_bij (fun J _ => J.image some) ?_ ?_ ?_
    · intro J hJ
      rw [Finset.mem_filter, Finset.mem_powersetCard] at hJ
      simp only [A₀, A, Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨⟨?_, ?_⟩, ?_⟩, by simp⟩
      · intro x hx
        rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
        exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem some (hJ.1.1 ha))
      · rw [Finset.card_image_of_injective _ (Option.some_injective α)]; exact hJ.1.2
      · rw [Finset.sum_image (fun _ _ _ _ h => Option.some.inj h)]; exact hJ.2
    · intro J₁ _ J₂ _ hEq
      ext a
      have := Finset.ext_iff.mp hEq (some a)
      simpa [Finset.mem_image] using this
    · intro I hI
      simp only [A₀, A, Finset.mem_filter, Finset.mem_powersetCard] at hI
      let J : Finset α := U.filter (fun a => some a ∈ I)
      have himg : J.image some = I := by
        ext y
        cases y with
        | none => simp [hI.2]
        | some a =>
          simp only [J, Finset.mem_image, Finset.mem_filter, Option.some.injEq, exists_eq_right]
          constructor
          · exact fun h => h.2
          · intro ha
            refine ⟨?_, ha⟩
            rcases Finset.mem_insert.mp (hI.1.1.1 ha) with h0 | h1
            · exact absurd h0 (Option.some_ne_none a)
            · rcases Finset.mem_image.mp h1 with ⟨b, hb, hba⟩
              cases hba; exact hb
      refine ⟨J, ?_, himg⟩
      rw [Finset.mem_filter, Finset.mem_powersetCard]
      refine ⟨⟨Finset.filter_subset _ U, ?_⟩, ?_⟩
      · rw [← Finset.card_image_of_injective J (Option.some_injective α), himg]
        exact hI.1.1.2
      · have hsum := hI.1.2
        rw [← himg, Finset.sum_image (fun _ _ _ _ h => Option.some.inj h)] at hsum
        exact hsum
  have hA₁ : (if k = 0 then (0 : ZMod p) else (subZeroCount S U (k - 1) : ZMod p)) = (A₁.card : ZMod p) := by
    by_cases hk0 : k = 0
    · subst hk0
      simp only [↓reduceIte]
      have h0 : A₁.card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro I hI
        simp only [A₁, A, Finset.mem_filter, Finset.mem_powersetCard] at hI
        have := Finset.card_eq_zero.mp hI.1.1.2
        rw [this] at hI
        exact Finset.notMem_empty none hI.2
      rw [h0, Nat.cast_zero]
    · simp only [hk0, ↓reduceIte]
      congr 1
      unfold subZeroCount
      refine Finset.card_bij (fun J _ => insert none (J.image some)) ?_ ?_ ?_
      · intro J hJ
        rw [Finset.mem_filter, Finset.mem_powersetCard] at hJ
        simp only [A₁, A, Finset.mem_filter, Finset.mem_powersetCard]
        refine ⟨⟨⟨?_, ?_⟩, ?_⟩, Finset.mem_insert_self none _⟩
        · intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact Finset.mem_insert_self none _
          · rcases Finset.mem_image.mp hx' with ⟨a, ha, rfl⟩
            exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem some (hJ.1.1 ha))
        · rw [Finset.card_insert_of_notMem (by simp),
              Finset.card_image_of_injective _ (Option.some_injective α), hJ.1.2]
          omega
        · rw [Finset.sum_insert (by simp), show S' none = 0 from rfl, zero_add,
              Finset.sum_image (fun _ _ _ _ h => Option.some.inj h)]
          exact hJ.2
      · intro J₁ _ J₂ _ hEq
        ext a
        have := Finset.ext_iff.mp hEq (some a)
        simpa [Finset.mem_insert, Finset.mem_image] using this
      · intro I hI
        simp only [A₁, A, Finset.mem_filter, Finset.mem_powersetCard] at hI
        let J : Finset α := U.filter (fun a => some a ∈ I)
        have himg : insert none (J.image some) = I := by
          ext y
          cases y with
          | none => simp [hI.2]
          | some a =>
            simp only [J, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
              Option.some_ne_none, false_or, Option.some.injEq, exists_eq_right]
            constructor
            · exact fun h => h.2
            · intro ha
              refine ⟨?_, ha⟩
              rcases Finset.mem_insert.mp (hI.1.1.1 ha) with h0 | h1
              · exact absurd h0 (Option.some_ne_none a)
              · rcases Finset.mem_image.mp h1 with ⟨b, hb, hba⟩
                cases hba; exact hb
        refine ⟨J, ?_, himg⟩
        rw [Finset.mem_filter, Finset.mem_powersetCard]
        refine ⟨⟨Finset.filter_subset _ U, ?_⟩, ?_⟩
        · have hc : (insert none (J.image some)).card = k := himg.symm ▸ hI.1.1.2
          rw [Finset.card_insert_of_notMem (by simp),
              Finset.card_image_of_injective _ (Option.some_injective α)] at hc
          omega
        · have hsum := hI.1.2
          rw [← himg, Finset.sum_insert (by simp), show S' none = 0 from rfl, zero_add,
              Finset.sum_image (fun _ _ _ _ h => Option.some.inj h)] at hsum
          exact hsum
  have hA_eq : subZeroCount S' U' k = A.card := rfl
  rw [hA_eq, hcard_split, Nat.cast_add, ← hA₀, ← hA₁]

/-- `subZeroCount S U 0 = 1`. -/
lemma subZeroCount_zero {α G : Type*} [AddCommGroup G] [DecidableEq α] [DecidableEq G]
    (S : α → G) (U : Finset α) : subZeroCount S U 0 = 1 := by
  unfold subZeroCount
  rw [Finset.powersetCard_zero]
  simp only [Finset.filter_singleton, Finset.sum_empty, ↓reduceIte, Finset.card_singleton]

/-- Helper: for odd prime `p`, `(-1 : ZMod p) ^ p = -1`, `(-1)^(2*p) = 1`, `(-1)^(3*p) = -1`. -/
lemma neg_one_pow_odd_prime (p : ℕ) [Fact p.Prime] (hp3 : 3 ≤ p) :
    (-1 : ZMod p) ^ p = -1 ∧ (-1 : ZMod p) ^ (2 * p) = 1 ∧ (-1 : ZMod p) ^ (3 * p) = -1 := by
  have hodd : Odd p := (Fact.out : p.Prime).odd_of_ne_two (by omega)
  refine ⟨hodd.neg_one_pow, ?_, ?_⟩
  · rw [pow_mul]; simp
  · rw [mul_comm, pow_mul, hodd.neg_one_pow]; norm_num

/-- **Reiher Cor. 2.1**: If `|J| = 3*p - 3` (odd prime `p`), then
`1 - N(J, p - 1) - N(J, p) + N(J, 2*p - 1) + N(J, 2*p) = 0` in `ZMod p`. -/
lemma reiher_cor1 {α : Type*} [DecidableEq α]
    (p : ℕ) [Fact p.Prime] (hp3 : 3 ≤ p) (S : α → Fin 2 → ZMod p)
    (J : Finset α) (hJ : J.card = 3 * p - 3) :
    (1 : ZMod p) - (subZeroCount S J (p - 1) : ZMod p) - (subZeroCount S J p : ZMod p) +
      (subZeroCount S J (2 * p - 1) : ZMod p) + (subZeroCount S J (2 * p) : ZMod p) = 0 := by
  have h := olson_zmod_sq_plus_one p S J (by omega)
  have hfilt : (Finset.range (J.card + 2)).filter (fun k => p ∣ k) = {0, p, 2 * p} := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hk, ⟨m, rfl⟩⟩
      have hm : m ≤ 2 := by
        by_contra hgt
        have h3 : p * 3 ≤ p * m := Nat.mul_le_mul_left p (by omega)
        omega
      interval_cases m <;> omega
    · rintro (hk | hk | hk) <;> rw [hk]
      · exact ⟨by omega, dvd_zero p⟩
      · exact ⟨by omega, dvd_refl p⟩
      · exact ⟨by omega, dvd_mul_left p 2⟩
  rw [hfilt] at h
  have h0p : (0 : ℕ) ∉ ({p, 2 * p} : Finset ℕ) := by simp; omega
  have hp2p : p ∉ ({2 * p} : Finset ℕ) := by simp; omega
  rw [Finset.sum_insert h0p, Finset.sum_insert hp2p, Finset.sum_singleton] at h
  have hpow := neg_one_pow_odd_prime p hp3
  have hp0 : p ≠ 0 := by omega
  have h2p0 : 2 * p ≠ 0 := by omega
  simp only [pow_zero, one_mul, ↓reduceIte, subZeroCount_zero, Nat.cast_one, add_zero,
    hpow.1, hpow.2.1, hp0, h2p0] at h
  linear_combination h

/-- **Reiher Cor. 2.2**: If `|J| = 3*p - 2` or `|J| = 3*p - 1`, then
`1 - N(J, p) + N(J, 2*p) = 0` in `ZMod p`. -/
lemma reiher_cor2 {α : Type*} [DecidableEq α]
    (p : ℕ) [Fact p.Prime] (hp3 : 3 ≤ p) (S : α → Fin 2 → ZMod p)
    (J : Finset α) (hJ1 : 3 * p - 2 ≤ J.card) (hJ2 : J.card ≤ 3 * p - 1) :
    (1 : ZMod p) - (subZeroCount S J p : ZMod p) + (subZeroCount S J (2 * p) : ZMod p) = 0 := by
  have h := olson_zmod_sq_len_mod_p p S J hJ1
  have hfilt : (Finset.range (J.card + 1)).filter (fun k => p ∣ k) = {0, p, 2 * p} := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hk, ⟨m, rfl⟩⟩
      have hm : m ≤ 2 := by
        by_contra hgt
        have h3 : p * 3 ≤ p * m := Nat.mul_le_mul_left p (by omega)
        omega
      interval_cases m <;> omega
    · rintro (hk | hk | hk) <;> rw [hk]
      · exact ⟨by omega, dvd_zero p⟩
      · exact ⟨by omega, dvd_refl p⟩
      · exact ⟨by omega, dvd_mul_left p 2⟩
  rw [hfilt] at h
  have h0p : (0 : ℕ) ∉ ({p, 2 * p} : Finset ℕ) := by simp; omega
  have hp2p : p ∉ ({2 * p} : Finset ℕ) := by simp; omega
  rw [Finset.sum_insert h0p, Finset.sum_insert hp2p, Finset.sum_singleton] at h
  have hpow := neg_one_pow_odd_prime p hp3
  simp only [pow_zero, one_mul, subZeroCount_zero, Nat.cast_one, hpow.1, hpow.2.1] at h
  linear_combination h

/-- **Reiher Cor. 2.3 (Alon–Dubiner)**: If `|J| = 3*p` and `∑ x ∈ J, S x = 0`,
then `0 < subZeroCount S J p`. -/
lemma reiher_cor3 {α : Type*} [DecidableEq α]
    (p : ℕ) [Fact p.Prime] (hp3 : 3 ≤ p) (S : α → Fin 2 → ZMod p)
    (J : Finset α) (hJ : J.card = 3 * p) (hsumJ : ∑ x ∈ J, S x = 0) :
    0 < subZeroCount S J p := by
  by_contra h0
  have hNp0 : subZeroCount S J p = 0 := by omega
  have hne : J.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨a, ha⟩ := hne
  let J' := J.erase a
  have hJ'_card : J'.card = 3 * p - 1 := by rw [Finset.card_erase_of_mem ha, hJ]
  have hNp' : subZeroCount S J' p = 0 := by
    unfold subZeroCount at hNp0 ⊢
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem] at hNp0 ⊢
    intro I hI
    rw [Finset.mem_filter, Finset.mem_powersetCard] at hI
    exact hNp0 I (Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
      ⟨hI.1.1.trans (Finset.erase_subset a J), hI.1.2⟩, hI.2⟩)
  have hc2 := reiher_cor2 p hp3 S J' (by omega) (by omega)
  rw [hNp', Nat.cast_zero, sub_zero] at hc2
  have h2p_ne : subZeroCount S J' (2 * p) ≠ 0 := by
    intro hzero
    rw [hzero, Nat.cast_zero, add_zero] at hc2
    exact one_ne_zero hc2
  have h2p_pos : 0 < ((J'.powersetCard (2 * p)).filter (fun I => ∑ x ∈ I, S x = 0)).card :=
    Nat.pos_of_ne_zero h2p_ne
  obtain ⟨I, hI⟩ := Finset.card_pos.mp h2p_pos
  rw [Finset.mem_filter, Finset.mem_powersetCard] at hI
  have hIJ : I ⊆ J := hI.1.1.trans (Finset.erase_subset a J)
  have hcomp_card : (J \ I).card = p := by
    rw [Finset.card_sdiff_of_subset hIJ, hJ, hI.1.2]; omega
  have hcomp_sum : ∑ x ∈ J \ I, S x = 0 := by
    have hsplit := Finset.sum_sdiff hIJ (f := S)
    rw [hI.2, hsumJ, add_zero] at hsplit
    exact hsplit
  have hmem : J \ I ∈ (J.powersetCard p).filter (fun K => ∑ x ∈ K, S x = 0) :=
    Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset, hcomp_card⟩, hcomp_sum⟩
  have hpos : 0 < subZeroCount S J p := Finset.card_pos.mpr ⟨J \ I, hmem⟩
  omega

/-- **Reiher Cor. 2.4**: If `|X| = 4*p - 3` (odd prime `p`), then
(a) `-1 + N_p - N_{2p} + N_{3p} = 0` and (b) `N_{p-1} - N_{2p-1} + N_{3p-1} = 0` in `ZMod p`. -/
lemma reiher_cor4 {α : Type*} [DecidableEq α]
    (p : ℕ) [Fact p.Prime] (hp3 : 3 ≤ p) (S : α → Fin 2 → ZMod p)
    (X : Finset α) (hX : X.card = 4 * p - 3) :
    (-(1 : ZMod p) + (subZeroCount S X p : ZMod p) - (subZeroCount S X (2 * p) : ZMod p) +
      (subZeroCount S X (3 * p) : ZMod p) = 0) ∧
    ((subZeroCount S X (p - 1) : ZMod p) - (subZeroCount S X (2 * p - 1) : ZMod p) +
      (subZeroCount S X (3 * p - 1) : ZMod p) = 0) := by
  have hpow := neg_one_pow_odd_prime p hp3
  have hfilt1 : (Finset.range (X.card + 1)).filter (fun k => p ∣ k) = {0, p, 2 * p, 3 * p} := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hk, ⟨m, rfl⟩⟩
      have hm : m ≤ 3 := by
        by_contra hgt
        have h4 : p * 4 ≤ p * m := Nat.mul_le_mul_left p (by omega)
        omega
      interval_cases m <;> omega
    · rintro (hk | hk | hk | hk) <;> rw [hk]
      · exact ⟨by omega, dvd_zero p⟩
      · exact ⟨by omega, dvd_refl p⟩
      · exact ⟨by omega, dvd_mul_left p 2⟩
      · exact ⟨by omega, dvd_mul_left p 3⟩
  have hfilt2 : (Finset.range (X.card + 2)).filter (fun k => p ∣ k) = {0, p, 2 * p, 3 * p} := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hk, ⟨m, rfl⟩⟩
      have hm : m ≤ 3 := by
        by_contra hgt
        have h4 : p * 4 ≤ p * m := Nat.mul_le_mul_left p (by omega)
        omega
      interval_cases m <;> omega
    · rintro (hk | hk | hk | hk) <;> rw [hk]
      · exact ⟨by omega, dvd_zero p⟩
      · exact ⟨by omega, dvd_refl p⟩
      · exact ⟨by omega, dvd_mul_left p 2⟩
      · exact ⟨by omega, dvd_mul_left p 3⟩
  have h0m : (0 : ℕ) ∉ ({p, 2 * p, 3 * p} : Finset ℕ) := by simp; omega
  have hpm : p ∉ ({2 * p, 3 * p} : Finset ℕ) := by simp; omega
  have h2pm : 2 * p ∉ ({3 * p} : Finset ℕ) := by simp; omega
  have ha : -(1 : ZMod p) + (subZeroCount S X p : ZMod p) - (subZeroCount S X (2 * p) : ZMod p) +
      (subZeroCount S X (3 * p) : ZMod p) = 0 := by
    have h := olson_zmod_sq_len_mod_p p S X (by omega)
    rw [hfilt1, Finset.sum_insert h0m, Finset.sum_insert hpm, Finset.sum_insert h2pm,
        Finset.sum_singleton] at h
    simp only [pow_zero, one_mul, subZeroCount_zero, Nat.cast_one, hpow.1, hpow.2.1, hpow.2.2] at h
    linear_combination -h
  have hb : (subZeroCount S X (p - 1) : ZMod p) - (subZeroCount S X (2 * p - 1) : ZMod p) +
      (subZeroCount S X (3 * p - 1) : ZMod p) = 0 := by
    have h := olson_zmod_sq_plus_one p S X (by omega)
    rw [hfilt2, Finset.sum_insert h0m, Finset.sum_insert hpm, Finset.sum_insert h2pm,
        Finset.sum_singleton] at h
    have hp0 : p ≠ 0 := by omega
    have h2p0 : 2 * p ≠ 0 := by omega
    have h3p0 : 3 * p ≠ 0 := by omega
    simp only [pow_zero, one_mul, ↓reduceIte, subZeroCount_zero, Nat.cast_one, add_zero,
      hpow.1, hpow.2.1, hpow.2.2, hp0, h2p0, h3p0] at h
    linear_combination -h - ha
  exact ⟨ha, hb⟩

/-- Double counting: summing `subZeroCount S I k` over all `I ∈ X.powersetCard t` equals
`Nat.choose (X.card - k) (t - k) * subZeroCount S X k` (when `k ≤ t ≤ X.card`). -/
lemma sum_subZeroCount_powersetCard {α G : Type*} [AddCommGroup G] [DecidableEq α] [DecidableEq G]
    (S : α → G) (X : Finset α) {k t : ℕ} (hkt : k ≤ t) :
    ∑ I ∈ X.powersetCard t, subZeroCount S I k =
      Nat.choose (X.card - k) (t - k) * subZeroCount S X k := by
  let P₁ := (X.powersetCard t).sigma (fun I => (I.powersetCard k).filter (fun J => ∑ x ∈ J, S x = 0))
  let P₂ := ((X.powersetCard k).filter (fun J => ∑ x ∈ J, S x = 0)).sigma
    (fun J => (X \ J).powersetCard (t - k))
  have h1 : ∑ I ∈ X.powersetCard t, subZeroCount S I k = P₁.card := by
    simp [P₁, subZeroCount]
  have h2 : Nat.choose (X.card - k) (t - k) * subZeroCount S X k = P₂.card := by
    simp only [P₂, Finset.card_sigma, subZeroCount]
    have hterm : ∀ J ∈ (X.powersetCard k).filter (fun J => ∑ x ∈ J, S x = 0),
        ((X \ J).powersetCard (t - k)).card = Nat.choose (X.card - k) (t - k) := by
      intro J hJ
      rw [Finset.mem_filter, Finset.mem_powersetCard] at hJ
      rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset hJ.1.1, hJ.1.2]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm]
  rw [h1, h2]
  refine Finset.card_bij (fun ⟨I, J⟩ _ => ⟨J, I \ J⟩) ?_ ?_ ?_
  · rintro ⟨I, J⟩ hIJ
    simp only [P₁, P₂, Finset.mem_sigma, Finset.mem_filter, Finset.mem_powersetCard] at hIJ ⊢
    rcases hIJ with ⟨⟨hIX, hIt⟩, ⟨hJI, hJk⟩, hJsum⟩
    refine ⟨⟨⟨hJI.trans hIX, hJk⟩, hJsum⟩, Finset.sdiff_subset_sdiff hIX (Finset.Subset.refl J), ?_⟩
    rw [Finset.card_sdiff_of_subset hJI, hIt, hJk]
  · rintro ⟨I₁, J₁⟩ h1 ⟨I₂, J₂⟩ h2 hEq
    simp only [Sigma.mk.inj_iff, heq_eq_eq] at hEq
    rcases hEq with ⟨rfl, hdiff⟩
    simp only [P₁, Finset.mem_sigma, Finset.mem_filter, Finset.mem_powersetCard] at h1 h2
    have hIeq : I₁ = I₂ := by
      rw [← Finset.sdiff_union_of_subset h1.2.1.1, ← Finset.sdiff_union_of_subset h2.2.1.1, hdiff]
    subst hIeq; rfl
  · rintro ⟨J, K⟩ hJK
    simp only [P₁, P₂, Finset.mem_sigma, Finset.mem_filter, Finset.mem_powersetCard] at hJK ⊢
    rcases hJK with ⟨⟨⟨hJX, hJk⟩, hJsum⟩, hKsub, hKc⟩
    have hdisj : Disjoint K J := Finset.sdiff_disjoint.mono_left hKsub
    refine ⟨⟨K ∪ J, J⟩, ?_, ?_⟩
    · refine ⟨⟨Finset.union_subset (hKsub.trans Finset.sdiff_subset) hJX, ?_⟩,
        ⟨Finset.subset_union_right, hJk⟩, hJsum⟩
      rw [Finset.card_union_of_disjoint hdisj, hKc, hJk]; omega
    · simp [Finset.union_sdiff_cancel_right hdisj]

/-- Helper via Lucas' theorem: for prime `p ≥ 3`, `choose (q * p + r) p ≡ q (mod p)` when `r < p`. -/
lemma choose_mul_add_prime_mod (p q r : ℕ) [Fact p.Prime] (hr : r < p) :
    ((Nat.choose (q * p + r) p : ℕ) : ZMod p) = (q : ZMod p) := by
  have hp : p.Prime := Fact.out
  have hluc := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p) (n := q * p + r) (k := p)
  have h1 : (q * p + r) % p = r := by
    rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
  have h2 : (q * p + r) / p = q := by
    rw [add_comm, Nat.add_mul_div_right _ _ hp.pos, Nat.div_eq_of_lt hr, zero_add]
  have h3 : p % p = 0 := Nat.mod_self p
  have h4 : p / p = 1 := Nat.div_self hp.pos
  rw [h1, h2, h3, h4, Nat.choose_zero_right, Nat.choose_one_right, one_mul] at hluc
  exact (ZMod.natCast_eq_natCast_iff _ _ p).mpr hluc

/-- **Reiher Cor. 2.5**: If `|X| = 4*p - 3` (odd prime `p`), then
`3 - 2*N(X, p-1) - 2*N(X, p) + N(X, 2*p-1) + N(X, 2*p) = 0` in `ZMod p`. -/
lemma reiher_cor5 {α : Type*} [DecidableEq α]
    (p : ℕ) [Fact p.Prime] (hp3 : 3 ≤ p) (S : α → Fin 2 → ZMod p)
    (X : Finset α) (hX : X.card = 4 * p - 3) :
    (3 : ZMod p) - 2 * (subZeroCount S X (p - 1) : ZMod p) - 2 * (subZeroCount S X p : ZMod p) +
      (subZeroCount S X (2 * p - 1) : ZMod p) + (subZeroCount S X (2 * p) : ZMod p) = 0 := by
  have hsum : ∑ I ∈ X.powersetCard (3 * p - 3),
      ((1 : ZMod p) - (subZeroCount S I (p - 1) : ZMod p) - (subZeroCount S I p : ZMod p) +
        (subZeroCount S I (2 * p - 1) : ZMod p) + (subZeroCount S I (2 * p) : ZMod p)) = 0 := by
    refine Finset.sum_eq_zero fun I hI => ?_
    rw [Finset.mem_powersetCard] at hI
    exact reiher_cor1 p hp3 S I hI.2
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
    mul_one, Finset.card_powersetCard, hX] at hsum
  have hcast : ∀ k, k ≤ 3 * p - 3 →
      (∑ I ∈ X.powersetCard (3 * p - 3), (subZeroCount S I k : ZMod p)) =
      ((Nat.choose (4 * p - 3 - k) p : ℕ) : ZMod p) * (subZeroCount S X k : ZMod p) := by
    intro k hk
    rw [← Nat.cast_sum, sum_subZeroCount_powersetCard S X hk, hX, Nat.cast_mul]
    congr 2
    have hsym : 4 * p - 3 - k - (3 * p - 3 - k) = p := by omega
    rw [← Nat.choose_symm (show 3 * p - 3 - k ≤ 4 * p - 3 - k by omega), hsym]
  rw [hcast (p - 1) (by omega), hcast p (by omega), hcast (2 * p - 1) (by omega),
      hcast (2 * p) (by omega)] at hsum
  have hc0 : ((Nat.choose (4 * p - 3) (3 * p - 3) : ℕ) : ZMod p) = 3 := by
    have hsym : 4 * p - 3 - (3 * p - 3) = p := by omega
    rw [← Nat.choose_symm (show 3 * p - 3 ≤ 4 * p - 3 by omega), hsym]
    have heq : 4 * p - 3 = 3 * p + (p - 3) := by omega
    rw [heq]
    simpa using choose_mul_add_prime_mod p 3 (p - 3) (by omega)
  have hc1 : ((Nat.choose (4 * p - 3 - (p - 1)) p : ℕ) : ZMod p) = 2 := by
    have heq : 4 * p - 3 - (p - 1) = 2 * p + (p - 2) := by omega
    rw [heq]
    simpa using choose_mul_add_prime_mod p 2 (p - 2) (by omega)
  have hc2 : ((Nat.choose (4 * p - 3 - p) p : ℕ) : ZMod p) = 2 := by
    have heq : 4 * p - 3 - p = 2 * p + (p - 3) := by omega
    rw [heq]
    simpa using choose_mul_add_prime_mod p 2 (p - 3) (by omega)
  have hc3 : ((Nat.choose (4 * p - 3 - (2 * p - 1)) p : ℕ) : ZMod p) = 1 := by
    have heq : 4 * p - 3 - (2 * p - 1) = 1 * p + (p - 2) := by omega
    rw [heq]
    simpa using choose_mul_add_prime_mod p 1 (p - 2) (by omega)
  have hc4 : ((Nat.choose (4 * p - 3 - 2 * p) p : ℕ) : ZMod p) = 1 := by
    have heq : 4 * p - 3 - 2 * p = 1 * p + (p - 3) := by omega
    rw [heq]
    simpa using choose_mul_add_prime_mod p 1 (p - 3) (by omega)
  rw [hc0, hc1, hc2, hc3, hc4, one_mul, one_mul] at hsum
  exact hsum

/-- **Reiher Main Lemma**: If `|X| = 4*p - 3` (odd prime `p`) and `N(X, p) = 0`, then
`N(X, p - 1) = N(X, 3*p - 1)` in `ZMod p`. -/
lemma reiher_main_lemma {α : Type*} [DecidableEq α]
    (p : ℕ) [Fact p.Prime] (hp3 : 3 ≤ p) (S : α → Fin 2 → ZMod p)
    (X : Finset α) (hX : X.card = 4 * p - 3) (hNp : subZeroCount S X p = 0) :
    (subZeroCount S X (p - 1) : ZMod p) = (subZeroCount S X (3 * p - 1) : ZMod p) := by
  have hsubNp : ∀ Y : Finset α, Y ⊆ X → subZeroCount S Y p = 0 := by
    intro Y hYX
    unfold subZeroCount at hNp ⊢
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem] at hNp ⊢
    intro I hI
    rw [Finset.mem_filter, Finset.mem_powersetCard] at hI
    exact hNp I (Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨hI.1.1.trans hYX, hI.1.2⟩, hI.2⟩)
  let lhs : ℕ := ∑ A ∈ (X.powersetCard (p - 1)).filter (fun A => ∑ x ∈ A, S x = 0),
    subZeroCount S (X \ A) (2 * p)
  let rhs : ℕ := ∑ D ∈ (X.powersetCard (3 * p - 1)).filter (fun D => ∑ x ∈ D, S x = 0),
    subZeroCount S D (2 * p)
  have heq : lhs = rhs := by
    let P₁ := ((X.powersetCard (p - 1)).filter (fun A => ∑ x ∈ A, S x = 0)).sigma
      (fun A => ((X \ A).powersetCard (2 * p)).filter (fun C => ∑ x ∈ C, S x = 0))
    let P₂ := ((X.powersetCard (3 * p - 1)).filter (fun D => ∑ x ∈ D, S x = 0)).sigma
      (fun D => (D.powersetCard (2 * p)).filter (fun C => ∑ x ∈ C, S x = 0))
    have h1 : lhs = P₁.card := by simp [lhs, P₁, subZeroCount]
    have h2 : rhs = P₂.card := by simp [rhs, P₂, subZeroCount]
    rw [h1, h2]
    refine Finset.card_bij (fun ⟨A, C⟩ _ => ⟨A ∪ C, C⟩) ?_ ?_ ?_
    · rintro ⟨A, C⟩ hAC
      simp only [P₁, P₂, Finset.mem_sigma, Finset.mem_filter, Finset.mem_powersetCard] at hAC ⊢
      rcases hAC with ⟨⟨⟨hAX, hAc⟩, hAsum⟩, ⟨⟨hCXA, hCc⟩, hCsum⟩⟩
      have hdisj : Disjoint A C := Finset.disjoint_sdiff.mono_right hCXA
      refine ⟨⟨⟨Finset.union_subset hAX (hCXA.trans Finset.sdiff_subset), ?_⟩, ?_⟩,
        ⟨Finset.subset_union_right, hCc⟩, hCsum⟩
      · rw [Finset.card_union_of_disjoint hdisj, hAc, hCc]; omega
      · rw [Finset.sum_union hdisj, hAsum, hCsum, add_zero]
    · rintro ⟨A₁, C₁⟩ h1 ⟨A₂, C₂⟩ h2 hEq
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at hEq
      rcases hEq with ⟨hU, rfl⟩
      simp only [P₁, Finset.mem_sigma, Finset.mem_filter, Finset.mem_powersetCard] at h1 h2
      have hd1 : Disjoint A₁ C₁ := Finset.disjoint_sdiff.mono_right h1.2.1.1
      have hd2 : Disjoint A₂ C₁ := Finset.disjoint_sdiff.mono_right h2.2.1.1
      have hAeq : A₁ = A₂ := by
        rw [← Finset.union_sdiff_cancel_right hd1, ← Finset.union_sdiff_cancel_right hd2, hU]
      subst hAeq; rfl
    · rintro ⟨D, C⟩ hDC
      simp only [P₁, P₂, Finset.mem_sigma, Finset.mem_filter, Finset.mem_powersetCard] at hDC ⊢
      rcases hDC with ⟨⟨⟨hDX, hDc⟩, hDsum⟩, ⟨⟨hCD, hCc⟩, hCsum⟩⟩
      refine ⟨⟨D \ C, C⟩, ?_, ?_⟩
      · refine ⟨⟨⟨Finset.sdiff_subset.trans hDX, ?_⟩, ?_⟩, ⟨⟨?_, hCc⟩, hCsum⟩⟩
        · rw [Finset.card_sdiff_of_subset hCD, hDc, hCc]; omega
        · have hsp := Finset.sum_sdiff hCD (f := S)
          rw [hCsum, hDsum, add_zero] at hsp; exact hsp
        · intro x hx
          exact Finset.mem_sdiff.mpr ⟨hDX (hCD hx), fun h => (Finset.mem_sdiff.mp h).2 hx⟩
      · simp [Finset.sdiff_union_of_subset hCD]
  have hlhs_mod : (lhs : ZMod p) = -(subZeroCount S X (p - 1) : ZMod p) := by
    simp only [lhs, Nat.cast_sum]
    have hterm : ∀ A ∈ (X.powersetCard (p - 1)).filter (fun A => ∑ x ∈ A, S x = 0),
        (subZeroCount S (X \ A) (2 * p) : ZMod p) = -1 := by
      intro A hA
      rw [Finset.mem_filter, Finset.mem_powersetCard] at hA
      have hcard : (X \ A).card = 3 * p - 2 := by
        rw [Finset.card_sdiff_of_subset hA.1.1, hX, hA.1.2]; omega
      have hc2 := reiher_cor2 p hp3 S (X \ A) (by omega) (by omega)
      rw [hsubNp (X \ A) Finset.sdiff_subset, Nat.cast_zero, sub_zero] at hc2
      linear_combination hc2
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_neg_one, subZeroCount]
  have hrhs_mod : (rhs : ZMod p) = -(subZeroCount S X (3 * p - 1) : ZMod p) := by
    simp only [rhs, Nat.cast_sum]
    have hterm : ∀ D ∈ (X.powersetCard (3 * p - 1)).filter (fun D => ∑ x ∈ D, S x = 0),
        (subZeroCount S D (2 * p) : ZMod p) = -1 := by
      intro D hD
      rw [Finset.mem_filter, Finset.mem_powersetCard] at hD
      have hc2 := reiher_cor2 p hp3 S D (by omega) (by omega)
      rw [hsubNp D hD.1.1, Nat.cast_zero, sub_zero] at hc2
      linear_combination hc2
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_neg_one, subZeroCount]
  have hcast : (lhs : ZMod p) = (rhs : ZMod p) := by rw [heq]
  rw [hlhs_mod, hrhs_mod] at hcast
  exact neg_inj.mp hcast

/-- **Reiher's Theorem (2007) / Kemnitz's Conjecture for prime `p`**:
Every sequence of length `4 * p - 3` over `C_p^2` contains a zero-sum subsequence of exact
length `p`. -/
theorem hasExactZeroSum_sq_reiher (p : ℕ) [Fact p.Prime]
    (S : Fin (4 * p - 3) → Fin 2 → ZMod p) :
    HasExactZeroSum p S := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  by_cases hp_two : p = 2
  · subst hp_two
    have hlt : Fintype.card (Fin 2 → ZMod 2) < Fintype.card (Fin (4 * 2 - 3)) := by decide
    obtain ⟨i, j, hij, hEq⟩ := Fintype.exists_ne_map_eq_of_card_lt S hlt
    refine ⟨{i, j}, Finset.card_pair hij, ?_⟩
    rw [Finset.sum_pair hij, hEq]
    ext k; have := CharTwo.add_self_eq_zero (S j k); exact this
  · have hp3 : 3 ≤ p := by omega
    by_contra hno
    have hNp : subZeroCount S Finset.univ p = 0 := by
      unfold subZeroCount
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro I hI
      rw [Finset.mem_filter, Finset.mem_powersetCard] at hI
      exact hno ⟨I, hI.1.2, hI.2⟩
    have hN3p : subZeroCount S Finset.univ (3 * p) = 0 := by
      unfold subZeroCount
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro J hJ
      rw [Finset.mem_filter, Finset.mem_powersetCard] at hJ
      have hpos := reiher_cor3 p hp3 S J hJ.1.2 hJ.2
      obtain ⟨I, hI⟩ := Finset.card_pos.mp hpos
      rw [Finset.mem_filter, Finset.mem_powersetCard] at hI
      exact hno ⟨I, hI.1.2, hI.2⟩
    have hcard : (Finset.univ : Finset (Fin (4 * p - 3))).card = 4 * p - 3 := by simp
    have ⟨hc4a, hc4b⟩ := reiher_cor4 p hp3 S Finset.univ hcard
    have hc5 := reiher_cor5 p hp3 S Finset.univ hcard
    have hml := reiher_main_lemma p hp3 S Finset.univ hcard hNp
    have h2eq0 : (2 : ZMod p) = 0 := by
      simp only [hNp, hN3p, Nat.cast_zero] at hc4a hc5
      linear_combination hc4a + hc4b + hc5 + hml
    have h2dvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2eq0)
    have : p ≤ 2 := Nat.le_of_dvd (by omega) h2dvd
    omega

/-- **Reiher's Theorem**: `s(C_p^2) ≤ 4 * p - 3` for every prime `p`. -/
theorem sConstant_sq_reiher (p : ℕ) [Fact p.Prime] :
    sConstant p (Fin 2 → ZMod p) ≤ 4 * p - 3 :=
  sConstant_le_of_forall (hasExactZeroSum_sq_reiher p)

/-- **Short zero-sum corollary**: `η(C_p^2) ≤ 3 * p - 2` for every prime `p`. -/
theorem hasBoundedZeroSum_sq_reiher (p : ℕ) [Fact p.Prime]
    (S : Fin (3 * p - 2) → Fin 2 → ZMod p) :
    HasBoundedZeroSum p S := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  let S' : Fin (4 * p - 3) → Fin 2 → ZMod p := fun i =>
    if h : i.val < 3 * p - 2 then S ⟨i.val, h⟩ else 0
  obtain ⟨I, hIcard, hIsum⟩ := hasExactZeroSum_sq_reiher p S'
  let I₀ : Finset (Fin (3 * p - 2)) :=
    Finset.univ.filter (fun j => (Fin.castLE (by omega : 3 * p - 2 ≤ 4 * p - 3) j) ∈ I)
  have hI₀_card_le : I₀.card ≤ p := by
    let emb : Fin (3 * p - 2) ↪ Fin (4 * p - 3) :=
      ⟨Fin.castLE (by omega), Fin.castLE_injective _⟩
    have hsub : I₀.map emb ⊆ I := by
      intro x hx
      rw [Finset.mem_map] at hx
      rcases hx with ⟨j, hj, rfl⟩
      exact (Finset.mem_filter.mp hj).2
    calc I₀.card = (I₀.map emb).card := (Finset.card_map emb).symm
      _ ≤ I.card := Finset.card_le_card hsub
      _ = p := hIcard
  have hI₀_ne : I₀.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hsub : I ⊆ Finset.univ.filter (fun i : Fin (4 * p - 3) => 3 * p - 2 ≤ i.val) := by
      intro i hi
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ i, ?_⟩
      by_contra hlt
      push Not at hlt
      have hmem : (⟨i.val, hlt⟩ : Fin (3 * p - 2)) ∈ I₀ := by
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _,
          (show Fin.castLE (by omega : 3 * p - 2 ≤ 4 * p - 3) ⟨i.val, hlt⟩ = i from Fin.ext rfl).symm ▸ hi⟩
      rw [hne] at hmem
      exact Finset.notMem_empty _ hmem
    have htail_card : (Finset.univ.filter (fun i : Fin (4 * p - 3) => 3 * p - 2 ≤ i.val)).card = p - 1 := by
      have h1 : (Finset.univ.filter (fun i : Fin (4 * p - 3) => i.val < 3 * p - 2)).card =
          (Finset.range (3 * p - 2)).card := by
        refine Finset.card_bij (fun (i : Fin (4 * p - 3)) _ => i.val) ?_ ?_ ?_
        · intro i hi; rw [Finset.mem_filter] at hi; exact Finset.mem_range.mpr hi.2
        · intro i _ j _ h; exact Fin.ext h
        · intro m hm
          rw [Finset.mem_range] at hm
          exact ⟨⟨m, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩, rfl⟩
      rw [Finset.card_range] at h1
      have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (4 * p - 3))))
        (p := fun i : Fin (4 * p - 3) => i.val < 3 * p - 2)
      simp only [Finset.card_univ, Fintype.card_fin, not_lt] at htot
      omega
    have hle := Finset.card_le_card hsub
    rw [hIcard, htail_card] at hle
    omega
  have hI₀_sum : ∑ j ∈ I₀, S j = 0 := by
    rw [← hIsum]
    symm
    let emb : Fin (3 * p - 2) ↪ Fin (4 * p - 3) :=
      ⟨Fin.castLE (by omega), Fin.castLE_injective _⟩
    have hsub : I₀.map emb ⊆ I := by
      intro x hx
      rw [Finset.mem_map] at hx
      rcases hx with ⟨j, hj, rfl⟩
      exact (Finset.mem_filter.mp hj).2
    rw [← Finset.sum_sdiff hsub]
    have hzero : ∑ i ∈ I \ I₀.map emb, S' i = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [Finset.mem_sdiff] at hi
      simp only [S']
      split_ifs with hlt
      · exfalso
        apply hi.2
        rw [Finset.mem_map]
        refine ⟨⟨i.val, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Fin.ext rfl⟩
        exact (show Fin.castLE (by omega : 3 * p - 2 ≤ 4 * p - 3) ⟨i.val, hlt⟩ = i from Fin.ext rfl).symm ▸ hi.1
      · rfl
    rw [hzero, zero_add, Finset.sum_map]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [S', emb, Function.Embedding.coeFn_mk, Fin.val_castLE, j.isLt, ↓reduceDIte, Fin.eta]
  exact ⟨I₀, hI₀_ne, hI₀_card_le, hI₀_sum⟩

/-- `η(C_p^2) ≤ 3 * p - 2` for every prime `p`. -/
theorem etaConstant_sq_reiher (p : ℕ) [Fact p.Prime] :
    etaConstant p (Fin 2 → ZMod p) ≤ 3 * p - 2 :=
  sLeConstant_le_of_forall (hasBoundedZeroSum_sq_reiher p)

/-- **Affine-plane bound in `C_p^3`**: If `S : Fin l → Fin 3 → ZMod p` lies in an affine plane
`{x | ∑ j, w j * x j = c}` with `w ≠ 0` and `4 * p - 3 ≤ l`, then `S` has an exact-length-`p`
zero-sum subsequence (hence also a bounded zero-sum of length `≤ p`). -/
theorem hasExactZeroSum_of_affine_plane (p : ℕ) [Fact p.Prime] {l : ℕ}
    (S : Fin l → Fin 3 → ZMod p) (w : Fin 3 → ZMod p) (hw : w ≠ 0) (c : ZMod p)
    (hplane : ∀ i, ∑ j : Fin 3, w j * S i j = c) (hl : 4 * p - 3 ≤ l) :
    HasExactZeroSum p S := by
  have hnz : ∃ k : Fin 3, w k ≠ 0 := by
    by_contra hall; push Not at hall; exact hw (funext hall)
  obtain ⟨k, hwk⟩ := hnz
  let proj : (Fin 3 → ZMod p) →+ (Fin 2 → ZMod p) :=
    { toFun := fun v j => v (k.succAbove j)
      map_zero' := by ext j; rfl
      map_add' := fun u v => by ext j; rfl }
  let S2 : Fin (4 * p - 3) → Fin 2 → ZMod p := fun i => proj (S (Fin.castLE hl i))
  obtain ⟨I, hIcard, hIsum⟩ := hasExactZeroSum_sq_reiher p S2
  let emb : Fin (4 * p - 3) ↪ Fin l := ⟨Fin.castLE hl, Fin.castLE_injective hl⟩
  refine ⟨I.map emb, by rw [Finset.card_map, hIcard], ?_⟩
  rw [Finset.sum_map]
  set σ : Fin 3 → ZMod p := ∑ i ∈ I, S (emb i)
  have hσ_other : ∀ j : Fin 2, σ (k.succAbove j) = 0 := by
    intro j
    have hj := congrArg (fun v : Fin 2 → ZMod p => v j) hIsum
    simpa [σ, S2, proj, emb, Finset.sum_apply] using hj
  have hσ_dot : ∑ idx : Fin 3, w idx * σ idx = 0 := by
    calc ∑ idx : Fin 3, w idx * σ idx
        = ∑ idx : Fin 3, ∑ i ∈ I, w idx * S (emb i) idx := by
            refine Finset.sum_congr rfl fun idx _ => ?_
            simp only [σ, Finset.sum_apply, Finset.mul_sum]
      _ = ∑ i ∈ I, ∑ idx : Fin 3, w idx * S (emb i) idx := Finset.sum_comm
      _ = ∑ _i ∈ I, c := Finset.sum_congr rfl fun i _ => hplane (emb i)
      _ = (I.card : ZMod p) * c := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = 0 := by rw [hIcard, ZMod.natCast_self, zero_mul]
  have hσ_k : σ k = 0 := by
    rw [Fin.sum_univ_succAbove _ k] at hσ_dot
    have hrest : ∑ j : Fin 2, w (k.succAbove j) * σ (k.succAbove j) = 0 :=
      Finset.sum_eq_zero fun j _ => by rw [hσ_other j, mul_zero]
    rw [hrest, add_zero] at hσ_dot
    exact (mul_eq_zero.mp hσ_dot).resolve_left hwk
  ext idx
  by_cases hidx : idx = k
  · subst hidx; exact hσ_k
  · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hidx
    exact hσ_other j

/-- **Linear-plane bound in `C_p^3`**: If `S : Fin l → Fin 3 → ZMod p` lies in a linear plane
`{x | ∑ j, w j * x j = 0}` with `w ≠ 0` and `3 * p - 2 ≤ l`, then `S` has a nonempty zero-sum
subsequence of length `≤ p`. -/
theorem hasBoundedZeroSum_of_linear_plane (p : ℕ) [Fact p.Prime] {l : ℕ}
    (S : Fin l → Fin 3 → ZMod p) (w : Fin 3 → ZMod p) (hw : w ≠ 0)
    (hplane : ∀ i, ∑ j : Fin 3, w j * S i j = 0) (hl : 3 * p - 2 ≤ l) :
    HasBoundedZeroSum p S := by
  have hnz : ∃ k : Fin 3, w k ≠ 0 := by
    by_contra hall; push Not at hall; exact hw (funext hall)
  obtain ⟨k, hwk⟩ := hnz
  let proj : (Fin 3 → ZMod p) →+ (Fin 2 → ZMod p) :=
    { toFun := fun v j => v (k.succAbove j)
      map_zero' := by ext j; rfl
      map_add' := fun u v => by ext j; rfl }
  let S2 : Fin (3 * p - 2) → Fin 2 → ZMod p := fun i => proj (S (Fin.castLE hl i))
  obtain ⟨I, hIne, hIcard, hIsum⟩ := hasBoundedZeroSum_sq_reiher p S2
  let emb : Fin (3 * p - 2) ↪ Fin l := ⟨Fin.castLE hl, Fin.castLE_injective hl⟩
  refine ⟨I.map emb, hIne.map, by rw [Finset.card_map]; exact hIcard, ?_⟩
  rw [Finset.sum_map]
  set σ : Fin 3 → ZMod p := ∑ i ∈ I, S (emb i)
  have hσ_other : ∀ j : Fin 2, σ (k.succAbove j) = 0 := by
    intro j
    have hj := congrArg (fun v : Fin 2 → ZMod p => v j) hIsum
    simpa [σ, S2, proj, emb, Finset.sum_apply] using hj
  have hσ_dot : ∑ idx : Fin 3, w idx * σ idx = 0 := by
    calc ∑ idx : Fin 3, w idx * σ idx
        = ∑ idx : Fin 3, ∑ i ∈ I, w idx * S (emb i) idx := by
            refine Finset.sum_congr rfl fun idx _ => ?_
            simp only [σ, Finset.sum_apply, Finset.mul_sum]
      _ = ∑ i ∈ I, ∑ idx : Fin 3, w idx * S (emb i) idx := Finset.sum_comm
      _ = ∑ _i ∈ I, (0 : ZMod p) := Finset.sum_congr rfl fun i _ => hplane (emb i)
      _ = 0 := Finset.sum_const_zero
  have hσ_k : σ k = 0 := by
    rw [Fin.sum_univ_succAbove _ k] at hσ_dot
    have hrest : ∑ j : Fin 2, w (k.succAbove j) * σ (k.succAbove j) = 0 :=
      Finset.sum_eq_zero fun j _ => by rw [hσ_other j, mul_zero]
    rw [hrest, add_zero] at hσ_dot
    exact (mul_eq_zero.mp hσ_dot).resolve_left hwk
  ext idx
  by_cases hidx : idx = k
  · subst hidx; exact hσ_k
  · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hidx
    exact hσ_other j

end ReiherAux

end DavenportC53
