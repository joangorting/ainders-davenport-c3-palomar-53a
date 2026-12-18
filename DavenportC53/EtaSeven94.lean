/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import Mathlib
public import DavenportC53.Defs
public import DavenportC53.ReiherSq
public import DavenportC53.EtaSevenCert2D
public import DavenportC53.EtaSevenCert3DCore
public import DavenportC53.EtaSevenCert3D_1
public import DavenportC53.EtaSevenCert3D_2
public import DavenportC53.EtaSevenCert3D_3

@[expose] public section

open scoped BigOperators

namespace DavenportC53

private local instance instFactPrimeSeven : Fact (Nat.Prime 7) := ⟨by decide⟩

/-! ### Part 1: 2D Bitmask Encoding & Soundness of `shift2D7` and `addVec2D7` -/

private def IsSZF7 {G : Type*} [AddCommMonoid G] (M : Multiset G) : Prop :=
  ∀ N ≤ M, 1 ≤ N.card → N.card ≤ 7 → N.sum ≠ 0


private lemma multiset_count_erase {α : Type*} [DecidableEq α] (s : Multiset α) (a b : α) :
    (s.erase a).count b = if b = a then s.count a - 1 else s.count b := by
  split_ifs with h
  · subst h; exact Multiset.count_erase_self b s
  · exact Multiset.count_erase_of_ne h s

private lemma multiset_take_card {α : Type*} {M : Multiset α} {k : ℕ} (hk : k ≤ M.card) :
    ∃ l : List α, l.length = k ∧ Multiset.ofList l ≤ M := by
  obtain ⟨l0, rfl⟩ := Quotient.exists_rep M
  have hlen : k ≤ l0.length := by simpa using hk
  refine ⟨l0.take k, by simp [hlen], ?_⟩
  have h1 : l0 = l0.take k ++ l0.drop k := (List.take_append_drop k l0).symm
  change Multiset.ofList (l0.take k) ≤ Multiset.ofList l0
  conv_rhs => rw [h1, ← Multiset.coe_add]
  exact Multiset.le_add_right _ _

private lemma multiset_filter_sum {α β : Type*} [DecidableEq α] (p : α → Prop) [DecidablePred p]
    (s : Finset β) (f : β → Multiset α) :
    (∑ i ∈ s, f i).filter p = ∑ i ∈ s, (f i).filter p := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, Multiset.filter_add, ih]

private lemma multiset_filter_le_of_imp {α : Type*} [DecidableEq α] {M : Multiset α}
    {p q : α → Prop} [DecidablePred p] [DecidablePred q]
    (h : ∀ x ∈ M, p x → q x) : M.filter p ≤ M.filter q := by
  rw [Multiset.le_iff_count]; intro x
  simp only [Multiset.count_filter]
  split_ifs with hp hq
  · exact le_rfl
  · by_cases hxM : x ∈ M
    · exact absurd (h x hxM hp) hq
    · simp [Multiset.count_eq_zero.mpr hxM]
  · exact Nat.zero_le _
  · exact le_rfl

private lemma isSZF7_of_le {G : Type*} [AddCommMonoid G] {M₁ M₂ : Multiset G}
    (h : M₁ ≤ M₂) (hszf : IsSZF7 M₂) : IsSZF7 M₁ :=
  fun N hN h1 h7 => hszf N (hN.trans h) h1 h7

private lemma multiset_exists_le_of_le_map {α β : Type*} [DecidableEq β]
    {f : α → β} {M : Multiset α} {N : Multiset β} (h : N ≤ M.map f) :
    ∃ K ≤ M, K.map f = N := by
  induction M using Multiset.induction_on generalizing N with
  | empty =>
    simp only [Multiset.map_zero, Multiset.le_zero] at h
    exact ⟨0, le_rfl, by simp [h]⟩
  | cons a s ih =>
    rw [Multiset.map_cons] at h
    by_cases hfa : f a ∈ N
    · have hle : N.erase (f a) ≤ s.map f := by
        rw [Multiset.le_iff_count] at h ⊢
        intro b
        have hb := h b
        rw [Multiset.count_cons] at hb
        rw [multiset_count_erase]
        by_cases hEq : b = f a <;> simp [hEq] at hb ⊢ <;> omega
      obtain ⟨K, hKs, hKmap⟩ := ih hle
      refine ⟨a ::ₘ K, Multiset.cons_le_cons a hKs, ?_⟩
      rw [Multiset.map_cons, hKmap, Multiset.cons_erase hfa]
    · have hle : N ≤ s.map f := by
        rw [Multiset.le_iff_count] at h ⊢
        intro b
        have hb := h b
        rw [Multiset.count_cons] at hb
        split_ifs at hb with hEq
        · subst hEq; simp [Multiset.count_eq_zero.mpr hfa]
        · exact hb
      obtain ⟨K, hKs, hKmap⟩ := ih hle
      exact ⟨K, hKs.trans (Multiset.le_cons_self s a), hKmap⟩

private lemma isSZF7_map_addEquiv {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    [DecidableEq H] (e : G ≃+ H) {M : Multiset G} (hszf : IsSZF7 M) :
    IsSZF7 (M.map e) := by
  intro N hN h1 h7 hsum
  obtain ⟨K, hKM, hKmap⟩ := multiset_exists_le_of_le_map hN
  have hKcard : K.card = N.card := by rw [← hKmap, Multiset.card_map]
  have hKsum : e K.sum = 0 := by rw [map_multiset_sum, hKmap, hsum]
  exact hszf K hKM (hKcard ▸ h1) (hKcard ▸ h7) (e.injective (by rwa [map_zero]))

private lemma isSZF7_of_map_inj {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (f : G →+ H) (_hf : Function.Injective f) {M : Multiset G} (hszf : IsSZF7 (M.map f)) :
    IsSZF7 M := by
  intro N hN h1 h7 hsum
  exact hszf (N.map f) (Multiset.map_le_map hN) (by simpa using h1) (by simpa using h7)
    (by rw [← map_multiset_sum, hsum, map_zero])

private def idx2_7 (v : Fin 2 → ZMod 7) : ℕ :=
  (v 0).val * 7 + (v 1).val

private lemma idx2_7_lt (v : Fin 2 → ZMod 7) : idx2_7 v < 49 := by
  have h0 : (v 0).val < 7 := (v 0).val_lt
  have h1 : (v 1).val < 7 := (v 1).val_lt
  unfold idx2_7; omega

private lemma idx2_7_inj {u v : Fin 2 → ZMod 7} (h : idx2_7 u = idx2_7 v) : u = v := by
  have hu0 : (u 0).val < 7 := (u 0).val_lt
  have hu1 : (u 1).val < 7 := (u 1).val_lt
  have hv0 : (v 0).val < 7 := (v 0).val_lt
  have hv1 : (v 1).val < 7 := (v 1).val_lt
  unfold idx2_7 at h
  funext i; fin_cases i
  · exact ZMod.val_injective 7 (by dsimp; omega)
  · exact ZMod.val_injective 7 (by dsimp; omega)

private lemma idx2_7_zero : idx2_7 (0 : Fin 2 → ZMod 7) = 0 := by
  simp [idx2_7]

private lemma lo2_7_testBit :
    ∀ (k : Fin 49) (vy : Fin 7),
      (mask7_7 * ((1 <<< (7 - vy.val)) - 1)).testBit k.val = decide (k.val % 7 < 7 - vy.val) := by
  decide

private lemma hi2_7_testBit :
    ∀ (k : Fin 49) (vy : Fin 7),
      (mask7_7 * (((1 <<< vy.val) - 1) <<< (7 - vy.val))).testBit k.val =
        decide (7 - vy.val ≤ k.val % 7) := by
  decide

private lemma maskAll49_testBit :
    ∀ k : Fin 49, maskAll49.testBit k.val = true := by
  decide

private lemma lo2_7_lt : ∀ vy : Fin 7,
    mask7_7 * ((1 <<< (7 - vy.val)) - 1) < 2 ^ (49 - vy.val) := by decide

private lemma hi2_7_lt : ∀ vy : Fin 7,
    mask7_7 * (((1 <<< vy.val) - 1) <<< (7 - vy.val)) < 2 ^ 49 := by decide

private lemma maskAll49_lt : maskAll49 < 2 ^ 49 := by decide

private lemma shift2D7_lt {m : ℕ} (hm : m < 2 ^ 49) (vx vy : ZMod 7) :
    shift2D7 m vx.val vy.val < 2 ^ 49 := by
  unfold shift2D7
  have hvx : vx.val < 7 := vx.val_lt
  have hvy : vy.val < 7 := vy.val_lt
  set m1 :=
    if vy.val == 0 then m
    else
      let lo := mask7_7 * ((1 <<< (7 - vy.val)) - 1)
      let hi := mask7_7 * (((1 <<< vy.val) - 1) <<< (7 - vy.val))
      ((m &&& lo) <<< vy.val) ||| ((m &&& hi) >>> (7 - vy.val))
  have hm1 : m1 < 2 ^ 49 := by
    dsimp only [m1]
    split_ifs
    · exact hm
    · apply Nat.or_lt_two_pow
      · have hlo : m &&& (mask7_7 * ((1 <<< (7 - vy.val)) - 1)) < 2 ^ (49 - vy.val) :=
          Nat.and_lt_two_pow m (lo2_7_lt ⟨vy.val, hvy⟩)
        rw [Nat.shiftLeft_eq]
        have hmul := Nat.mul_lt_mul_of_pos_right hlo (Nat.two_pow_pos vy.val)
        simpa [← Nat.pow_add, show 49 - vy.val + vy.val = 49 by omega] using hmul
      · have hhi : m &&& (mask7_7 * (((1 <<< vy.val) - 1) <<< (7 - vy.val))) < 2 ^ 49 :=
          Nat.and_lt_two_pow m (hi2_7_lt ⟨vy.val, hvy⟩)
        exact lt_of_le_of_lt (Nat.shiftRight_le _ _) hhi
  change (if vx.val == 0 then m1 else ((m1 <<< (7 * vx.val)) ||| (m1 >>> (49 - 7 * vx.val))) &&& maskAll49) < 2 ^ 49
  split_ifs
  · exact hm1
  · exact Nat.and_lt_two_pow _ maskAll49_lt

private lemma shift2D7_testBit {m : ℕ} (hm : m < 2 ^ 49) (v u : Fin 2 → ZMod 7) :
    (shift2D7 m (v 0).val (v 1).val).testBit (idx2_7 (u + v)) = m.testBit (idx2_7 u) := by
  set vx := (v 0).val
  set vy := (v 1).val
  set ux := (u 0).val
  set uy := (u 1).val
  have hvx : vx < 7 := (v 0).val_lt
  have hvy : vy < 7 := (v 1).val_lt
  have hux : ux < 7 := (u 0).val_lt
  have huy : uy < 7 := (u 1).val_lt
  have hidx_uv : idx2_7 (u + v) = ((ux + vx) % 7) * 7 + ((uy + vy) % 7) := by
    simp [idx2_7, ZMod.val_add, ux, uy, vx, vy]
  have hidx_u : idx2_7 u = ux * 7 + uy := rfl
  rw [hidx_uv, hidx_u]
  set m1 :=
    if vy == 0 then m
    else
      let lo := mask7_7 * ((1 <<< (7 - vy)) - 1)
      let hi := mask7_7 * (((1 <<< vy) - 1) <<< (7 - vy))
      ((m &&& lo) <<< vy) ||| ((m &&& hi) >>> (7 - vy))
  have hm1_lt : m1 < 2 ^ 49 := by
    dsimp only [m1]
    split_ifs
    · exact hm
    · apply Nat.or_lt_two_pow
      · have hlo : m &&& (mask7_7 * ((1 <<< (7 - vy)) - 1)) < 2 ^ (49 - vy) :=
          Nat.and_lt_two_pow m (lo2_7_lt ⟨vy, hvy⟩)
        rw [Nat.shiftLeft_eq]
        have hmul := Nat.mul_lt_mul_of_pos_right hlo (Nat.two_pow_pos vy)
        simpa [← Nat.pow_add, show 49 - vy + vy = 49 by omega] using hmul
      · exact lt_of_le_of_lt (Nat.shiftRight_le _ _) (Nat.and_lt_two_pow m (hi2_7_lt ⟨vy, hvy⟩))
  have hm1 : ∀ (ax : ℕ), ax < 7 →
      m1.testBit (ax * 7 + (uy + vy) % 7) = m.testBit (ax * 7 + uy) := by
    intro ax hax
    dsimp only [m1]
    by_cases hvy0 : vy = 0
    · simp [hvy0, Nat.mod_eq_of_lt huy]
    · have hvy_beq : (vy == 0) = false := beq_false_of_ne hvy0
      simp only [hvy_beq, Bool.false_eq_true, ↓reduceIte]
      simp only [Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_shiftRight, Nat.testBit_and]
      by_cases hsum : uy + vy < 7
      · rw [Nat.mod_eq_of_lt hsum]
        have hsub : ax * 7 + (uy + vy) - vy = ax * 7 + uy := by omega
        have hlo_t : (mask7_7 * ((1 <<< (7 - vy)) - 1)).testBit (ax * 7 + uy) = true := by
          rw [lo2_7_testBit ⟨ax * 7 + uy, by omega⟩ ⟨vy, hvy⟩]; simp only [decide_eq_true_eq]; omega
        have hhi_f :
            (mask7_7 * (((1 <<< vy) - 1) <<< (7 - vy))).testBit (7 - vy + (ax * 7 + (uy + vy))) = false := by
          by_cases hlt : 7 - vy + (ax * 7 + (uy + vy)) < 49
          · rw [hi2_7_testBit ⟨_, hlt⟩ ⟨vy, hvy⟩]; simp only [decide_eq_false_iff_not]; omega
          · exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (hi2_7_lt ⟨vy, hvy⟩)
              (Nat.pow_le_pow_right (by omega) (by omega)))
        simp [show vy ≤ ax * 7 + (uy + vy) by omega, hsub, hlo_t, hhi_f]
      · have hmod : (uy + vy) % 7 = uy + vy - 7 := by omega
        rw [hmod]
        have hhi_t : (mask7_7 * (((1 <<< vy) - 1) <<< (7 - vy))).testBit
            (7 - vy + (ax * 7 + (uy + vy - 7))) = true := by
          have heq : 7 - vy + (ax * 7 + (uy + vy - 7)) = ax * 7 + uy := by omega
          rw [heq, hi2_7_testBit ⟨ax * 7 + uy, by omega⟩ ⟨vy, hvy⟩]; simp only [decide_eq_true_eq]; omega
        have hadd : 7 - vy + (ax * 7 + (uy + vy - 7)) = ax * 7 + uy := by omega
        have hlo_f : (decide (vy ≤ ax * 7 + (uy + vy - 7)) &&
            (m.testBit (ax * 7 + (uy + vy - 7) - vy) &&
             (mask7_7 * ((1 <<< (7 - vy)) - 1)).testBit (ax * 7 + (uy + vy - 7) - vy))) = false := by
          by_cases hge : vy ≤ ax * 7 + (uy + vy - 7)
          · have hlt : ax * 7 + (uy + vy - 7) - vy < 49 := by omega
            have hrem : (ax * 7 + (uy + vy - 7) - vy) % 7 = uy := by omega
            have hlo_b : (mask7_7 * ((1 <<< (7 - vy)) - 1)).testBit (ax * 7 + (uy + vy - 7) - vy) = false := by
              rw [lo2_7_testBit ⟨_, hlt⟩ ⟨vy, hvy⟩]; simp only [decide_eq_false_iff_not, hrem]; omega
            simp [hge, hlo_b]
          · simp [hge]
        rw [hadd] at hhi_t; rw [hlo_f, Bool.false_or, hadd, hhi_t, Bool.and_true]
  change (if vx == 0 then m1 else ((m1 <<< (7 * vx)) ||| (m1 >>> (49 - 7 * vx))) &&& maskAll49).testBit
      (((ux + vx) % 7) * 7 + (uy + vy) % 7) = m.testBit (ux * 7 + uy)
  by_cases hvx0 : vx = 0
  · simp only [hvx0, beq_self_eq_true, ↓reduceIte, add_zero, Nat.mod_eq_of_lt hux]
    exact hm1 ux hux
  · have hvx_beq : (vx == 0) = false := beq_false_of_ne hvx0
    simp only [hvx_beq, Bool.false_eq_true, ↓reduceIte]
    set ny := (uy + vy) % 7
    have hny : ny < 7 := Nat.mod_lt _ (by omega)
    have hmask : maskAll49.testBit (((ux + vx) % 7) * 7 + ny) = true :=
      maskAll49_testBit ⟨((ux + vx) % 7) * 7 + ny, by have := Nat.mod_lt (ux + vx) (by omega : 0 < 7); omega⟩
    simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_shiftRight,
      hmask, Bool.and_true]
    by_cases hsum : ux + vx < 7
    · rw [Nat.mod_eq_of_lt hsum]
      have hge : 7 * vx ≤ (ux + vx) * 7 + ny := by omega
      have hsub : (ux + vx) * 7 + ny - 7 * vx = ux * 7 + ny := by omega
      have hhi0 : m1.testBit (49 - 7 * vx + ((ux + vx) * 7 + ny)) = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hm1_lt (Nat.pow_le_pow_right (by omega) (by omega)))
      simp [hge, hsub, hhi0, hm1 ux hux]
    · have hmod : (ux + vx) % 7 = ux + vx - 7 := by omega
      rw [hmod]
      have hlt : ¬ (7 * vx ≤ (ux + vx - 7) * 7 + ny) := by omega
      have hadd : 49 - 7 * vx + ((ux + vx - 7) * 7 + ny) = ux * 7 + ny := by omega
      simp [hlt, hadd, hm1 ux hux]

private lemma sub_cons_iff7 {G : Type*} [AddCommGroup G] [DecidableEq G]
    (M : Multiset G) (v : G) (N : Multiset G) :
    N ≤ v ::ₘ M ↔ N ≤ M ∨ (v ∈ N ∧ N.erase v ≤ M) := by
  constructor
  · intro h
    by_cases hv : v ∈ N
    · right
      refine ⟨hv, ?_⟩
      rw [Multiset.le_iff_count] at h ⊢
      intro x; have hx := h x
      rw [Multiset.count_cons] at hx; rw [multiset_count_erase]
      by_cases hEq : x = v <;> simp [hEq] at hx ⊢ <;> omega
    · left
      rw [Multiset.le_iff_count] at h ⊢
      intro x; have hx := h x
      rw [Multiset.count_cons] at hx
      split_ifs at hx with heq
      · subst heq; simp [Multiset.count_eq_zero.mpr hv]
      · exact hx
  · rintro (h | ⟨hv, h⟩)
    · exact h.trans (Multiset.le_cons_self M v)
    · rw [← Multiset.cons_erase hv]; exact Multiset.cons_le_cons v h

private lemma and_pow2_ne_zero_iff (n k : ℕ) : ((n &&& (1 <<< k)) != 0) = n.testBit k := by
  have h1 : (1 <<< k) = 2 ^ k := by simp [Nat.shiftLeft_eq]
  rw [h1]
  by_cases h : n.testBit k
  · simp only [h, bne_iff_ne, ne_eq]
    intro h0
    have := congrArg (fun x => Nat.testBit x k) h0
    simp [Nat.testBit_and, h] at this
  · simp only [h, bne_eq_false_iff_eq]
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
    by_cases hik : k = i
    · subst hik; simp [h]
    · simp [hik]

private lemma and_one_ne_zero_iff7 (n : ℕ) : ((n &&& 1) != 0) = n.testBit 0 := by
  simpa using and_pow2_ne_zero_iff n 0

private lemma one_shl_testBit (k j : ℕ) : (1 <<< k).testBit j = decide (k = j) := by
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]

private lemma zmod7_neg_val (x : ZMod 7) : (-x).val = (7 - x.val) % 7 := by
  fin_cases x <;> decide

private structure DPValid2D7 (M : Multiset (Fin 2 → ZMod 7)) (dp : DP7) : Prop where
  lt1 : dp.d1 < 2 ^ 49
  lt2 : dp.d2 < 2 ^ 49
  lt3 : dp.d3 < 2 ^ 49
  lt4 : dp.d4 < 2 ^ 49
  lt5 : dp.d5 < 2 ^ 49
  lt6 : dp.d6 < 2 ^ 49
  bit1 : ∀ u, dp.d1.testBit (idx2_7 u) = true ↔ ∃ N ≤ M, N.card = 1 ∧ N.sum = u
  bit2 : ∀ u, dp.d2.testBit (idx2_7 u) = true ↔ ∃ N ≤ M, N.card = 2 ∧ N.sum = u
  bit3 : ∀ u, dp.d3.testBit (idx2_7 u) = true ↔ ∃ N ≤ M, N.card = 3 ∧ N.sum = u
  bit4 : ∀ u, dp.d4.testBit (idx2_7 u) = true ↔ ∃ N ≤ M, N.card = 4 ∧ N.sum = u
  bit5 : ∀ u, dp.d5.testBit (idx2_7 u) = true ↔ ∃ N ≤ M, N.card = 5 ∧ N.sum = u
  bit6 : ∀ u, dp.d6.testBit (idx2_7 u) = true ↔ ∃ N ≤ M, N.card = 6 ∧ N.sum = u

private lemma dpValid2D7_init : DPValid2D7 0 dp7Init := by
  refine ⟨by norm_num [dp7Init], by norm_num [dp7Init], by norm_num [dp7Init],
    by norm_num [dp7Init], by norm_num [dp7Init], by norm_num [dp7Init],
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals intro u; simp [dp7Init]

private lemma dp_step_bit {M : Multiset (Fin 2 → ZMod 7)} {dk dk1 : ℕ} {k : ℕ}
    (hdk : dk < 2 ^ 49)
    (hbitk : ∀ u, dk.testBit (idx2_7 u) = true ↔ ∃ N ≤ M, N.card = k ∧ N.sum = u)
    (hbitk1 : ∀ u, dk1.testBit (idx2_7 u) = true ↔ ∃ N ≤ M, N.card = k + 1 ∧ N.sum = u)
    (v u : Fin 2 → ZMod 7) :
    (dk1 ||| shift2D7 dk (v 0).val (v 1).val).testBit (idx2_7 u) = true ↔
      ∃ N ≤ v ::ₘ M, N.card = k + 1 ∧ N.sum = u := by
  rw [Nat.testBit_or, Bool.or_eq_true, hbitk1]
  have hsh : (shift2D7 dk (v 0).val (v 1).val).testBit (idx2_7 u) = dk.testBit (idx2_7 (u - v)) := by
    have := shift2D7_testBit hdk v (u - v)
    simpa [sub_add_cancel] using this
  rw [hsh, hbitk]
  constructor
  · rintro (⟨N, hNM, hNc, hNs⟩ | ⟨N, hNM, hNc, hNs⟩)
    · exact ⟨N, hNM.trans (Multiset.le_cons_self M v), hNc, hNs⟩
    · exact ⟨v ::ₘ N, Multiset.cons_le_cons v hNM, by simp [hNc], by simp [hNs]⟩
  · rintro ⟨N, hN, hNc, hNs⟩
    rcases (sub_cons_iff7 M v N).mp hN with hNM | ⟨hvN, hNer⟩
    · exact Or.inl ⟨N, hNM, hNc, hNs⟩
    · right
      refine ⟨N.erase v, hNer, ?_, ?_⟩
      · have h1 := Multiset.card_cons v (N.erase v)
        rw [Multiset.cons_erase hvN] at h1; omega
      · have h1 := Multiset.sum_cons v (N.erase v)
        rw [Multiset.cons_erase hvN] at h1
        rw [h1] at hNs; linear_combination hNs

private lemma addVec2D7_sound {M : Multiset (Fin 2 → ZMod 7)} {dp : DP7} {v : Fin 2 → ZMod 7}
    (hval : DPValid2D7 M dp) (hszf : IsSZF7 (v ::ₘ M)) :
    ∃ dp', addVec2D7 dp (v 0).val (v 1).val = some dp' ∧ DPValid2D7 (v ::ₘ M) dp' := by
  set vx := (v 0).val
  set vy := (v 1).val
  have hinv_eq : ((7 - vx) % 7) * 7 + ((7 - vy) % 7) = idx2_7 (-v) := by
    simp [idx2_7, zmod7_neg_val, vx, vy]
  have hcheck_inv : ((dp.d1 ||| dp.d2 ||| dp.d3 ||| dp.d4 ||| dp.d5 ||| dp.d6) &&&
      (1 <<< (((7 - vx) % 7) * 7 + ((7 - vy) % 7)))) != 0 ↔ False := by
    rw [hinv_eq, and_pow2_ne_zero_iff]
    simp only [Nat.testBit_or, Bool.or_eq_true, iff_false, not_or]
    have noNeg : ∀ k, 1 ≤ k → k ≤ 6 → ¬ (∃ N ≤ M, N.card = k ∧ N.sum = -v) := by
      rintro k hk1 hk6 ⟨N, hNM, hNc, hNs⟩
      exact hszf (v ::ₘ N) (Multiset.cons_le_cons v hNM) (by simp) (by simp [hNc]; omega)
        (by simp [hNs])
    refine ⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · rw [hval.bit1]; exact noNeg 1 (by omega) (by omega)
    · rw [hval.bit2]; exact noNeg 2 (by omega) (by omega)
    · rw [hval.bit3]; exact noNeg 3 (by omega) (by omega)
    · rw [hval.bit4]; exact noNeg 4 (by omega) (by omega)
    · rw [hval.bit5]; exact noNeg 5 (by omega) (by omega)
    · rw [hval.bit6]; exact noNeg 6 (by omega) (by omega)
  have hinv_false : (((dp.d1 ||| dp.d2 ||| dp.d3 ||| dp.d4 ||| dp.d5 ||| dp.d6) &&&
      (1 <<< (((7 - vx) % 7) * 7 + ((7 - vy) % 7)))) != 0) = false :=
    Bool.eq_false_iff.mpr (by intro h; exact hcheck_inv.mp h)
  set d6' := dp.d6 ||| shift2D7 dp.d5 vx vy
  set d5' := dp.d5 ||| shift2D7 dp.d4 vx vy
  set d4' := dp.d4 ||| shift2D7 dp.d3 vx vy
  set d3' := dp.d3 ||| shift2D7 dp.d2 vx vy
  set d2' := dp.d2 ||| shift2D7 dp.d1 vx vy
  set d1' := dp.d1 ||| (1 <<< (vx * 7 + vy))
  have hb1 : ∀ u, d1'.testBit (idx2_7 u) = true ↔ ∃ N ≤ v ::ₘ M, N.card = 1 ∧ N.sum = u := by
    intro u; simp only [d1', Nat.testBit_or, Bool.or_eq_true, hval.bit1, one_shl_testBit,
      decide_eq_true_eq]
    constructor
    · rintro (⟨N, hNM, hNc, hNs⟩ | hidx)
      · exact ⟨N, hNM.trans (Multiset.le_cons_self M v), hNc, hNs⟩
      · have huv : v = u := idx2_7_inj hidx
        exact ⟨{v}, Multiset.singleton_le.mpr (Multiset.mem_cons_self v M), by simp, by simp [huv]⟩
    · rintro ⟨N, hN, hNc, hNs⟩
      obtain ⟨w, rfl⟩ := Multiset.card_eq_one.mp hNc
      simp only [Multiset.sum_singleton] at hNs; subst hNs
      rcases Multiset.mem_cons.mp (Multiset.singleton_le.mp hN) with rfl | hwM
      · exact Or.inr rfl
      · exact Or.inl ⟨{w}, Multiset.singleton_le.mpr hwM, by simp, by simp⟩
  have hb2 := dp_step_bit hval.lt1 hval.bit1 hval.bit2 v
  have hb3 := dp_step_bit hval.lt2 hval.bit2 hval.bit3 v
  have hb4 := dp_step_bit hval.lt3 hval.bit3 hval.bit4 v
  have hb5 := dp_step_bit hval.lt4 hval.bit4 hval.bit5 v
  have hb6 := dp_step_bit hval.lt5 hval.bit5 hval.bit6 v
  have hbit0_false : (((d1' ||| d2' ||| d3' ||| d4' ||| d5' ||| d6') &&& 1) != 0) = false := by
    rw [and_one_ne_zero_iff7, ← idx2_7_zero]
    apply Bool.eq_false_iff.mpr
    intro h0
    simp only [Nat.testBit_or, Bool.or_eq_true] at h0
    rcases h0 with ((((h | h) | h) | h) | h) | h
    · obtain ⟨N, hN, hNc, hNs⟩ := (hb1 0).mp h; exact hszf N hN (by omega) (by omega) hNs
    · obtain ⟨N, hN, hNc, hNs⟩ := (hb2 0).mp h; exact hszf N hN (by omega) (by omega) hNs
    · obtain ⟨N, hN, hNc, hNs⟩ := (hb3 0).mp h; exact hszf N hN (by omega) (by omega) hNs
    · obtain ⟨N, hN, hNc, hNs⟩ := (hb4 0).mp h; exact hszf N hN (by omega) (by omega) hNs
    · obtain ⟨N, hN, hNc, hNs⟩ := (hb5 0).mp h; exact hszf N hN (by omega) (by omega) hNs
    · obtain ⟨N, hN, hNc, hNs⟩ := (hb6 0).mp h; exact hszf N hN (by omega) (by omega) hNs
  refine ⟨DP7.mk d1' d2' d3' d4' d5' d6', ?_, ?_⟩
  · unfold addVec2D7
    simp only [vx, vy] at hinv_false hbit0_false ⊢
    rw [hinv_false]; simp only [Bool.false_eq_true, ↓reduceIte]
    change (if ((d1' ||| d2' ||| d3' ||| d4' ||| d5' ||| d6') &&& 1) != 0 then none
            else some (DP7.mk d1' d2' d3' d4' d5' d6')) = some (DP7.mk d1' d2' d3' d4' d5' d6')
    rw [hbit0_false]; rfl
  · refine ⟨Nat.or_lt_two_pow hval.lt1 ?_,
      Nat.or_lt_two_pow hval.lt2 (shift2D7_lt hval.lt1 (v 0) (v 1)),
      Nat.or_lt_two_pow hval.lt3 (shift2D7_lt hval.lt2 (v 0) (v 1)),
      Nat.or_lt_two_pow hval.lt4 (shift2D7_lt hval.lt3 (v 0) (v 1)),
      Nat.or_lt_two_pow hval.lt5 (shift2D7_lt hval.lt4 (v 0) (v 1)),
      Nat.or_lt_two_pow hval.lt6 (shift2D7_lt hval.lt5 (v 0) (v 1)),
      hb1, hb2, hb3, hb4, hb5, hb6⟩
    rw [Nat.shiftLeft_eq, one_mul]
    exact Nat.pow_lt_pow_right (by omega) (idx2_7_lt v)

private lemma addList2D7_sound (vs : List (Fin 2 → ZMod 7)) :
    ∀ {M : Multiset (Fin 2 → ZMod 7)} {dp : DP7},
      DPValid2D7 M dp → IsSZF7 (M + Multiset.ofList vs) →
      ∃ dp', addList2D7 dp (vs.map fun v => ((v 0).val, (v 1).val)) = some dp' ∧
        DPValid2D7 (M + Multiset.ofList vs) dp' := by
  induction vs with
  | nil =>
    intro M dp hval _
    exact ⟨dp, rfl, by simpa using hval⟩
  | cons v rest ih =>
    intro M dp hval hszf
    have hle : v ::ₘ M ≤ M + Multiset.ofList (v :: rest) := by
      rw [← Multiset.cons_coe, Multiset.add_cons]
      exact Multiset.cons_le_cons v (Multiset.le_add_right M _)
    obtain ⟨dp1, hdp1, hval1⟩ := addVec2D7_sound hval (isSZF7_of_le hle hszf)
    have hEq : (v ::ₘ M) + Multiset.ofList rest = M + Multiset.ofList (v :: rest) := by
      rw [← Multiset.cons_coe, Multiset.cons_add, Multiset.add_cons]
    obtain ⟨dp2, hdp2, hval2⟩ := ih hval1 (hEq ▸ hszf)
    refine ⟨dp2, ?_, hEq ▸ hval2⟩
    simp only [List.map_cons, addList2D7, hdp1, hdp2]

/-! ### Part 2: 1D Pattern Classification in `ZMod 7` & 2D Plane Bounds -/

private lemma zmod7_multiset_card_le_six {M : Multiset (ZMod 7)} (hszf : IsSZF7 M) :
    M.card ≤ 6 := by
  by_contra hgt; push Not at hgt
  obtain ⟨l, hllen, hLM⟩ := multiset_take_card (show 7 ≤ M.card by omega)
  let pref : Fin 8 → ZMod 7 := fun i => (l.take i.val).sum
  obtain ⟨i, j, hij, hEq⟩ := Fintype.exists_ne_map_eq_of_card_lt pref (by simp)
  wlog hlt : i.val < j.val generalizing i j
  · exact this j i hij.symm hEq.symm (by omega)
  let sub := (l.drop i.val).take (j.val - i.val)
  have hsub_le : Multiset.ofList sub ≤ (l : Multiset (ZMod 7)) := by
    have h1 : l = l.take i.val ++ l.drop i.val := (List.take_append_drop i.val l).symm
    have h2 : l.drop i.val = sub ++ (l.drop i.val).drop (j.val - i.val) :=
      (List.take_append_drop (j.val - i.val) (l.drop i.val)).symm
    rw [h1, h2]
    rw [← Multiset.coe_add, ← Multiset.coe_add]
    exact (Multiset.le_add_right _ _).trans (Multiset.le_add_left _ _)
  have hsub_len : sub.length = j.val - i.val := by
    simp only [sub, List.length_take, List.length_drop]; omega
  have hsub_sum : sub.sum = 0 := by
    have htake : l.take j.val = l.take i.val ++ sub := by
      have h1 := List.take_add (i := i.val) (j := j.val - i.val) (l := l)
      rw [show i.val + (j.val - i.val) = j.val by omega] at h1
      exact h1
    have hsum := congrArg List.sum htake
    rw [List.sum_append] at hsum
    change (l.take i.val).sum = (l.take j.val).sum at hEq
    rw [hEq] at hsum
    linear_combination hsum.symm
  exact hszf (Multiset.ofList sub) (hsub_le.trans hLM)
    (by simp [hsub_len]; omega) (by simp [hsub_len]; omega) (by simpa using hsub_sum)

private lemma mem_nondec1D7 (w start : ℕ) (hstart : 1 ≤ start) :
    ∀ l : List ℕ, l.length = w → l.Pairwise (· ≤ ·) → (∀ x ∈ l, start ≤ x ∧ x ≤ 6) →
      l ∈ nondec1D7 w start := by
  induction w generalizing start with
  | zero =>
    intro l hl _ _
    cases l with
    | nil => simp [nondec1D7]
    | cons => simp at hl
  | succ w' ih =>
    intro l hl hpw hbd
    cases l with
    | nil => simp at hl
    | cons x xs =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
      rw [List.pairwise_cons] at hpw
      simp only [nondec1D7, List.mem_flatMap, List.mem_filter, List.mem_map, decide_eq_true_eq]
      refine ⟨x, ⟨?_, (hbd x (by simp)).1⟩, xs, ih x (by have := hbd x (by simp); omega) xs hl hpw.2 (fun y hy => ⟨hpw.1 y hy, (hbd y (by simp [hy])).2⟩), rfl⟩
      have hx := hbd x (by simp)
      have h16 : x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 := by omega
      rcases h16 with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

private lemma isSzf1D7_go_sound :
    ∀ (xs : List ℕ) (reach : ℕ) (M0 : Multiset (ZMod 7)),
      reach < 128 →
      (∀ z : ZMod 7, reach.testBit z.val = true ↔ ∃ N ≤ M0, N.sum = z) →
      (∀ x ∈ xs, 1 ≤ x ∧ x ≤ 6) →
      IsSZF7 (M0 + Multiset.ofList (xs.map (Nat.cast : ℕ → ZMod 7))) →
      M0.card + xs.length ≤ 6 →
      isSzf1D7.go reach xs = true := by
  intro xs
  induction xs with
  | nil => intro _ _ _ _ _ _ _; rfl
  | cons x xs ih =>
    intro reach M0 hlt hbit hbd hszf hlen
    have hx := hbd x (by simp)
    set sh := (((reach <<< x) ||| (reach >>> (7 - x))) &&& 127)
    have hsh_bit : ∀ z : ZMod 7, sh.testBit z.val = reach.testBit (z - (x : ZMod 7)).val := by
      intro z
      have hz := z.val_lt
      have h127 : (127 : ℕ).testBit z.val = true := by
        have : ∀ k : Fin 7, (127 : ℕ).testBit k.val = true := by decide
        exact this ⟨z.val, hz⟩
      simp only [sh, Nat.testBit_and, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_shiftRight,
        h127, Bool.and_true]
      have hx_val : (x : ZMod 7).val = x := by rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
      have hsub_val : (z - (x : ZMod 7)).val = if x ≤ z.val then z.val - x else 7 - x + z.val := by
        rw [sub_eq_add_neg, ZMod.val_add, zmod7_neg_val, hx_val]
        have h7x : 7 - x < 7 := by omega
        rw [Nat.mod_eq_of_lt h7x]
        split_ifs with hle
        · have h1 : z.val + (7 - x) = 7 + (z.val - x) := by omega
          have h2 : z.val - x < 7 := by omega
          rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt h2]
        · have h2 : z.val + (7 - x) < 7 := by omega
          rw [Nat.mod_eq_of_lt h2]; omega
      rw [hsub_val]
      split_ifs with hle
      · have hhi0 : reach.testBit (7 - x + z.val) = false :=
          Nat.testBit_lt_two_pow (lt_of_lt_of_le (show reach < 2 ^ 7 by omega) (Nat.pow_le_pow_right (by omega) (by omega)))
        simp [hle, hhi0]
      · simp [hle]
    have hsh0 : ((sh &&& 1) != 0) = false := by
      rw [and_one_ne_zero_iff7]
      apply Bool.eq_false_iff.mpr
      intro h0
      have h0' : sh.testBit (0 : ZMod 7).val = true := h0
      rw [hsh_bit, zero_sub, hbit] at h0'
      obtain ⟨N, hNM0, hNsum⟩ := h0'
      have hNle : (x : ZMod 7) ::ₘ N ≤ M0 + Multiset.ofList ((x :: xs).map Nat.cast) := by
        simp only [List.map_cons]
        rw [← Multiset.cons_coe, Multiset.add_cons]
        exact Multiset.cons_le_cons _ (hNM0.trans (Multiset.le_add_right _ _))
      have hNcard : N.card ≤ 6 := (Multiset.card_le_card hNM0).trans (by simp at hlen; omega)
      exact hszf ((x : ZMod 7) ::ₘ N) hNle (by simp) (by simp; omega) (by simp [hNsum])
    rw [isSzf1D7.go]
    change (if (sh &&& 1) != 0 then false else isSzf1D7.go (reach ||| sh) xs) = true
    rw [hsh0]; simp only [Bool.false_eq_true, ↓reduceIte]
    have hEq : ((x : ZMod 7) ::ₘ M0) + Multiset.ofList (xs.map Nat.cast) =
        M0 + Multiset.ofList ((x :: xs).map Nat.cast) := by
      simp only [List.map_cons]
      rw [← Multiset.cons_coe, Multiset.cons_add, Multiset.add_cons]
    refine ih (reach ||| sh) ((x : ZMod 7) ::ₘ M0) ?_ ?_ (fun y hy => hbd y (by simp [hy]))
      (hEq ▸ hszf) (by simp at hlen ⊢; omega)
    · exact Nat.or_lt_two_pow hlt (Nat.and_lt_two_pow _ (by norm_num : (127 : ℕ) < 2 ^ 7))
    · intro z
      rw [Nat.testBit_or, Bool.or_eq_true, hbit, hsh_bit, hbit]
      constructor
      · rintro (⟨N, hN, hNs⟩ | ⟨N, hN, hNs⟩)
        · exact ⟨N, hN.trans (Multiset.le_cons_self _ _), hNs⟩
        · exact ⟨(x : ZMod 7) ::ₘ N, Multiset.cons_le_cons _ hN, by simp [hNs]⟩
      · rintro ⟨N, hN, hNs⟩
        rcases (sub_cons_iff7 M0 (x : ZMod 7) N).mp hN with hNM0 | ⟨hxN, hNer⟩
        · exact Or.inl ⟨N, hNM0, hNs⟩
        · right; refine ⟨N.erase (x : ZMod 7), hNer, ?_⟩
          have h1 := Multiset.sum_cons (x : ZMod 7) (N.erase (x : ZMod 7))
          rw [Multiset.cons_erase hxN] at h1; rw [h1] at hNs; linear_combination hNs

private lemma zmod7_multiset_pat {M : Multiset (ZMod 7)} (hszf : IsSZF7 M) :
    ∃ pat ∈ pats7C M.card, M = Multiset.ofList (pat.map (Nat.cast : ℕ → ZMod 7)) := by
  have hle6 : M.card ≤ 6 := zmod7_multiset_card_le_six hszf
  let pat : List ℕ := (M.map ZMod.val).sort (· ≤ ·)
  have hpat_coe : Multiset.ofList pat = M.map ZMod.val := Multiset.sort_eq (M.map ZMod.val) (· ≤ ·)
  have hpat_len : pat.length = M.card := by
    have := congrArg Multiset.card hpat_coe; simpa using this
  have hpat_pw : pat.Pairwise (· ≤ ·) := Multiset.pairwise_sort (M.map ZMod.val) (· ≤ ·)
  have hpat_bd : ∀ x ∈ pat, 1 ≤ x ∧ x ≤ 6 := by
    intro x hx
    have hxM : x ∈ M.map ZMod.val := by rw [← hpat_coe]; exact Multiset.mem_coe.mpr hx
    rcases Multiset.mem_map.mp hxM with ⟨z, hzM, rfl⟩
    have hz0 : z ≠ 0 := fun h0 => by
      subst h0; exact hszf {0} (Multiset.singleton_le.mpr hzM) (by simp) (by simp) (by simp)
    have hzv : z.val ≠ 0 := fun h0 => hz0 (ZMod.val_injective 7 (by simpa using h0))
    have := z.val_lt; omega
  have hMeq : M = Multiset.ofList (pat.map (Nat.cast : ℕ → ZMod 7)) := by
    change M = (Multiset.ofList pat).map (Nat.cast : ℕ → ZMod 7)
    rw [hpat_coe, Multiset.map_map]
    simp [Function.comp]
  have hszf_pat : isSzf1D7 pat = true := by
    unfold isSzf1D7
    refine isSzf1D7_go_sound pat 1 0 (by norm_num) ?_ hpat_bd (by simpa [← hMeq] using hszf) (by simp [hpat_len, hle6])
    intro z
    rw [show (1 : ℕ) = 1 <<< 0 by rfl, one_shl_testBit, decide_eq_true_eq]
    constructor
    · intro h0; exact ⟨0, le_rfl, (ZMod.val_injective 7 (by simp [← h0])).symm⟩
    · rintro ⟨N, hN, hNs⟩; rw [Multiset.le_zero.mp hN] at hNs; simp [← hNs]
  have hmem_pats7 : pat ∈ pats7 M.card := by
    simp only [pats7, List.mem_filter]
    exact ⟨mem_nondec1D7 M.card 1 (by omega) pat hpat_len hpat_pw hpat_bd, hszf_pat⟩
  have htab := pats7_tables_exact
  have hEqTab : pats7 M.card = pats7C M.card := by
    have hcases : M.card = 0 ∨ M.card = 1 ∨ M.card = 2 ∨ M.card = 3 ∨ M.card = 4 ∨ M.card = 5 ∨ M.card = 6 := by omega
    rcases hcases with h | h | h | h | h | h | h <;> rw [h]
    · exact htab.1
    · exact htab.2.1
    · exact htab.2.2.1
    · exact htab.2.2.2.1
    · exact htab.2.2.2.2.1
    · exact htab.2.2.2.2.2.1
    · exact htab.2.2.2.2.2.2
  exact ⟨pat, hEqTab ▸ hmem_pats7, hMeq⟩

private lemma zmod7_card6_eq_replicate {M : Multiset (ZMod 7)} (hszf : IsSZF7 M) (h6 : M.card = 6) :
    ∃ g : ZMod 7, g ≠ 0 ∧ M = Multiset.replicate 6 g := by
  obtain ⟨pat, hpat, hMeq⟩ := zmod7_multiset_pat hszf
  rw [h6] at hpat
  simp only [pats7C, List.mem_cons, List.not_mem_nil, or_false] at hpat
  rcases hpat with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨1, by decide, by rw [hMeq]; rfl⟩
  · exact ⟨2, by decide, by rw [hMeq]; rfl⟩
  · exact ⟨3, by decide, by rw [hMeq]; rfl⟩
  · exact ⟨4, by decide, by rw [hMeq]; rfl⟩
  · exact ⟨5, by decide, by rw [hMeq]; rfl⟩
  · exact ⟨6, by decide, by rw [hMeq]; rfl⟩

private def stdDir2_7 : Fin 8 → (Fin 2 → ZMod 7)
  | 0 => ![0, 1]
  | 1 => ![1, 0]
  | 2 => ![1, 1]
  | 3 => ![1, 2]
  | 4 => ![1, 3]
  | 5 => ![1, 4]
  | 6 => ![1, 5]
  | 7 => ![1, 6]

private def dir2Idx7 (v : Fin 2 → ZMod 7) : Fin 8 :=
  if v 0 = 0 then 0
  else
    match (v 1 * (v 0)⁻¹).val with
    | 0 => 1
    | 1 => 2
    | 2 => 3
    | 3 => 4
    | 4 => 5
    | 5 => 6
    | _ => 7

private def dir2Coord7 (v : Fin 2 → ZMod 7) : ZMod 7 :=
  if v 0 = 0 then v 1 else v 0

private lemma zmod7_cases : ∀ q : ZMod 7,
    q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 6 := by decide

private lemma dir2_7_recon (v : Fin 2 → ZMod 7) :
    dir2Coord7 v • stdDir2_7 (dir2Idx7 v) = v := by
  by_cases h0 : v 0 = 0
  · funext i; fin_cases i <;> simp [dir2Coord7, dir2Idx7, stdDir2_7, h0]
  · have hmul : v 0 * (v 1 * (v 0)⁻¹) = v 1 := by
      rw [mul_comm (v 1), ← mul_assoc, mul_inv_cancel₀ h0, one_mul]
    rcases zmod7_cases (v 1 * (v 0)⁻¹) with hq | hq | hq | hq | hq | hq | hq <;>
      · have hqv := congrArg ZMod.val hq
        have hidx0 : (stdDir2_7 (dir2Idx7 v)) 0 = 1 := by
          simp only [dir2Idx7, h0, ↓reduceIte, hqv]; decide
        have hidx1 : (stdDir2_7 (dir2Idx7 v)) 1 = v 1 * (v 0)⁻¹ := by
          simp only [dir2Idx7, h0, ↓reduceIte, hqv]; rw [hq]; decide
        funext i; fin_cases i
        · simp [dir2Coord7, h0, hidx0]
        · simp [dir2Coord7, h0, hidx1, hmul]

private lemma dir2Idx7_smul (k : Fin 8) {c : ZMod 7} (hc : c ≠ 0) :
    dir2Idx7 (c • stdDir2_7 k) = k := by
  have hinv : ∀ a : ZMod 7, (c * a) * c⁻¹ = a := fun a => by
    rw [mul_comm c a, mul_assoc, mul_inv_cancel₀ hc, mul_one]
  fin_cases k
  · simp [stdDir2_7, dir2Idx7]
  · simp [stdDir2_7, dir2Idx7, hc]
  · simp only [stdDir2_7, dir2Idx7, Pi.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      smul_eq_mul, mul_one, hc, ↓reduceIte, mul_inv_cancel₀ hc]; decide
  · simp only [stdDir2_7, dir2Idx7, Pi.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      smul_eq_mul, mul_one, hc, ↓reduceIte, hinv]; decide
  · simp only [stdDir2_7, dir2Idx7, Pi.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      smul_eq_mul, mul_one, hc, ↓reduceIte, hinv]; decide
  · simp only [stdDir2_7, dir2Idx7, Pi.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      smul_eq_mul, mul_one, hc, ↓reduceIte, hinv]; decide
  · simp only [stdDir2_7, dir2Idx7, Pi.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      smul_eq_mul, mul_one, hc, ↓reduceIte, hinv]; decide
  · simp only [stdDir2_7, dir2Idx7, Pi.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      smul_eq_mul, mul_one, hc, ↓reduceIte, hinv]; decide

private lemma dir2Coord7_smul (k : Fin 8) (c : ZMod 7) :
    dir2Coord7 (c • stdDir2_7 k) = c := by
  fin_cases k <;> (by_cases hc : c = 0 <;> simp [stdDir2_7, dir2Coord7, hc])

private lemma line2D7Vecs_eq_map (d : Fin 2 → ZMod 7) (pat : List ℕ) :
    line2D7Vecs (d 0).val (d 1).val pat =
      (pat.map fun (c : ℕ) => (c : ZMod 7) • d).map (fun v => ((v 0).val, (v 1).val)) := by
  induction pat with
  | nil => rfl
  | cons c cs ih =>
    simp only [line2D7Vecs, List.map_cons] at ih ⊢
    rw [ih]
    congr 1
    simp [ZMod.val_mul, ZMod.val_natCast, Nat.mul_mod]

private def zipPlaneVecs7 (lines : List (Fin 2 → ZMod 7)) (pats : List (List ℕ)) :
    List (Fin 2 → ZMod 7) :=
  (lines.zip pats).flatMap fun ⟨d, pat⟩ => pat.map fun (c : ℕ) => (c : ZMod 7) • d

private lemma existsPlane2D7Go_complete (m2 targetLen : ℕ) :
    ∀ (lines : List (Fin 2 → ZMod 7)) (pats : List (List ℕ)) (sz : ℕ)
      (M0 : Multiset (Fin 2 → ZMod 7)) (dp : DP7),
      lines.length = pats.length →
      (∀ p ∈ pats, p.length ≤ m2 ∧ p ∈ pats7C p.length) →
      DPValid2D7 M0 dp →
      IsSZF7 (M0 + Multiset.ofList (zipPlaneVecs7 lines pats)) →
      targetLen ≤ sz + (pats.map List.length).sum →
      existsPlane2D7Go m2 targetLen sz dp (lines.map fun d => ((d 0).val, (d 1).val)) = true := by
  intro lines
  induction lines with
  | nil =>
    intro pats sz M0 dp hlen _ _ _ hsum
    cases pats with
    | nil => simp [existsPlane2D7Go] at hsum ⊢; omega
    | cons => simp at hlen
  | cons d rest ih =>
    intro pats sz M0 dp hlen hpats hval hszf hsum
    cases pats with
    | nil => simp at hlen
    | cons pat prest =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp only [List.map_cons, List.sum_cons] at hsum
      have hpat := hpats pat (by simp)
      have hprest : ∀ p ∈ prest, p.length ≤ m2 ∧ p ∈ pats7C p.length := fun p hp => hpats p (by simp [hp])
      have hrest_sum : (prest.map List.length).sum ≤ m2 * rest.length := by
        clear hsum hszf hval dp M0 d hpats pat hpat ih
        induction rest generalizing prest with
        | nil => cases prest <;> simp at hlen ⊢
        | cons _ rs ihr =>
          cases prest with
          | nil => simp at hlen
          | cons q qs =>
            simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
            have hq := hprest q (by simp)
            have hqs := ihr qs hlen (fun p hp => hprest p (by simp [hp]))
            simp only [List.map_cons, List.sum_cons, List.length_cons]
            nlinarith
      have hnot_prune : ¬ (sz + m2 * (rest.length + 1) < targetLen) := by nlinarith
      have hnot_prune_w : ¬ (sz + pat.length + m2 * rest.length < targetLen) := by omega
      have hvec_eq : zipPlaneVecs7 (d :: rest) (pat :: prest) =
          (pat.map fun (c : ℕ) => (c : ZMod 7) • d) ++ zipPlaneVecs7 rest prest := rfl
      rw [hvec_eq, ← Multiset.coe_add, ← add_assoc] at hszf
      have hle_step : M0 + Multiset.ofList (pat.map fun (c : ℕ) => (c : ZMod 7) • d) ≤
          M0 + Multiset.ofList (pat.map fun (c : ℕ) => (c : ZMod 7) • d) +
            Multiset.ofList (zipPlaneVecs7 rest prest) := Multiset.le_add_right _ _
      obtain ⟨dp1, hdp1, hval1⟩ :=
        addList2D7_sound (pat.map fun (c : ℕ) => (c : ZMod 7) • d) hval (isSZF7_of_le hle_step hszf)
      have hrec := ih prest (sz + pat.length)
        (M0 + Multiset.ofList (pat.map fun (c : ℕ) => (c : ZMod 7) • d)) dp1 hlen hprest hval1 hszf
        (by omega)
      simp only [List.map_cons, existsPlane2D7Go, List.length_map, hnot_prune, ↓reduceIte,
        List.any_eq_true]
      refine ⟨pat.length, List.mem_reverse.mpr (List.mem_range.mpr (by omega)), ?_⟩
      simp only [hnot_prune_w, ↓reduceIte, List.any_eq_true]
      refine ⟨pat, hpat.2, ?_⟩
      rw [line2D7Vecs_eq_map, hdp1]
      exact hrec

private lemma plane2D7_line_decomp (M : Multiset (Fin 2 → ZMod 7)) (hszf : IsSZF7 M) :
    ∃ (pats : Fin 8 → List ℕ),
      (∀ k : Fin 8, (pats k).length ≤ 6 ∧ pats k ∈ pats7C (pats k).length) ∧
      (∀ k : Fin 8, (pats k).length = (M.filter fun v => dir2Idx7 v = k).card) ∧
      M = ∑ k : Fin 8, Multiset.ofList ((pats k).map fun (c : ℕ) => (c : ZMod 7) • stdDir2_7 k) := by
  have hne0 : ∀ v ∈ M, v ≠ 0 := fun v hv h0 => by
    subst h0; exact hszf {0} (Multiset.singleton_le.mpr hv) (by simp) (by simp) (by simp)
  have hline : ∀ k : Fin 8,
      ∃ pat, pat.length ≤ 6 ∧ pat ∈ pats7C pat.length ∧
        pat.length = (M.filter fun v => dir2Idx7 v = k).card ∧
        (M.filter fun v => dir2Idx7 v = k) = Multiset.ofList (pat.map fun (c : ℕ) => (c : ZMod 7) • stdDir2_7 k) := by
    intro k
    let Mk := M.filter (fun v => dir2Idx7 v = k)
    let Ck := Mk.map dir2Coord7
    have hlift : Ck.map (fun c : ZMod 7 => c • stdDir2_7 k) = Mk := by
      dsimp only [Ck]; rw [Multiset.map_map]
      conv_rhs => rw [← Multiset.map_id' Mk]
      apply Multiset.map_congr rfl
      intro v hv
      have hk : dir2Idx7 v = k := (Multiset.mem_filter.mp hv).2
      simpa [hk] using dir2_7_recon v
    have hinj : Function.Injective (fun c : ZMod 7 => c • stdDir2_7 k) := by
      intro a b hab
      have := congrArg dir2Coord7 hab
      simpa [dir2Coord7_smul] using this
    let f : ZMod 7 →+ (Fin 2 → ZMod 7) :=
      { toFun := fun c => c • stdDir2_7 k
        map_zero' := zero_smul _ _
        map_add' := fun a b => add_smul a b _ }
    have hCk_szf : IsSZF7 Ck :=
      isSZF7_of_map_inj f hinj (by
        change IsSZF7 (Ck.map fun c => c • stdDir2_7 k)
        rw [hlift]; exact isSZF7_of_le (Multiset.filter_le _ M) hszf)
    obtain ⟨pat, hpat_mem, hCk_eq⟩ := zmod7_multiset_pat hCk_szf
    have hcard_le : Ck.card ≤ 6 := zmod7_multiset_card_le_six hCk_szf
    have hpat_len : pat.length = Ck.card := by
      have := congrArg Multiset.card hCk_eq; simpa using this.symm
    refine ⟨pat, by omega, hpat_len ▸ hpat_mem, by simpa [Ck] using hpat_len, ?_⟩
    change Mk = _
    rw [← hlift, hCk_eq, Multiset.map_coe, List.map_map]; rfl
  choose pats hpats_le hpats_mem hpats_len hpats_eq using hline
  refine ⟨pats, fun k => ⟨hpats_le k, hpats_mem k⟩, hpats_len, ?_⟩
  have hpart : M = ∑ k : Fin 8, M.filter (fun v => dir2Idx7 v = k) := by
    ext v; rw [Multiset.count_sum']
    rw [Finset.sum_eq_single (dir2Idx7 v)]
    · simp
    · intro k _ hk; simp [Ne.symm hk]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hpart]; exact Finset.sum_congr rfl fun k _ => hpats_eq k

private lemma sortNat_perm (l : List ℕ) : (sortNat l).Perm l := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons x xs ih =>
    have hins : ∀ a (ys : List ℕ), (insertNat a ys).Perm (a :: ys) := by
      intro a ys
      induction ys with
      | nil => exact List.Perm.refl _
      | cons y ys' ihy =>
        simp only [insertNat]
        split_ifs
        · exact List.Perm.refl _
        · exact (List.Perm.cons y ihy).trans (List.Perm.swap a y ys')
    exact (hins x (sortNat xs)).trans (List.Perm.cons x ih)

private lemma multiset_scale_orbit7 {pat : List ℕ} {w : ℕ} (hw1 : 1 ≤ w) (hw6 : w ≤ 6)
    (hpat : pat ∈ pats7C w) :
    ∃ (c : ZMod 7) (pat' : List ℕ), c ≠ 0 ∧ pat' ∈ canon7C w ∧
      (Multiset.ofList (pat.map (Nat.cast : ℕ → ZMod 7))).map (c * ·) =
        Multiset.ofList (pat'.map (Nat.cast : ℕ → ZMod 7)) := by
  have hall := pats7_scaling_orbits
  simp only [List.all_eq_true, List.any_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hall
  have hw_mem : w ∈ [1, 2, 3, 4, 5, 6] := by
    have : w = 1 ∨ w = 2 ∨ w = 3 ∨ w = 4 ∨ w = 5 ∨ w = 6 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  obtain ⟨c, hc_mem, hcan⟩ := hall w hw_mem pat hpat
  have hc_ne : (c : ZMod 7) ≠ 0 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc_mem
    rcases hc_mem with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  refine ⟨(c : ZMod 7), sortNat (pat.map fun x => (c * x) % 7), hc_ne, hcan, ?_⟩
  have hperm := sortNat_perm (pat.map fun x => (c * x) % 7)
  have hcoe : (Multiset.ofList (sortNat (pat.map fun x => (c * x) % 7))) =
      Multiset.ofList (pat.map fun x => (c * x) % 7) := Multiset.coe_eq_coe.mpr hperm
  change (Multiset.ofList (pat.map Nat.cast)).map ((c : ZMod 7) * ·) =
    (Multiset.ofList (sortNat (pat.map fun x => (c * x) % 7))).map Nat.cast
  rw [hcoe, Multiset.map_coe, Multiset.map_coe, List.map_map, List.map_map]
  congr 1; apply List.map_congr_left
  intro x _; change (c : ZMod 7) * (x : ZMod 7) = (((c * x) % 7 : ℕ) : ZMod 7)
  rw [ZMod.natCast_mod, Nat.cast_mul]

/-- Construct a `GL_2(F_7)` linear equivalence sending linearly independent `(v0, v1)` to
    `(c0 • ![0, 1], c1 • ![1, 0])`. -/
private lemma multiset_map_scale_line (T : (Fin 2 → ZMod 7) ≃ₗ[ZMod 7] (Fin 2 → ZMod 7))
    (d0 d1 : Fin 2 → ZMod 7) (c0 : ZMod 7) (hT : T d0 = c0 • d1)
    (pat pat' : List ℕ)
    (hpat : (Multiset.ofList (pat.map (Nat.cast : ℕ → ZMod 7))).map (c0 * ·) =
      Multiset.ofList (pat'.map (Nat.cast : ℕ → ZMod 7))) :
    (Multiset.ofList (pat.map fun (c : ℕ) => (c : ZMod 7) • d0)).map T =
      Multiset.ofList (pat'.map fun (c : ℕ) => (c : ZMod 7) • d1) := by
  have h1 : (Multiset.ofList (pat.map fun (c : ℕ) => (c : ZMod 7) • d0)).map T =
      ((Multiset.ofList (pat.map (Nat.cast : ℕ → ZMod 7))).map (c0 * ·)).map (· • d1) := by
    simp only [Multiset.map_coe, List.map_map]
    congr 1; apply List.map_congr_left; intro c _
    change T ((c : ZMod 7) • d0) = (c0 * (c : ZMod 7)) • d1
    rw [map_smul, hT, smul_smul, mul_comm]
  rw [h1, hpat, Multiset.map_coe, List.map_map]; rfl

private lemma dir2Idx7_eq_of_T_eq (T : (Fin 2 → ZMod 7) ≃ₗ[ZMod 7] (Fin 2 → ZMod 7))
    {u u0 : Fin 2 → ZMod 7} (hu : u ≠ 0) (hu0 : u0 ≠ 0) (hT : dir2Idx7 (T u) = dir2Idx7 (T u0)) :
    dir2Idx7 u = dir2Idx7 u0 := by
  set a1 := dir2Coord7 (T u)
  set a2 := dir2Coord7 (T u0)
  set j := dir2Idx7 (T u0)
  have hr1 : a1 • stdDir2_7 j = T u := by rw [← hT]; exact dir2_7_recon (T u)
  have hr2 : a2 • stdDir2_7 j = T u0 := dir2_7_recon (T u0)
  have ha2 : a2 ≠ 0 := fun h0 => by
    rw [h0, zero_smul] at hr2; exact hu0 (T.injective (by rw [map_zero]; exact hr2.symm))
  have hTu_eq : T u = (a1 * a2⁻¹) • T u0 := by
    have hsc1 : a1 * a2⁻¹ * a2 = a1 := by simp [mul_assoc, inv_mul_cancel₀ ha2]
    rw [← hr1, ← hr2, smul_smul, hsc1]
  have hu_eq : u = (a1 * a2⁻¹) • u0 := T.injective (by rwa [map_smul])
  have hsc : a1 * a2⁻¹ ≠ 0 := fun h0 => by rw [h0, zero_smul] at hu_eq; exact hu hu_eq
  set b0 := dir2Coord7 u0
  have hb0 : b0 ≠ 0 := fun h0 => by
    have hr := dir2_7_recon u0; change b0 • _ = u0 at hr; rw [h0, zero_smul] at hr; exact hu0 hr.symm
  set k0 := dir2Idx7 u0
  have hru0 : b0 • stdDir2_7 k0 = u0 := dir2_7_recon u0
  rw [hu_eq, ← hru0, smul_smul]; exact dir2Idx7_smul k0 (mul_ne_zero hsc hb0)

private lemma exists_gl2_send_axes {k0 k1 : Fin 8} (hne : k0 ≠ k1)
    {c0 c1 : ZMod 7} (hc0 : c0 ≠ 0) (hc1 : c1 ≠ 0) :
    ∃ T : (Fin 2 → ZMod 7) ≃ₗ[ZMod 7] (Fin 2 → ZMod 7),
      T (stdDir2_7 k0) = c0 • ![0, 1] ∧ T (stdDir2_7 k1) = c1 • ![1, 0] := by
  have hli : LinearIndependent (ZMod 7) ![stdDir2_7 k0, stdDir2_7 k1] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have h0 := congrFun hg 0
    have h1 := congrFun hg 1
    simp only [Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply] at h0 h1
    have hdet : stdDir2_7 k0 0 * stdDir2_7 k1 1 - stdDir2_7 k0 1 * stdDir2_7 k1 0 ≠ 0 := by
      revert hne; fin_cases k0 <;> fin_cases k1 <;> simp [stdDir2_7] <;> decide
    have hg0 : g 0 = 0 := by
      have hcomb : g 0 * (stdDir2_7 k0 0 * stdDir2_7 k1 1 - stdDir2_7 k0 1 * stdDir2_7 k1 0) = 0 := by
        linear_combination stdDir2_7 k1 1 * h0 - stdDir2_7 k1 0 * h1
      exact (mul_eq_zero.mp hcomb).resolve_right hdet
    have hg1 : g 1 = 0 := by
      have hcomb : g 1 * (stdDir2_7 k0 0 * stdDir2_7 k1 1 - stdDir2_7 k0 1 * stdDir2_7 k1 0) = 0 := by
        linear_combination stdDir2_7 k0 0 * h1 - stdDir2_7 k0 1 * h0
      exact (mul_eq_zero.mp hcomb).resolve_right hdet
    intro i; fin_cases i <;> assumption
  have hcard : Fintype.card (Fin 2) = Module.finrank (ZMod 7) (Fin 2 → ZMod 7) := by simp
  let b := basisOfLinearIndependentOfCardEqFinrank hli hcard
  let S : (Fin 2 → ZMod 7) ≃ₗ[ZMod 7] (Fin 2 → ZMod 7) :=
    { toFun := fun u => ![c1 * u 1, c0 * u 0]
      invFun := fun u => ![c0⁻¹ * u 1, c1⁻¹ * u 0]
      left_inv := fun u => by
        funext i; fin_cases i <;> simp [← mul_assoc, inv_mul_cancel₀ hc0, inv_mul_cancel₀ hc1]
      right_inv := fun u => by
        funext i; fin_cases i <;> simp [← mul_assoc, mul_inv_cancel₀ hc0, mul_inv_cancel₀ hc1]
      map_add' := fun u v => by funext i; fin_cases i <;> simp [mul_add]
      map_smul' := fun r u => by funext i; fin_cases i <;> simp [mul_left_comm] }
  refine ⟨b.equivFun.trans S, ?_, ?_⟩
  · have hb0 : b.equivFun (stdDir2_7 k0) = ![1, 0] := by
      have h0 : b 0 = stdDir2_7 k0 := by simp [b]
      funext i; rw [← h0, b.equivFun_self]; fin_cases i <;> decide
    simp [LinearEquiv.trans_apply, hb0, S]
  · have hb1 : b.equivFun (stdDir2_7 k1) = ![0, 1] := by
      have h1 : b 1 = stdDir2_7 k1 := by simp [b]
      funext i; rw [← h1, b.equivFun_self]; fin_cases i <;> decide
    simp [LinearEquiv.trans_apply, hb1, S]

private lemma plane2D7_card_bound_m12345 {M : Multiset (Fin 2 → ZMod 7)} (hszf : IsSZF7 M)
    {m : ℕ} (hm1 : 1 ≤ m) (hm5 : m ≤ 5)
    (hmax : ∀ k : Fin 8, (M.filter fun v => dir2Idx7 v = k).card ≤ m) :
    M.card ≤ (if m = 1 then 8 else m + 10) := by
  by_cases hm_eq1 : m = 1
  · subst hm_eq1
    have hpart : M.card = ∑ k : Fin 8, (M.filter fun v => dir2Idx7 v = k).card := by
      have h1 : M = ∑ k : Fin 8, M.filter (fun v => dir2Idx7 v = k) := by
        ext v; rw [Multiset.count_sum']
        rw [Finset.sum_eq_single (dir2Idx7 v)]
        · simp
        · intro k _ hk; simp [Ne.symm hk]
        · intro h; exact absurd (Finset.mem_univ _) h
      conv_lhs => rw [h1]
      rw [Multiset.card_sum]
    rw [hpart]; simp only [↓reduceIte]
    calc ∑ k : Fin 8, (M.filter fun v => dir2Idx7 v = k).card
        ≤ ∑ _k : Fin 8, 1 := Finset.sum_le_sum fun k _ => hmax k
      _ = 8 := by simp
  · have hm_ge2 : 2 ≤ m := by omega
    simp only [hm_eq1, ↓reduceIte]
    by_contra hgt; push Not at hgt
    -- Let m1 = actual max line weight <= m, and m2 = actual 2nd max line weight <= m1
    let wFun : Fin 8 → ℕ := fun k => (M.filter fun v => dir2Idx7 v = k).card
    have hsum_w : ∑ k : Fin 8, wFun k = M.card := by
      have h1 : M = ∑ k : Fin 8, M.filter (fun v => dir2Idx7 v = k) := by
        ext v; rw [Multiset.count_sum']
        rw [Finset.sum_eq_single (dir2Idx7 v)]
        · simp
        · intro k _ hk; simp [Ne.symm hk]
        · intro h; exact absurd (Finset.mem_univ _) h
      conv_rhs => rw [h1]
      rw [Multiset.card_sum]
    obtain ⟨k0, _, hk0_max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 8)) wFun ⟨0, Finset.mem_univ _⟩
    let s1 : Finset (Fin 8) := Finset.univ.erase k0
    have hs1_ne : s1.Nonempty := by
      have : (Finset.univ : Finset (Fin 8)).card = 8 := by simp
      have : s1.card = 7 := by simp [s1]
      exact Finset.card_pos.mp (by omega)
    obtain ⟨k1, hk1_s1, hk1_max⟩ := Finset.exists_max_image s1 wFun hs1_ne
    have hk01 : k0 ≠ k1 := (Finset.mem_erase.mp hk1_s1).1.symm
    set m1 := wFun k0
    set m2 := wFun k1
    have hm1_le : m1 ≤ m := hmax k0
    have hm2_le : m2 ≤ m1 := hk0_max k1 (Finset.mem_univ _)
    have hm1_m2_sum : m + 11 ≤ m1 + 7 * m2 := by
      have hsum_split : ∑ k : Fin 8, wFun k = wFun k0 + ∑ k ∈ s1, wFun k := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k0)]
      have hle_s1 : ∑ k ∈ s1, wFun k ≤ 7 * m2 := by
        calc ∑ k ∈ s1, wFun k ≤ ∑ _k ∈ s1, m2 := Finset.sum_le_sum fun k hk => hk1_max k hk
          _ = 7 * m2 := by simp [s1]
      omega
    have hm2_pos : 1 ≤ m2 := by omega
    have hm1_ge2 : 2 ≤ m1 := by omega
    -- Decompose M along lines, scale line k0 into canon7C m1 and line k1 into canon7C m2!
    obtain ⟨pats0, hpats0_le, hpats0_len, hM_eq⟩ := plane2D7_line_decomp M hszf
    have hp0_len : (pats0 k0).length = m1 := hpats0_len k0
    have hp1_len : (pats0 k1).length = m2 := hpats0_len k1
    obtain ⟨c0, pat0', hc0, hpat0_can, hpat0_eq⟩ :=
      multiset_scale_orbit7 (by omega) (by omega) (hp0_len ▸ (hpats0_le k0).2)
    obtain ⟨c1, pat1', hc1, hpat1_can, hpat1_eq⟩ :=
      multiset_scale_orbit7 (by omega) (by omega) (hp1_len ▸ (hpats0_le k1).2)
    obtain ⟨T, hTk0, hTk1⟩ := exists_gl2_send_axes hk01 hc0 hc1
    let M' := M.map T
    have hM'_szf : IsSZF7 M' := isSZF7_map_addEquiv T.toAddEquiv hszf
    have hM'_card : M'.card = M.card := Multiset.card_map _ _
    -- Decompose M' along lines; check line 0 = pat0', line 1 = pat1', remaining lines have weight <= m2!
    obtain ⟨pats', hpats'_le, hpats'_len, hM'_eq⟩ := plane2D7_line_decomp M' hM'_szf
    -- Map of each line k0 -> line 0, k1 -> line 1, and every other line k -> some line != 0, 1!
    have hT_k0_idx : ∀ c : ZMod 7, c ≠ 0 → dir2Idx7 (T (c • stdDir2_7 k0)) = 0 := by
      intro c hc; rw [map_smul, hTk0, smul_smul]; change dir2Idx7 ((c * c0) • stdDir2_7 0) = 0; exact dir2Idx7_smul 0 (mul_ne_zero hc hc0)
    have hT_k1_idx : ∀ c : ZMod 7, c ≠ 0 → dir2Idx7 (T (c • stdDir2_7 k1)) = 1 := by
      intro c hc; rw [map_smul, hTk1, smul_smul]; change dir2Idx7 ((c * c1) • stdDir2_7 1) = 1; exact dir2Idx7_smul 1 (mul_ne_zero hc hc1)
    have hT_other_idx : ∀ k : Fin 8, k ≠ k0 → k ≠ k1 → ∀ c : ZMod 7, c ≠ 0 →
        dir2Idx7 (T (c • stdDir2_7 k)) ≠ 0 ∧ dir2Idx7 (T (c • stdDir2_7 k)) ≠ 1 := by
      intro k hk0 hk1 c hc
      have hT_k0_inv : ∀ u, dir2Idx7 (T u) = 0 → u ≠ 0 → dir2Idx7 u = k0 := by
        intro u hu hu0
        have hr := dir2_7_recon (T u); rw [hu] at hr
        have hEq : T u = (dir2Coord7 (T u) * c0⁻¹) • T (stdDir2_7 k0) := by
          rw [hTk0, smul_smul, mul_assoc, inv_mul_cancel₀ hc0, mul_one]; exact hr.symm
        have hu_eq : u = (dir2Coord7 (T u) * c0⁻¹) • stdDir2_7 k0 :=
          T.injective (by rwa [map_smul])
        have hsc : dir2Coord7 (T u) * c0⁻¹ ≠ 0 := by
          intro h0; rw [h0, zero_smul] at hu_eq; exact hu0 hu_eq
        rw [hu_eq]; exact dir2Idx7_smul k0 hsc
      have hT_k1_inv : ∀ u, dir2Idx7 (T u) = 1 → u ≠ 0 → dir2Idx7 u = k1 := by
        intro u hu hu0
        have hr := dir2_7_recon (T u); rw [hu] at hr
        have hEq : T u = (dir2Coord7 (T u) * c1⁻¹) • T (stdDir2_7 k1) := by
          rw [hTk1, smul_smul, mul_assoc, inv_mul_cancel₀ hc1, mul_one]; exact hr.symm
        have hu_eq : u = (dir2Coord7 (T u) * c1⁻¹) • stdDir2_7 k1 :=
          T.injective (by rwa [map_smul])
        have hsc : dir2Coord7 (T u) * c1⁻¹ ≠ 0 := by
          intro h0; rw [h0, zero_smul] at hu_eq; exact hu0 hu_eq
        rw [hu_eq]; exact dir2Idx7_smul k1 hsc
      have hcu0 : c • stdDir2_7 k ≠ 0 := by
        intro h0; have := congrArg dir2Coord7 h0; rw [dir2Coord7_smul] at this; exact hc (by simpa [dir2Coord7] using this)
      exact ⟨fun h0 => hk0 ((dir2Idx7_smul k hc).symm.trans (hT_k0_inv _ h0 hcu0)),
             fun h1 => hk1 ((dir2Idx7_smul k hc).symm.trans (hT_k1_inv _ h1 hcu0))⟩
    -- Compute M' on line 0 and line 1, and upper-bound weights on lines 2..7!
    have hM'_filt : ∀ j : Fin 8, (M'.filter fun v => dir2Idx7 v = j) =
        (M.filter fun u => dir2Idx7 (T u) = j).map T := by
      intro j; rw [Multiset.filter_map]; rfl
    have hM'_line0 : M'.filter (fun v => dir2Idx7 v = 0) =
        Multiset.ofList (pat0'.map fun (c : ℕ) => (c : ZMod 7) • ![0, 1]) := by
      rw [hM'_filt 0]
      have hsub : M.filter (fun u => dir2Idx7 (T u) = 0) = M.filter (fun u => dir2Idx7 u = k0) := by
        apply Multiset.filter_congr; intro u hu
        have hu0 : u ≠ 0 := fun h0 => by
          subst h0; exact hszf {0} (Multiset.singleton_le.mpr hu) (by simp) (by simp) (by simp)
        have hcu : dir2Coord7 u ≠ 0 := fun h0 => by
          have := dir2_7_recon u; rw [h0, zero_smul] at this; exact hu0 this.symm
        constructor
        · intro hT0; by_contra hne
          by_cases h1 : dir2Idx7 u = k1
          · rw [← dir2_7_recon u, h1] at hT0
            have := hT_k1_idx (dir2Coord7 u) hcu; rw [hT0] at this; exact absurd this (by decide)
          · rw [← dir2_7_recon u] at hT0
            exact (hT_other_idx (dir2Idx7 u) hne h1 (dir2Coord7 u) hcu).1 hT0
        · intro hk; rw [← dir2_7_recon u, hk]; exact hT_k0_idx (dir2Coord7 u) hcu
      rw [hsub]
      -- Use M.filter (dir2Idx7 u = k0) = (pats0 k0).map (c • stdDir2_7 k0)
      have hMk0 : M.filter (fun u => dir2Idx7 u = k0) =
          Multiset.ofList ((pats0 k0).map fun (c : ℕ) => (c : ZMod 7) • stdDir2_7 k0) := by
        conv_lhs => rw [hM_eq]
        rw [multiset_filter_sum]
        rw [Finset.sum_eq_single k0]
        · apply Multiset.filter_eq_self.mpr; intro v hv
          rw [Multiset.mem_coe, List.mem_map] at hv; rcases hv with ⟨c, hc, rfl⟩
          have hc0' : (c : ZMod 7) ≠ 0 := by
            have := hszf {((c : ZMod 7) • stdDir2_7 k0)} (Multiset.singleton_le.mpr (by
              rw [hM_eq]; exact Multiset.mem_sum.mpr ⟨k0, Finset.mem_univ _,
                Multiset.mem_coe.mpr (List.mem_map.mpr ⟨c, hc, rfl⟩)⟩)) (by simp) (by simp)
            intro h0; exact this (by simp [h0])
          exact dir2Idx7_smul k0 hc0'
        · intro k _ hk; apply Multiset.filter_eq_nil.mpr; intro v hv
          rw [Multiset.mem_coe, List.mem_map] at hv; rcases hv with ⟨c, hc, rfl⟩
          have hc0' : (c : ZMod 7) ≠ 0 := by
            have := hszf {((c : ZMod 7) • stdDir2_7 k)} (Multiset.singleton_le.mpr (by
              rw [hM_eq]; exact Multiset.mem_sum.mpr ⟨k, Finset.mem_univ _,
                Multiset.mem_coe.mpr (List.mem_map.mpr ⟨c, hc, rfl⟩)⟩)) (by simp) (by simp)
            intro h0; exact this (by simp [h0])
          rw [dir2Idx7_smul k hc0']; exact hk
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hMk0]
      exact multiset_map_scale_line T (stdDir2_7 k0) ![0, 1] c0 hTk0 (pats0 k0) pat0' hpat0_eq
    have hM'_line1 : M'.filter (fun v => dir2Idx7 v = 1) =
        Multiset.ofList (pat1'.map fun (c : ℕ) => (c : ZMod 7) • ![1, 0]) := by
      rw [hM'_filt 1]
      have hsub : M.filter (fun u => dir2Idx7 (T u) = 1) = M.filter (fun u => dir2Idx7 u = k1) := by
        apply Multiset.filter_congr; intro u hu
        have hu0 : u ≠ 0 := fun h0 => by
          subst h0; exact hszf {0} (Multiset.singleton_le.mpr hu) (by simp) (by simp) (by simp)
        have hcu : dir2Coord7 u ≠ 0 := fun h0 => by
          have := dir2_7_recon u; rw [h0, zero_smul] at this; exact hu0 this.symm
        constructor
        · intro hT1; by_contra hne
          by_cases h0 : dir2Idx7 u = k0
          · rw [← dir2_7_recon u, h0] at hT1
            have := hT_k0_idx (dir2Coord7 u) hcu; rw [hT1] at this; exact absurd this (by decide)
          · rw [← dir2_7_recon u] at hT1
            exact (hT_other_idx (dir2Idx7 u) h0 hne (dir2Coord7 u) hcu).2 hT1
        · intro hk; rw [← dir2_7_recon u, hk]; exact hT_k1_idx (dir2Coord7 u) hcu
      rw [hsub]
      have hMk1 : M.filter (fun u => dir2Idx7 u = k1) =
          Multiset.ofList ((pats0 k1).map fun (c : ℕ) => (c : ZMod 7) • stdDir2_7 k1) := by
        conv_lhs => rw [hM_eq]
        rw [multiset_filter_sum]
        rw [Finset.sum_eq_single k1]
        · apply Multiset.filter_eq_self.mpr; intro v hv
          rw [Multiset.mem_coe, List.mem_map] at hv; rcases hv with ⟨c, hc, rfl⟩
          have hc0' : (c : ZMod 7) ≠ 0 := by
            have := hszf {((c : ZMod 7) • stdDir2_7 k1)} (Multiset.singleton_le.mpr (by
              rw [hM_eq]; exact Multiset.mem_sum.mpr ⟨k1, Finset.mem_univ _,
                Multiset.mem_coe.mpr (List.mem_map.mpr ⟨c, hc, rfl⟩)⟩)) (by simp) (by simp)
            intro h0; exact this (by simp [h0])
          exact dir2Idx7_smul k1 hc0'
        · intro k _ hk; apply Multiset.filter_eq_nil.mpr; intro v hv
          rw [Multiset.mem_coe, List.mem_map] at hv; rcases hv with ⟨c, hc, rfl⟩
          have hc0' : (c : ZMod 7) ≠ 0 := by
            have := hszf {((c : ZMod 7) • stdDir2_7 k)} (Multiset.singleton_le.mpr (by
              rw [hM_eq]; exact Multiset.mem_sum.mpr ⟨k, Finset.mem_univ _,
                Multiset.mem_coe.mpr (List.mem_map.mpr ⟨c, hc, rfl⟩)⟩)) (by simp) (by simp)
            intro h0; exact this (by simp [h0])
          rw [dir2Idx7_smul k hc0']; exact hk
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hMk1]
      exact multiset_map_scale_line T (stdDir2_7 k1) ![1, 0] c1 hTk1 (pats0 k1) pat1' hpat1_eq
    -- Every line j >= 2 in M' comes from some line k != k0 in M, so has weight <= m2!
    have hM'_rem_le : ∀ j : Fin 8, j ≠ 0 → (M'.filter fun v => dir2Idx7 v = j).card ≤ m2 := by
      intro j hj0
      rw [hM'_filt j, Multiset.card_map]
      by_cases h_empty : M.filter (fun u => dir2Idx7 (T u) = j) = 0
      · rw [h_empty]; simp
      · obtain ⟨u0, hu0⟩ := Multiset.exists_mem_of_ne_zero h_empty
        have hu0M : u0 ∈ M := (Multiset.mem_filter.mp hu0).1
        have hu0j : dir2Idx7 (T u0) = j := (Multiset.mem_filter.mp hu0).2
        have hu0_ne : u0 ≠ 0 := fun h0 => by
          subst h0; exact hszf {0} (Multiset.singleton_le.mpr hu0M) (by simp) (by simp) (by simp)
        let k := dir2Idx7 u0
        have hk_ne : k ≠ k0 := by
          intro hkk0
          have hcu : dir2Coord7 u0 ≠ 0 := fun h0 => by
            have := dir2_7_recon u0; rw [h0, zero_smul] at this; exact hu0_ne this.symm
          rw [← dir2_7_recon u0, show dir2Idx7 u0 = k0 from hkk0] at hu0j
          exact hj0 ((hT_k0_idx (dir2Coord7 u0) hcu).symm.trans hu0j).symm
        have hsub : M.filter (fun u => dir2Idx7 (T u) = j) ≤ M.filter (fun u => dir2Idx7 u = k) := by
          apply multiset_filter_le_of_imp
          intro u huM hTuj
          have hu_ne : u ≠ 0 := fun h0 => by
            subst h0; exact hszf {0} (Multiset.singleton_le.mpr huM) (by simp) (by simp) (by simp)
          exact dir2Idx7_eq_of_T_eq T hu_ne hu0_ne (hTuj.trans hu0j.symm)
        exact (Multiset.card_le_card hsub).trans (hk1_max k (Finset.mem_erase.mpr ⟨hk_ne, Finset.mem_univ _⟩))
    -- Now reconstruct M' as pat0' (line 0) + pat1' (line 1) + pats' 2..7 (lines 2..7) and trigger existsPlane2D7Canon!
    have hM'_split : M' =
        Multiset.ofList (pat0'.map fun (c : ℕ) => (c : ZMod 7) • ![0, 1]) +
        Multiset.ofList (pat1'.map fun (c : ℕ) => (c : ZMod 7) • ![1, 0]) +
        Multiset.ofList (zipPlaneVecs7 [stdDir2_7 2, stdDir2_7 3, stdDir2_7 4, stdDir2_7 5, stdDir2_7 6, stdDir2_7 7]
          [pats' 2, pats' 3, pats' 4, pats' 5, pats' 6, pats' 7]) := by
      have hpart : M' = ∑ j : Fin 8, M'.filter (fun v => dir2Idx7 v = j) := by
        ext v; rw [Multiset.count_sum']
        rw [Finset.sum_eq_single (dir2Idx7 v)]
        · simp
        · intro k _ hk; simp [Ne.symm hk]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hfj : ∀ j : Fin 8, M'.filter (fun v => dir2Idx7 v = j) =
          Multiset.ofList ((pats' j).map fun (c : ℕ) => (c : ZMod 7) • stdDir2_7 j) := by
        intro j
        conv_lhs => rw [hM'_eq]
        rw [multiset_filter_sum, Finset.sum_eq_single j]
        · apply Multiset.filter_eq_self.mpr; intro v hv
          rw [Multiset.mem_coe, List.mem_map] at hv; rcases hv with ⟨c, hc, rfl⟩
          have hc0' : (c : ZMod 7) ≠ 0 := by
            have := hM'_szf {((c : ZMod 7) • stdDir2_7 j)} (Multiset.singleton_le.mpr (by
              rw [hM'_eq]; exact Multiset.mem_sum.mpr ⟨j, Finset.mem_univ _,
                Multiset.mem_coe.mpr (List.mem_map.mpr ⟨c, hc, rfl⟩)⟩)) (by simp) (by simp)
            intro h0; exact this (by simp [h0])
          exact dir2Idx7_smul j hc0'
        · intro k _ hk; apply Multiset.filter_eq_nil.mpr; intro v hv
          rw [Multiset.mem_coe, List.mem_map] at hv; rcases hv with ⟨c, hc, rfl⟩
          have hc0' : (c : ZMod 7) ≠ 0 := by
            have := hM'_szf {((c : ZMod 7) • stdDir2_7 k)} (Multiset.singleton_le.mpr (by
              rw [hM'_eq]; exact Multiset.mem_sum.mpr ⟨k, Finset.mem_univ _,
                Multiset.mem_coe.mpr (List.mem_map.mpr ⟨c, hc, rfl⟩)⟩)) (by simp) (by simp)
            intro h0; exact this (by simp [h0])
          rw [dir2Idx7_smul k hc0']; exact hk
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hpart, Fin.sum_univ_eight, hM'_line0, hM'_line1, hfj 2, hfj 3, hfj 4, hfj 5, hfj 6, hfj 7]
      simp only [zipPlaneVecs7, List.zip_cons_cons, List.zip_nil_right, List.flatMap_cons,
        List.flatMap_nil, List.append_nil]; simp only [← Multiset.coe_add]; ac_rfl
    have hpat0'_len : pat0'.length = m1 := by
      have := congrArg Multiset.card hpat0_eq; simpa [hp0_len] using this.symm
    have hpat1'_len : pat1'.length = m2 := by
      have := congrArg Multiset.card hpat1_eq; simpa [hp1_len] using this.symm
    have hdp0_ex : ∃ dp0, addList2D7 dp7Init (line2D7Vecs 0 1 pat0') = some dp0 ∧
        DPValid2D7 (Multiset.ofList (pat0'.map fun (c : ℕ) => (c : ZMod 7) • ![0, 1])) dp0 := by
      have hle : 0 + Multiset.ofList (pat0'.map fun (c : ℕ) => (c : ZMod 7) • ![0, 1]) ≤ M' := by
        rw [hM'_split, zero_add]
        exact (Multiset.le_add_right _ _).trans (Multiset.le_add_right _ _)
      obtain ⟨dp0, hdp0, hval0⟩ := addList2D7_sound (pat0'.map fun (c : ℕ) => (c : ZMod 7) • ![0, 1])
        dpValid2D7_init (isSZF7_of_le hle hM'_szf)
      refine ⟨dp0, ?_, by simpa using hval0⟩
      have hln := line2D7Vecs_eq_map (![0, 1] : Fin 2 → ZMod 7) pat0'
      simpa using hln.symm ▸ hdp0
    obtain ⟨dp0, hdp0, hval0⟩ := hdp0_ex
    have hdp1_ex : ∃ dp1, addList2D7 dp0 (line2D7Vecs 1 0 pat1') = some dp1 ∧
        DPValid2D7 (Multiset.ofList (pat0'.map fun (c : ℕ) => (c : ZMod 7) • ![0, 1]) +
          Multiset.ofList (pat1'.map fun (c : ℕ) => (c : ZMod 7) • ![1, 0])) dp1 := by
      have hle : Multiset.ofList (pat0'.map fun (c : ℕ) => (c : ZMod 7) • ![0, 1]) +
          Multiset.ofList (pat1'.map fun (c : ℕ) => (c : ZMod 7) • ![1, 0]) ≤ M' := by
        rw [hM'_split]; exact Multiset.le_add_right _ _
      obtain ⟨dp1, hdp1, hval1⟩ := addList2D7_sound (pat1'.map fun (c : ℕ) => (c : ZMod 7) • ![1, 0])
        hval0 (isSZF7_of_le hle hM'_szf)
      refine ⟨dp1, ?_, hval1⟩
      have hln := line2D7Vecs_eq_map (![1, 0] : Fin 2 → ZMod 7) pat1'
      simpa using hln.symm ▸ hdp1
    obtain ⟨dp1, hdp1, hval1⟩ := hdp1_ex
    have hcard_split : M.card = m1 + m2 +
        ([pats' 2, pats' 3, pats' 4, pats' 5, pats' 6, pats' 7].map List.length).sum := by
      have hc := congrArg Multiset.card hM'_split
      rw [hM'_card] at hc
      simp only [zipPlaneVecs7, List.zip_cons_cons, List.zip_nil_right, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, Multiset.card_add, Multiset.coe_card, List.length_append,
        List.length_map, hpat0'_len, hpat1'_len, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil] at hc ⊢
      omega
    have hgo := existsPlane2D7Go_complete m2 (m1 + 11)
      [stdDir2_7 2, stdDir2_7 3, stdDir2_7 4, stdDir2_7 5, stdDir2_7 6, stdDir2_7 7]
      [pats' 2, pats' 3, pats' 4, pats' 5, pats' 6, pats' 7] (m1 + m2)
      (Multiset.ofList (pat0'.map fun (c : ℕ) => (c : ZMod 7) • ![0, 1]) +
        Multiset.ofList (pat1'.map fun (c : ℕ) => (c : ZMod 7) • ![1, 0])) dp1
      rfl
      (by
        intro p hp
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨(hpats'_len 2).symm ▸ hM'_rem_le 2 (by decide), (hpats'_le 2).2⟩
        · exact ⟨(hpats'_len 3).symm ▸ hM'_rem_le 3 (by decide), (hpats'_le 3).2⟩
        · exact ⟨(hpats'_len 4).symm ▸ hM'_rem_le 4 (by decide), (hpats'_le 4).2⟩
        · exact ⟨(hpats'_len 5).symm ▸ hM'_rem_le 5 (by decide), (hpats'_le 5).2⟩
        · exact ⟨(hpats'_len 6).symm ▸ hM'_rem_le 6 (by decide), (hpats'_le 6).2⟩
        · exact ⟨(hpats'_len 7).symm ▸ hM'_rem_le 7 (by decide), (hpats'_le 7).2⟩)
      hval1 (hM'_split ▸ hM'_szf) (by omega)
    have hcan_true : existsPlane2D7Canon m1 (m1 + 11) = true := by
      unfold existsPlane2D7Canon
      rw [List.any_eq_true]
      refine ⟨pat0', hpat0_can, ?_⟩
      rw [hdp0]
      simp only [List.any_eq_true]
      refine ⟨m2 - 1, List.mem_reverse.mpr (List.mem_range.mpr (by omega)), ?_⟩
      have hm2_eq : m2 - 1 + 1 = m2 := by omega
      simp only [hm2_eq, show ¬ (m1 + 7 * m2 < m1 + 11) by omega, ↓reduceIte, List.any_eq_true]
      refine ⟨pat1', hpat1_can, ?_⟩
      rw [hdp1]
      exact hgo
    have hm1_cases : m1 = 2 ∨ m1 = 3 ∨ m1 = 4 ∨ m1 = 5 := by omega
    rcases hm1_cases with h | h | h | h
    · rw [h] at hcan_true; exact absurd hcan_true (by rw [f7_2_le_12]; decide)
    · rw [h] at hcan_true; exact absurd hcan_true (by rw [f7_3_le_13]; decide)
    · rw [h] at hcan_true; exact absurd hcan_true (by rw [f7_4_le_14]; decide)
    · rw [h] at hcan_true; exact absurd hcan_true (by rw [f7_5_le_15]; decide)

private lemma plane2D7_card_le_18 {M : Multiset (Fin 2 → ZMod 7)} (hszf : IsSZF7 M) :
    M.card ≤ 18 := by
  by_contra hgt; push Not at hgt
  obtain ⟨l, hllen, hLM⟩ := multiset_take_card (show 19 ≤ M.card by omega)
  let S : Fin 19 → Fin 2 → ZMod 7 := fun i => l.get ⟨i.val, by omega⟩
  obtain ⟨I, hIne, hIlen, hIsum⟩ := hasBoundedZeroSum_sq_reiher 7 S
  let N : Multiset (Fin 2 → ZMod 7) := I.val.map S
  have hNle : N ≤ (l : Multiset (Fin 2 → ZMod 7)) := by
    have h1 : (Finset.univ : Finset (Fin 19)).val.map S = (l : Multiset (Fin 2 → ZMod 7)) := by
      have huniv : (Finset.univ : Finset (Fin 19)).val = Multiset.ofList (List.finRange 19) := rfl
      rw [huniv, Multiset.map_coe]
      congr 1
      apply List.ext_getElem (by simp [hllen])
      intro i hi1 hi2; simp [S]
    rw [← h1]
    exact Multiset.map_le_map (Finset.val_le_iff.mpr (Finset.subset_univ I))
  exact hszf N (hNle.trans hLM) (by simpa [N] using hIne)
    (by simp [N]; omega) (by simpa [N] using hIsum)

private lemma existsW12NonSingleGo_complete :
    ∀ (lines : List (Fin 2 → ZMod 7)) (pats : List (List ℕ)) (curW maxLineW : ℕ)
      (M0 : Multiset (Fin 2 → ZMod 7)) (dp : DP7),
      lines.length = pats.length →
      (∀ p ∈ pats, p.length ≤ 5 ∧ p ∈ pats7C p.length) →
      DPValid2D7 M0 dp →
      IsSZF7 (M0 + Multiset.ofList (zipPlaneVecs7 lines pats)) →
      curW + (pats.map List.length).sum = 6 →
      maxLineW < 6 →
      existsW12NonSingleGo curW maxLineW dp (lines.map fun d => ((d 0).val, (d 1).val)) = true := by
  intro lines
  induction lines with
  | nil =>
    intro pats curW maxLineW M0 dp hlen _ _ _ hsum hmax
    cases pats with
    | nil => simp [existsW12NonSingleGo] at hsum ⊢; omega
    | cons => simp at hlen
  | cons d rest ih =>
    intro pats curW maxLineW M0 dp hlen hpats hval hszf hsum hmax
    cases pats with
    | nil => simp at hlen
    | cons pat prest =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp only [List.map_cons, List.sum_cons] at hsum
      have hpat := hpats pat (by simp)
      have hprest : ∀ p ∈ prest, p.length ≤ 5 ∧ p ∈ pats7C p.length := fun p hp => hpats p (by simp [hp])
      have hnot_p1 : ¬ (curW + 6 * (rest.length + 1) < 6) := by
        have : (prest.map List.length).sum ≤ 6 * rest.length := by
          clear hsum hszf hval dp M0 d hpats pat hpat ih hmax
          induction rest generalizing prest with
          | nil => cases prest <;> simp at hlen ⊢
          | cons _ rs ihr =>
            cases prest with
            | nil => simp at hlen
            | cons q qs =>
              simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
              have hq := hprest q (by simp)
              have hqs := ihr qs hlen (fun p hp => hprest p (by simp [hp]))
              simp only [List.map_cons, List.sum_cons, List.length_cons]; omega
        omega
      simp only [List.map_cons, existsW12NonSingleGo, List.length_map, hnot_p1, ↓reduceIte]
      by_cases hcur6 : curW = 6
      · simp [hcur6, hmax]
      · simp only [beq_iff_eq, hcur6, ↓reduceIte, List.any_eq_true]
        have hnot_pw : ¬ (curW + pat.length + 6 * rest.length < 6) := by
          have : (prest.map List.length).sum ≤ 6 * rest.length := by
            clear hsum hszf hval dp M0 d hpats pat hpat ih hmax hcur6 hnot_p1
            induction rest generalizing prest with
            | nil => cases prest <;> simp at hlen ⊢
            | cons _ rs ihr =>
              cases prest with
              | nil => simp at hlen
              | cons q qs =>
                simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
                have hq := hprest q (by simp)
                have hqs := ihr qs hlen (fun p hp => hprest p (by simp [hp]))
                simp only [List.map_cons, List.sum_cons, List.length_cons]; omega
          omega
        refine ⟨pat.length, List.mem_reverse.mpr (List.mem_range.mpr (by omega)), ?_⟩
        simp only [hnot_pw, ↓reduceIte, List.any_eq_true]
        have hvec_eq : zipPlaneVecs7 (d :: rest) (pat :: prest) =
            (pat.map fun (c : ℕ) => (c : ZMod 7) • d) ++ zipPlaneVecs7 rest prest := rfl
        rw [hvec_eq, ← Multiset.coe_add, ← add_assoc] at hszf
        have hle_step : M0 + Multiset.ofList (pat.map fun (c : ℕ) => (c : ZMod 7) • d) ≤
            M0 + Multiset.ofList (pat.map fun (c : ℕ) => (c : ZMod 7) • d) +
              Multiset.ofList (zipPlaneVecs7 rest prest) := Multiset.le_add_right _ _
        obtain ⟨dp1, hdp1, hval1⟩ :=
          addList2D7_sound (pat.map fun (c : ℕ) => (c : ZMod 7) • d) hval (isSZF7_of_le hle_step hszf)
        refine ⟨pat, hpat.2, ?_⟩
        rw [line2D7Vecs_eq_map, hdp1]
        exact ih prest (curW + pat.length) (max maxLineW pat.length) _ dp1 hlen hprest hval1 hszf
          (by omega) (by omega)

/-- **2D Multiplicity-6 Structure Lemma alongside `(0, 1)^6`**:
If `M` is short-zero-free in `F_7^2` and contains `replicate 6 ![0, 1]`, let `M_off` be its terms
off line `0` (`v 0 ≠ 0`). Then:
1. `M_off.card ≤ 12`;
2. If `M_off.card = 11`, `M_off` contains `replicate 6 v₁` for some `v₁` with `v₁ 0 ≠ 0`;
3. If `M_off.card = 12`, `M_off` contains `replicate 6 v₁` and `replicate 6 v₂` with `dir2Idx7 v₁ ≠ dir2Idx7 v₂` and both `≠ 0`. -/
private lemma plane2D7_mult6_struct {M : Multiset (Fin 2 → ZMod 7)} (hszf : IsSZF7 M)
    (h06 : Multiset.replicate 6 (![0, 1] : Fin 2 → ZMod 7) ≤ M) :
    let Moff := M.filter (fun v => dir2Idx7 v ≠ 0)
    Moff.card ≤ 12 ∧
    (Moff.card = 11 → ∃ v₁ : Fin 2 → ZMod 7, dir2Idx7 v₁ ≠ 0 ∧ Multiset.replicate 6 v₁ ≤ Moff) ∧
    (Moff.card = 12 → ∃ v₁ v₂ : Fin 2 → ZMod 7,
      dir2Idx7 v₁ ≠ 0 ∧ dir2Idx7 v₂ ≠ 0 ∧ dir2Idx7 v₁ ≠ dir2Idx7 v₂ ∧
      Multiset.replicate 6 v₁ ≤ Moff ∧ Multiset.replicate 6 v₂ ≤ Moff) := by
  intro Moff
  obtain ⟨pats, hpats_le, hpats_len, hMeq⟩ := plane2D7_line_decomp M hszf
  have hline0_ge : 6 ≤ (M.filter fun v => dir2Idx7 v = 0).card := by
    have hsub : Multiset.replicate 6 (![0, 1] : Fin 2 → ZMod 7) ≤ M.filter (fun v => dir2Idx7 v = 0) := by
      have h1 := Multiset.filter_le_filter (fun v => dir2Idx7 v = 0) h06
      have h2 : (Multiset.replicate 6 (![0, 1] : Fin 2 → ZMod 7)).filter (fun v => dir2Idx7 v = 0) =
          Multiset.replicate 6 ![0, 1] := by
        apply Multiset.filter_eq_self.mpr; intro v hv
        rw [Multiset.eq_of_mem_replicate hv]; simp [dir2Idx7]
      rwa [h2] at h1
    exact (by simpa using Multiset.card_le_card hsub)
  have hline0_eq : (M.filter fun v => dir2Idx7 v = 0) = Multiset.replicate 6 ![0, 1] := by
    have hle := (hpats_len 0).symm ▸ (hpats_le 0).1
    have hsub : Multiset.replicate 6 (![0, 1] : Fin 2 → ZMod 7) ≤ M.filter (fun v => dir2Idx7 v = 0) := by
      have h1 := Multiset.filter_le_filter (fun v => dir2Idx7 v = 0) h06
      have h2 : (Multiset.replicate 6 (![0, 1] : Fin 2 → ZMod 7)).filter (fun v => dir2Idx7 v = 0) =
          Multiset.replicate 6 ![0, 1] := by
        apply Multiset.filter_eq_self.mpr; intro v hv
        rw [Multiset.eq_of_mem_replicate hv]; simp [dir2Idx7]
      rwa [h2] at h1
    exact (Multiset.eq_of_le_of_card_le hsub (by simp; omega)).symm
  have hM_split0 : M = Multiset.replicate 6 ![0, 1] + Moff := by
    have h1 := Multiset.filter_add_not (fun v => dir2Idx7 v = 0) M
    rw [hline0_eq] at h1; exact h1.symm
  have hMoff_card : Moff.card + 6 = M.card := by
    have := congrArg Multiset.card hM_split0; simp only [Multiset.card_add, Multiset.card_replicate] at this; omega
  have hMoff_le12 : Moff.card ≤ 12 := by have h18 := plane2D7_card_le_18 hszf; omega
  -- Helper: if Moff.card >= 11, some off-axis line has weight 6!
  have hex_off6 : Moff.card ≥ 11 → ∃ k1 : Fin 8, k1 ≠ 0 ∧ (M.filter fun v => dir2Idx7 v = k1).card = 6 := by
    intro hge11
    by_contra hno6; push Not at hno6
    let s1 : Finset (Fin 8) := Finset.univ.erase 0
    have hs1_ne : s1.Nonempty := ⟨1, by simp [s1]⟩
    let wFun : Fin 8 → ℕ := fun k => (M.filter fun v => dir2Idx7 v = k).card
    obtain ⟨k1, hk1_s1, hk1_max⟩ := Finset.exists_max_image s1 wFun hs1_ne
    have hk1_ne0 : k1 ≠ 0 := (Finset.mem_erase.mp hk1_s1).1
    set m1 := wFun k1
    have hm1_le5 : m1 ≤ 5 := by
      have hle6 := (hpats_len k1).symm ▸ (hpats_le k1).1
      have hne6 := hno6 k1 hk1_ne0; dsimp only [m1, wFun]; omega
    have hsum_off : ∑ k ∈ s1, wFun k = Moff.card := by
      have hpart : M = ∑ k : Fin 8, M.filter (fun v => dir2Idx7 v = k) := by
        ext v; rw [Multiset.count_sum']
        rw [Finset.sum_eq_single (dir2Idx7 v)]
        · simp
        · intro k _ hk; simp [Ne.symm hk]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hmc : M.card = wFun 0 + ∑ k ∈ s1, wFun k := by
        conv_lhs => rw [hpart, Multiset.card_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin 8))]
      have hw0 : wFun 0 = 6 := by simp [wFun, hline0_eq]
      omega
    have hm1_ge2 : 2 ≤ m1 := by
      have hle : ∑ k ∈ s1, wFun k ≤ 7 * m1 := by
        calc ∑ k ∈ s1, wFun k ≤ ∑ _k ∈ s1, m1 := Finset.sum_le_sum fun k hk => hk1_max k hk
          _ = 7 * m1 := by simp [s1]
      omega
    have hp1_len : (pats k1).length = m1 := hpats_len k1
    obtain ⟨c1, pat1', hc1, hpat1_can, hpat1_eq⟩ :=
      multiset_scale_orbit7 (by omega) (by omega) (hp1_len ▸ (hpats_le k1).2)
    obtain ⟨T, hT0, hTk1⟩ := exists_gl2_send_axes hk1_ne0.symm (by decide : (1 : ZMod 7) ≠ 0) hc1
    have hT0' : T ![0, 1] = ![0, 1] := by simpa [stdDir2_7] using hT0
    let M' := M.map T
    have hM'_szf : IsSZF7 M' := isSZF7_map_addEquiv T.toAddEquiv hszf
    obtain ⟨pats', hpats'_le, hpats'_len, hM'_eq⟩ := plane2D7_line_decomp M' hM'_szf
    have hM'_filt : ∀ j : Fin 8, (M'.filter fun v => dir2Idx7 v = j) =
        (M.filter fun u => dir2Idx7 (T u) = j).map T := fun j => by rw [Multiset.filter_map]; rfl
    have hT_0_idx : ∀ c : ZMod 7, c ≠ 0 → dir2Idx7 (T (c • stdDir2_7 0)) = 0 := by
      intro c hc; rw [map_smul, hT0, one_smul]; change dir2Idx7 (c • stdDir2_7 0) = 0; exact dir2Idx7_smul 0 hc
    have hT_k1_idx : ∀ c : ZMod 7, c ≠ 0 → dir2Idx7 (T (c • stdDir2_7 k1)) = 1 := by
      intro c hc; rw [map_smul, hTk1, smul_smul]; change dir2Idx7 ((c * c1) • stdDir2_7 1) = 1; exact dir2Idx7_smul 1 (mul_ne_zero hc hc1)
    have hM'_line0 : M'.filter (fun v => dir2Idx7 v = 0) = Multiset.replicate 6 ![0, 1] := by
      rw [hM'_filt 0]
      have hsub : M.filter (fun u => dir2Idx7 (T u) = 0) = M.filter (fun u => dir2Idx7 u = 0) := by
        apply Multiset.filter_congr; intro u hu
        have hu0 : u ≠ 0 := fun h0 => by
          subst h0; exact hszf {0} (Multiset.singleton_le.mpr hu) (by simp) (by simp) (by simp)
        have hcu : dir2Coord7 u ≠ 0 := fun h0 => by
          have := dir2_7_recon u; rw [h0, zero_smul] at this; exact hu0 this.symm
        constructor
        · intro hT0u
          have hr := dir2_7_recon (T u); rw [hT0u] at hr
          have hEq : T u = dir2Coord7 (T u) • T (stdDir2_7 0) := by
            rw [hT0, one_smul]; exact hr.symm
          have hu_eq : u = dir2Coord7 (T u) • stdDir2_7 0 := T.injective (by rwa [map_smul])
          have hsc : dir2Coord7 (T u) ≠ 0 := fun h0 => by rw [h0, zero_smul] at hu_eq; exact hu0 hu_eq
          rw [hu_eq]; exact dir2Idx7_smul 0 hsc
        · intro hk; rw [← dir2_7_recon u, hk]; exact hT_0_idx (dir2Coord7 u) hcu
      rw [hsub, hline0_eq, Multiset.map_replicate, hT0']
    have hM'_line1 : M'.filter (fun v => dir2Idx7 v = 1) =
        Multiset.ofList (pat1'.map fun (c : ℕ) => (c : ZMod 7) • ![1, 0]) := by
      rw [hM'_filt 1]
      have hsub : M.filter (fun u => dir2Idx7 (T u) = 1) = M.filter (fun u => dir2Idx7 u = k1) := by
        apply Multiset.filter_congr; intro u hu
        have hu0 : u ≠ 0 := fun h0 => by
          subst h0; exact hszf {0} (Multiset.singleton_le.mpr hu) (by simp) (by simp) (by simp)
        have hcu : dir2Coord7 u ≠ 0 := fun h0 => by
          have := dir2_7_recon u; rw [h0, zero_smul] at this; exact hu0 this.symm
        constructor
        · intro hT1u
          have hr := dir2_7_recon (T u); rw [hT1u] at hr
          have hEq : T u = (dir2Coord7 (T u) * c1⁻¹) • T (stdDir2_7 k1) := by
            rw [hTk1, smul_smul, mul_assoc, inv_mul_cancel₀ hc1, mul_one]; exact hr.symm
          have hu_eq : u = (dir2Coord7 (T u) * c1⁻¹) • stdDir2_7 k1 := T.injective (by rwa [map_smul])
          have hsc : dir2Coord7 (T u) * c1⁻¹ ≠ 0 := fun h0 => by rw [h0, zero_smul] at hu_eq; exact hu0 hu_eq
          rw [hu_eq]; exact dir2Idx7_smul k1 hsc
        · intro hk; rw [← dir2_7_recon u, hk]; exact hT_k1_idx (dir2Coord7 u) hcu
      rw [hsub]
      have hMk1 : M.filter (fun u => dir2Idx7 u = k1) =
          Multiset.ofList ((pats k1).map fun (c : ℕ) => (c : ZMod 7) • stdDir2_7 k1) := by
        conv_lhs => rw [hMeq]
        rw [multiset_filter_sum, Finset.sum_eq_single k1]
        · apply Multiset.filter_eq_self.mpr; intro v hv
          rw [Multiset.mem_coe, List.mem_map] at hv; rcases hv with ⟨c, hc, rfl⟩
          have hc0' : (c : ZMod 7) ≠ 0 := by
            have := hszf {((c : ZMod 7) • stdDir2_7 k1)} (Multiset.singleton_le.mpr (by
              rw [hMeq]; exact Multiset.mem_sum.mpr ⟨k1, Finset.mem_univ _,
                Multiset.mem_coe.mpr (List.mem_map.mpr ⟨c, hc, rfl⟩)⟩)) (by simp) (by simp)
            intro h0; exact this (by simp [h0])
          exact dir2Idx7_smul k1 hc0'
        · intro k _ hk; apply Multiset.filter_eq_nil.mpr; intro v hv
          rw [Multiset.mem_coe, List.mem_map] at hv; rcases hv with ⟨c, hc, rfl⟩
          have hc0' : (c : ZMod 7) ≠ 0 := by
            have := hszf {((c : ZMod 7) • stdDir2_7 k)} (Multiset.singleton_le.mpr (by
              rw [hMeq]; exact Multiset.mem_sum.mpr ⟨k, Finset.mem_univ _,
                Multiset.mem_coe.mpr (List.mem_map.mpr ⟨c, hc, rfl⟩)⟩)) (by simp) (by simp)
            intro h0; exact this (by simp [h0])
          rw [dir2Idx7_smul k hc0']; exact hk
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hMk1]
      exact multiset_map_scale_line T (stdDir2_7 k1) ![1, 0] c1 hTk1 (pats k1) pat1' hpat1_eq
    have hM'_rem_le : ∀ j : Fin 8, j ≠ 0 → (M'.filter fun v => dir2Idx7 v = j).card ≤ m1 := by
      intro j hj0; rw [hM'_filt j, Multiset.card_map]
      by_cases h_empty : M.filter (fun u => dir2Idx7 (T u) = j) = 0
      · rw [h_empty]; simp
      · obtain ⟨u0, hu0⟩ := Multiset.exists_mem_of_ne_zero h_empty
        have hu0M : u0 ∈ M := (Multiset.mem_filter.mp hu0).1
        have hu0j : dir2Idx7 (T u0) = j := (Multiset.mem_filter.mp hu0).2
        have hu0_ne : u0 ≠ 0 := fun h0 => by
          subst h0; exact hszf {0} (Multiset.singleton_le.mpr hu0M) (by simp) (by simp) (by simp)
        let k := dir2Idx7 u0
        have hk_ne : k ≠ 0 := by
          intro hk0
          have hcu : dir2Coord7 u0 ≠ 0 := fun h0 => by
            have := dir2_7_recon u0; rw [h0, zero_smul] at this; exact hu0_ne this.symm
          rw [← dir2_7_recon u0, show dir2Idx7 u0 = 0 from hk0] at hu0j
          exact hj0 ((hT_0_idx (dir2Coord7 u0) hcu).symm.trans hu0j).symm
        have hsub : M.filter (fun u => dir2Idx7 (T u) = j) ≤ M.filter (fun u => dir2Idx7 u = k) := by
          apply multiset_filter_le_of_imp; intro u huM hTuj
          have hu_ne : u ≠ 0 := fun h0 => by
            subst h0; exact hszf {0} (Multiset.singleton_le.mpr huM) (by simp) (by simp) (by simp)
          exact dir2Idx7_eq_of_T_eq T hu_ne hu0_ne (hTuj.trans hu0j.symm)
        exact (Multiset.card_le_card hsub).trans (hk1_max k (Finset.mem_erase.mpr ⟨hk_ne, Finset.mem_univ _⟩))
    have hM'_split : M' =
        Multiset.ofList (([1, 1, 1, 1, 1, 1] : List ℕ).map fun (c : ℕ) => (c : ZMod 7) • ![0, 1]) +
        Multiset.ofList (pat1'.map fun (c : ℕ) => (c : ZMod 7) • ![1, 0]) +
        Multiset.ofList (zipPlaneVecs7 [stdDir2_7 2, stdDir2_7 3, stdDir2_7 4, stdDir2_7 5, stdDir2_7 6, stdDir2_7 7]
          [pats' 2, pats' 3, pats' 4, pats' 5, pats' 6, pats' 7]) := by
      have hpart : M' = ∑ j : Fin 8, M'.filter (fun v => dir2Idx7 v = j) := by
        ext v; rw [Multiset.count_sum']
        rw [Finset.sum_eq_single (dir2Idx7 v)]
        · simp
        · intro k _ hk; simp [Ne.symm hk]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hfj : ∀ j : Fin 8, M'.filter (fun v => dir2Idx7 v = j) =
          Multiset.ofList ((pats' j).map fun (c : ℕ) => (c : ZMod 7) • stdDir2_7 j) := by
        intro j; conv_lhs => rw [hM'_eq]
        rw [multiset_filter_sum, Finset.sum_eq_single j]
        · apply Multiset.filter_eq_self.mpr; intro v hv
          rw [Multiset.mem_coe, List.mem_map] at hv; rcases hv with ⟨c, hc, rfl⟩
          have hc0' : (c : ZMod 7) ≠ 0 := by
            have := hM'_szf {((c : ZMod 7) • stdDir2_7 j)} (Multiset.singleton_le.mpr (by
              rw [hM'_eq]; exact Multiset.mem_sum.mpr ⟨j, Finset.mem_univ _,
                Multiset.mem_coe.mpr (List.mem_map.mpr ⟨c, hc, rfl⟩)⟩)) (by simp) (by simp)
            intro h0; exact this (by simp [h0])
          exact dir2Idx7_smul j hc0'
        · intro k _ hk; apply Multiset.filter_eq_nil.mpr; intro v hv
          rw [Multiset.mem_coe, List.mem_map] at hv; rcases hv with ⟨c, hc, rfl⟩
          have hc0' : (c : ZMod 7) ≠ 0 := by
            have := hM'_szf {((c : ZMod 7) • stdDir2_7 k)} (Multiset.singleton_le.mpr (by
              rw [hM'_eq]; exact Multiset.mem_sum.mpr ⟨k, Finset.mem_univ _,
                Multiset.mem_coe.mpr (List.mem_map.mpr ⟨c, hc, rfl⟩)⟩)) (by simp) (by simp)
            intro h0; exact this (by simp [h0])
          rw [dir2Idx7_smul k hc0']; exact hk
        · intro h; exact absurd (Finset.mem_univ _) h
      have hrep6 : Multiset.replicate 6 (![0, 1] : Fin 2 → ZMod 7) =
          Multiset.ofList (([1, 1, 1, 1, 1, 1] : List ℕ).map fun (c : ℕ) => (c : ZMod 7) • ![0, 1]) := by
        simp [Multiset.replicate_succ, ← Multiset.cons_coe]
      rw [hpart, Fin.sum_univ_eight, hM'_line0, hrep6, hM'_line1, hfj 2, hfj 3, hfj 4, hfj 5, hfj 6, hfj 7]
      simp only [zipPlaneVecs7, List.zip_cons_cons, List.zip_nil_right, List.flatMap_cons,
        List.flatMap_nil, List.append_nil]; simp only [← Multiset.coe_add]; ac_rfl
    have hpat1'_len : pat1'.length = m1 := by
      have := congrArg Multiset.card hpat1_eq; simpa [hp1_len] using this.symm
    have hcard_split : M.card = 6 + m1 +
        ([pats' 2, pats' 3, pats' 4, pats' 5, pats' 6, pats' 7].map List.length).sum := by
      have hc := congrArg Multiset.card hM'_split
      rw [Multiset.card_map] at hc
      simp only [zipPlaneVecs7, List.zip_cons_cons, List.zip_nil_right, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, Multiset.card_add, Multiset.coe_card, List.length_append,
        List.length_map, hpat1'_len, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        List.length_cons, List.length_nil] at hc ⊢
      omega
    obtain ⟨dp0, hdp0, hval0⟩ : ∃ dp0, addList2D7 dp7Init (line2D7Vecs 0 1 [1, 1, 1, 1, 1, 1]) = some dp0 ∧
        DPValid2D7 (Multiset.ofList (([1, 1, 1, 1, 1, 1] : List ℕ).map fun (c : ℕ) => (c : ZMod 7) • ![0, 1])) dp0 := by
      have hle : 0 + Multiset.ofList (([1, 1, 1, 1, 1, 1] : List ℕ).map fun (c : ℕ) => (c : ZMod 7) • ![0, 1]) ≤ M' := by
        rw [hM'_split, zero_add]; exact (Multiset.le_add_right _ _).trans (Multiset.le_add_right _ _)
      obtain ⟨dp0, hdp0, hval0⟩ := addList2D7_sound _ dpValid2D7_init (isSZF7_of_le hle hM'_szf)
      refine ⟨dp0, ?_, by simpa using hval0⟩
      have hln := line2D7Vecs_eq_map (![0, 1] : Fin 2 → ZMod 7) [1, 1, 1, 1, 1, 1]
      simpa using hln.symm ▸ hdp0
    obtain ⟨dp1, hdp1, hval1⟩ : ∃ dp1, addList2D7 dp0 (line2D7Vecs 1 0 pat1') = some dp1 ∧
        DPValid2D7 (Multiset.ofList (([1, 1, 1, 1, 1, 1] : List ℕ).map fun (c : ℕ) => (c : ZMod 7) • ![0, 1]) +
          Multiset.ofList (pat1'.map fun (c : ℕ) => (c : ZMod 7) • ![1, 0])) dp1 := by
      have hle : Multiset.ofList (([1, 1, 1, 1, 1, 1] : List ℕ).map fun (c : ℕ) => (c : ZMod 7) • ![0, 1]) +
          Multiset.ofList (pat1'.map fun (c : ℕ) => (c : ZMod 7) • ![1, 0]) ≤ M' := by
        rw [hM'_split]; exact Multiset.le_add_right _ _
      obtain ⟨dp1, hdp1, hval1⟩ := addList2D7_sound _ hval0 (isSZF7_of_le hle hM'_szf)
      refine ⟨dp1, ?_, hval1⟩
      have hln := line2D7Vecs_eq_map (![1, 0] : Fin 2 → ZMod 7) pat1'
      simpa using hln.symm ▸ hdp1
    have hgo := existsPlane2D7Go_complete m1 11
      [stdDir2_7 2, stdDir2_7 3, stdDir2_7 4, stdDir2_7 5, stdDir2_7 6, stdDir2_7 7]
      [pats' 2, pats' 3, pats' 4, pats' 5, pats' 6, pats' 7] m1 _ dp1 rfl
      (by
        intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨(hpats'_len 2).symm ▸ hM'_rem_le 2 (by decide), (hpats'_le 2).2⟩
        · exact ⟨(hpats'_len 3).symm ▸ hM'_rem_le 3 (by decide), (hpats'_le 3).2⟩
        · exact ⟨(hpats'_len 4).symm ▸ hM'_rem_le 4 (by decide), (hpats'_le 4).2⟩
        · exact ⟨(hpats'_len 5).symm ▸ hM'_rem_le 5 (by decide), (hpats'_le 5).2⟩
        · exact ⟨(hpats'_len 6).symm ▸ hM'_rem_le 6 (by decide), (hpats'_le 6).2⟩
        · exact ⟨(hpats'_len 7).symm ▸ hM'_rem_le 7 (by decide), (hpats'_le 7).2⟩)
      hval1 (hM'_split ▸ hM'_szf) (by omega)
    have hno6_true : existsNo6Target11 = true := by
      unfold existsNo6Target11
      rw [hdp0]
      simp only [List.any_eq_true]
      refine ⟨m1, ?_, pat1', hpat1_can, ?_⟩
      · have : m1 = 2 ∨ m1 = 3 ∨ m1 = 4 ∨ m1 = 5 := by omega
        rcases this with h | h | h | h <;> simp [h]
      · rw [hdp1]; exact hgo
    exact absurd hno6_true (by rw [lemma_2D7_no6_le_10]; decide)
  -- Helper: a line k != 0 of weight 6 gives replicate 6 v <= Moff with dir2Idx7 v = k!
  have line6_to_rep : ∀ k : Fin 8, k ≠ 0 → (M.filter fun v => dir2Idx7 v = k).card = 6 →
      ∃ v : Fin 2 → ZMod 7, dir2Idx7 v = k ∧ Multiset.replicate 6 v ≤ Moff := by
    intro k hk0 hk6
    let Mk := M.filter (fun v => dir2Idx7 v = k)
    let Ck := Mk.map dir2Coord7
    have hlift : Ck.map (fun c : ZMod 7 => c • stdDir2_7 k) = Mk := by
      dsimp only [Ck]; rw [Multiset.map_map]
      conv_rhs => rw [← Multiset.map_id' Mk]
      apply Multiset.map_congr rfl; intro v hv
      simpa [(Multiset.mem_filter.mp hv).2] using dir2_7_recon v
    have hinj : Function.Injective (fun c : ZMod 7 => c • stdDir2_7 k) := fun a b hab => by
      have := congrArg dir2Coord7 hab; simpa [dir2Coord7_smul] using this
    let f : ZMod 7 →+ (Fin 2 → ZMod 7) :=
      { toFun := fun c => c • stdDir2_7 k, map_zero' := zero_smul _ _, map_add' := fun a b => add_smul a b _ }
    have hCk_szf : IsSZF7 Ck :=
      isSZF7_of_map_inj f hinj (by change IsSZF7 (Ck.map fun c => c • stdDir2_7 k); rw [hlift]; exact isSZF7_of_le (Multiset.filter_le _ M) hszf)
    obtain ⟨g, hg0, hCk_eq⟩ := zmod7_card6_eq_replicate hCk_szf (by simpa [Ck] using hk6)
    refine ⟨g • stdDir2_7 k, dir2Idx7_smul k hg0, ?_⟩
    have hMk_eq : Mk = Multiset.replicate 6 (g • stdDir2_7 k) := by
      rw [← hlift, hCk_eq, Multiset.map_replicate]
    rw [← hMk_eq]
    exact multiset_filter_le_of_imp fun v _ hv => hv ▸ hk0
  refine ⟨hMoff_le12, ?_, ?_⟩
  · intro h11
    obtain ⟨k1, hk1_ne0, hk1_6⟩ := hex_off6 (by omega)
    obtain ⟨v₁, hv₁_idx, hv₁_le⟩ := line6_to_rep k1 hk1_ne0 hk1_6
    exact ⟨v₁, by rw [hv₁_idx]; exact hk1_ne0, hv₁_le⟩
  · intro h12
    obtain ⟨k1, hk1_ne0, hk1_6⟩ := hex_off6 (by omega)
    obtain ⟨v₁, hv₁_idx, hv₁_le⟩ := line6_to_rep k1 hk1_ne0 hk1_6
    -- Show a SECOND line k2 != 0, k1 also has weight 6!
    suffices hex2 : ∃ k2 : Fin 8, k2 ≠ 0 ∧ k2 ≠ k1 ∧ (M.filter fun v => dir2Idx7 v = k2).card = 6 by
      obtain ⟨k2, hk2_ne0, hk2_ne1, hk2_6⟩ := hex2
      obtain ⟨v₂, hv₂_idx, hv₂_le⟩ := line6_to_rep k2 hk2_ne0 hk2_6
      exact ⟨v₁, v₂, by rw [hv₁_idx]; exact hk1_ne0, by rw [hv₂_idx]; exact hk2_ne0,
        by rw [hv₁_idx, hv₂_idx]; exact hk2_ne1.symm, hv₁_le, hv₂_le⟩
    by_contra hno2; push Not at hno2
    -- Map (0, 1) -> (0, 1) and v₁ -> (1, 0)!
    have hv₁_ne0 : v₁ ≠ 0 := fun h0 => by
      have hmem : v₁ ∈ M := Multiset.mem_of_le (hv₁_le.trans (Multiset.filter_le _ M)) (Multiset.mem_replicate.mpr ⟨by omega, rfl⟩)
      exact hszf {v₁} (Multiset.singleton_le.mpr hmem) (by simp) (by simp) (by simp [h0])
    have hcv₁ : dir2Coord7 v₁ ≠ 0 := fun h0 => by
      have := dir2_7_recon v₁; rw [h0, zero_smul] at this; exact hv₁_ne0 this.symm
    obtain ⟨T, hT0, hTk1⟩ := exists_gl2_send_axes hk1_ne0.symm (by decide : (1 : ZMod 7) ≠ 0) (inv_ne_zero hcv₁)
    have hT0' : T ![0, 1] = ![0, 1] := by simpa [stdDir2_7] using hT0
    have hTv₁ : T v₁ = ![1, 0] := by
      rw [← dir2_7_recon v₁, hv₁_idx, map_smul, hTk1, smul_smul, mul_inv_cancel₀ hcv₁, one_smul]
    let M' := M.map T
    have hM'_szf : IsSZF7 M' := isSZF7_map_addEquiv T.toAddEquiv hszf
    obtain ⟨pats', hpats'_le, hpats'_len, hM'_eq⟩ := plane2D7_line_decomp M' hM'_szf
    have hM'_filt : ∀ j : Fin 8, (M'.filter fun v => dir2Idx7 v = j) =
        (M.filter fun u => dir2Idx7 (T u) = j).map T := fun j => by rw [Multiset.filter_map]; rfl
    have hT_0_idx : ∀ c : ZMod 7, c ≠ 0 → dir2Idx7 (T (c • stdDir2_7 0)) = 0 := by
      intro c hc; rw [map_smul, hT0, one_smul]; change dir2Idx7 (c • stdDir2_7 0) = 0; exact dir2Idx7_smul 0 hc
    have hT_k1_idx : ∀ c : ZMod 7, c ≠ 0 → dir2Idx7 (T (c • stdDir2_7 k1)) = 1 := by
      intro c hc; rw [map_smul, hTk1, smul_smul]; change dir2Idx7 ((c * (dir2Coord7 v₁)⁻¹) • stdDir2_7 1) = 1; exact dir2Idx7_smul 1 (mul_ne_zero hc (inv_ne_zero hcv₁))
    have hM'_line0 : M'.filter (fun v => dir2Idx7 v = 0) = Multiset.replicate 6 ![0, 1] := by
      rw [hM'_filt 0]
      have hsub : M.filter (fun u => dir2Idx7 (T u) = 0) = M.filter (fun u => dir2Idx7 u = 0) := by
        apply Multiset.filter_congr; intro u hu
        have hu0 : u ≠ 0 := fun h0 => by
          subst h0; exact hszf {0} (Multiset.singleton_le.mpr hu) (by simp) (by simp) (by simp)
        have hcu : dir2Coord7 u ≠ 0 := fun h0 => by
          have := dir2_7_recon u; rw [h0, zero_smul] at this; exact hu0 this.symm
        constructor
        · intro hT0u
          have hr := dir2_7_recon (T u); rw [hT0u] at hr
          have hu_eq : u = dir2Coord7 (T u) • stdDir2_7 0 :=
            T.injective (by rw [map_smul, hT0, one_smul]; exact hr.symm)
          have hsc : dir2Coord7 (T u) ≠ 0 := fun h0 => by rw [h0, zero_smul] at hu_eq; exact hu0 hu_eq
          rw [hu_eq]; exact dir2Idx7_smul 0 hsc
        · intro hk; rw [← dir2_7_recon u, hk]; exact hT_0_idx (dir2Coord7 u) hcu
      rw [hsub, hline0_eq, Multiset.map_replicate, hT0']
    have hM'_line1 : M'.filter (fun v => dir2Idx7 v = 1) = Multiset.replicate 6 ![1, 0] := by
      rw [hM'_filt 1]
      have hsub : M.filter (fun u => dir2Idx7 (T u) = 1) = M.filter (fun u => dir2Idx7 u = k1) := by
        apply Multiset.filter_congr; intro u hu
        have hu0 : u ≠ 0 := fun h0 => by
          subst h0; exact hszf {0} (Multiset.singleton_le.mpr hu) (by simp) (by simp) (by simp)
        have hcu : dir2Coord7 u ≠ 0 := fun h0 => by
          have := dir2_7_recon u; rw [h0, zero_smul] at this; exact hu0 this.symm
        constructor
        · intro hT1u
          have hr := dir2_7_recon (T u); rw [hT1u] at hr
          have hu_eq : u = (dir2Coord7 (T u) * dir2Coord7 v₁) • stdDir2_7 k1 :=
            T.injective (by rw [map_smul, hTk1, smul_smul, mul_assoc, mul_inv_cancel₀ hcv₁, mul_one]; exact hr.symm)
          have hsc : dir2Coord7 (T u) * dir2Coord7 v₁ ≠ 0 := fun h0 => by rw [h0, zero_smul] at hu_eq; exact hu0 hu_eq
          rw [hu_eq]; exact dir2Idx7_smul k1 hsc
        · intro hk; rw [← dir2_7_recon u, hk]; exact hT_k1_idx (dir2Coord7 u) hcu
      rw [hsub]
      have hMk1_eq : M.filter (fun u => dir2Idx7 u = k1) = Multiset.replicate 6 v₁ := by
        have hle1 : Multiset.replicate 6 v₁ ≤ M.filter (fun u => dir2Idx7 u = k1) := by
          have h1 := Multiset.filter_le_filter (fun u => dir2Idx7 u = k1) (hv₁_le.trans (Multiset.filter_le _ M))
          have h2 : (Multiset.replicate 6 v₁).filter (fun u => dir2Idx7 u = k1) = Multiset.replicate 6 v₁ :=
            Multiset.filter_eq_self.mpr fun v hv => by rw [Multiset.eq_of_mem_replicate hv]; exact hv₁_idx
          rwa [h2] at h1
        exact (Multiset.eq_of_le_of_card_le hle1 (by simp [hk1_6])).symm
      rw [hMk1_eq, Multiset.map_replicate, hTv₁]
    have hM'_rem_le5 : ∀ j : Fin 8, j ≠ 0 → j ≠ 1 → (M'.filter fun v => dir2Idx7 v = j).card ≤ 5 := by
      intro j hj0 hj1; rw [hM'_filt j, Multiset.card_map]
      by_cases h_empty : M.filter (fun u => dir2Idx7 (T u) = j) = 0
      · rw [h_empty]; simp
      · obtain ⟨u0, hu0⟩ := Multiset.exists_mem_of_ne_zero h_empty
        have hu0M : u0 ∈ M := (Multiset.mem_filter.mp hu0).1
        have hu0j : dir2Idx7 (T u0) = j := (Multiset.mem_filter.mp hu0).2
        have hu0_ne : u0 ≠ 0 := fun h0 => by
          subst h0; exact hszf {0} (Multiset.singleton_le.mpr hu0M) (by simp) (by simp) (by simp)
        let k := dir2Idx7 u0
        have hk_ne0 : k ≠ 0 := by
          intro hk0
          have hcu : dir2Coord7 u0 ≠ 0 := fun h0 => by
            have := dir2_7_recon u0; rw [h0, zero_smul] at this; exact hu0_ne this.symm
          rw [← dir2_7_recon u0, show dir2Idx7 u0 = 0 from hk0] at hu0j
          exact hj0 ((hT_0_idx (dir2Coord7 u0) hcu).symm.trans hu0j).symm
        have hk_ne1 : k ≠ k1 := by
          intro hkk1
          have hcu : dir2Coord7 u0 ≠ 0 := fun h0 => by
            have := dir2_7_recon u0; rw [h0, zero_smul] at this; exact hu0_ne this.symm
          rw [← dir2_7_recon u0, show dir2Idx7 u0 = k1 from hkk1] at hu0j
          exact hj1 ((hT_k1_idx (dir2Coord7 u0) hcu).symm.trans hu0j).symm
        have hsub : M.filter (fun u => dir2Idx7 (T u) = j) ≤ M.filter (fun u => dir2Idx7 u = k) := by
          apply multiset_filter_le_of_imp; intro u huM hTuj
          have hu_ne : u ≠ 0 := fun h0 => by
            subst h0; exact hszf {0} (Multiset.singleton_le.mpr huM) (by simp) (by simp) (by simp)
          exact dir2Idx7_eq_of_T_eq T hu_ne hu0_ne (hTuj.trans hu0j.symm)
        have hle6 := (hpats_len k).symm ▸ (hpats_le k).1
        have hne6 := hno2 k hk_ne0 hk_ne1
        have hcard_le := Multiset.card_le_card hsub; omega
    have hM'_split : M' =
        Multiset.ofList (([1, 1, 1, 1, 1, 1] : List ℕ).map fun (c : ℕ) => (c : ZMod 7) • ![0, 1]) +
        Multiset.ofList (([1, 1, 1, 1, 1, 1] : List ℕ).map fun (c : ℕ) => (c : ZMod 7) • ![1, 0]) +
        Multiset.ofList (zipPlaneVecs7 [stdDir2_7 2, stdDir2_7 3, stdDir2_7 4, stdDir2_7 5, stdDir2_7 6, stdDir2_7 7]
          [pats' 2, pats' 3, pats' 4, pats' 5, pats' 6, pats' 7]) := by
      have hpart : M' = ∑ j : Fin 8, M'.filter (fun v => dir2Idx7 v = j) := by
        ext v; rw [Multiset.count_sum']
        rw [Finset.sum_eq_single (dir2Idx7 v)]
        · simp
        · intro k _ hk; simp [Ne.symm hk]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hfj : ∀ j : Fin 8, M'.filter (fun v => dir2Idx7 v = j) =
          Multiset.ofList ((pats' j).map fun (c : ℕ) => (c : ZMod 7) • stdDir2_7 j) := by
        intro j; conv_lhs => rw [hM'_eq]
        rw [multiset_filter_sum, Finset.sum_eq_single j]
        · apply Multiset.filter_eq_self.mpr; intro v hv
          rw [Multiset.mem_coe, List.mem_map] at hv; rcases hv with ⟨c, hc, rfl⟩
          have hc0' : (c : ZMod 7) ≠ 0 := by
            have := hM'_szf {((c : ZMod 7) • stdDir2_7 j)} (Multiset.singleton_le.mpr (by
              rw [hM'_eq]; exact Multiset.mem_sum.mpr ⟨j, Finset.mem_univ _,
                Multiset.mem_coe.mpr (List.mem_map.mpr ⟨c, hc, rfl⟩)⟩)) (by simp) (by simp)
            intro h0; exact this (by simp [h0])
          exact dir2Idx7_smul j hc0'
        · intro k _ hk; apply Multiset.filter_eq_nil.mpr; intro v hv
          rw [Multiset.mem_coe, List.mem_map] at hv; rcases hv with ⟨c, hc, rfl⟩
          have hc0' : (c : ZMod 7) ≠ 0 := by
            have := hM'_szf {((c : ZMod 7) • stdDir2_7 k)} (Multiset.singleton_le.mpr (by
              rw [hM'_eq]; exact Multiset.mem_sum.mpr ⟨k, Finset.mem_univ _,
                Multiset.mem_coe.mpr (List.mem_map.mpr ⟨c, hc, rfl⟩)⟩)) (by simp) (by simp)
            intro h0; exact this (by simp [h0])
          rw [dir2Idx7_smul k hc0']; exact hk
        · intro h; exact absurd (Finset.mem_univ _) h
      have hrep0 : Multiset.replicate 6 (![0, 1] : Fin 2 → ZMod 7) =
          Multiset.ofList (([1, 1, 1, 1, 1, 1] : List ℕ).map fun (c : ℕ) => (c : ZMod 7) • ![0, 1]) := by
        simp [Multiset.replicate_succ, ← Multiset.cons_coe]
      have hrep1 : Multiset.replicate 6 (![1, 0] : Fin 2 → ZMod 7) =
          Multiset.ofList (([1, 1, 1, 1, 1, 1] : List ℕ).map fun (c : ℕ) => (c : ZMod 7) • ![1, 0]) := by
        simp [Multiset.replicate_succ, ← Multiset.cons_coe]
      rw [hpart, Fin.sum_univ_eight, hM'_line0, hM'_line1, hrep0, hrep1,
        hfj 2, hfj 3, hfj 4, hfj 5, hfj 6, hfj 7]
      simp only [zipPlaneVecs7, List.zip_cons_cons, List.zip_nil_right, List.flatMap_cons,
        List.flatMap_nil, List.append_nil]; simp only [← Multiset.coe_add]; ac_rfl
    have hsum6 : ([pats' 2, pats' 3, pats' 4, pats' 5, pats' 6, pats' 7].map List.length).sum = 6 := by
      have hc := congrArg Multiset.card hM'_split
      rw [Multiset.card_map] at hc
      simp only [zipPlaneVecs7, List.zip_cons_cons, List.zip_nil_right, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, Multiset.card_add, Multiset.coe_card, List.length_append,
        List.length_map, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        List.length_cons, List.length_nil] at hc ⊢
      omega
    obtain ⟨dp0, hdp0, hval0⟩ : ∃ dp0, addList2D7 dp7Init (line2D7Vecs 0 1 [1, 1, 1, 1, 1, 1]) = some dp0 ∧
        DPValid2D7 (Multiset.ofList (([1, 1, 1, 1, 1, 1] : List ℕ).map fun (c : ℕ) => (c : ZMod 7) • ![0, 1])) dp0 := by
      have hle : 0 + Multiset.ofList (([1, 1, 1, 1, 1, 1] : List ℕ).map fun (c : ℕ) => (c : ZMod 7) • ![0, 1]) ≤ M' := by
        rw [hM'_split, zero_add]; exact (Multiset.le_add_right _ _).trans (Multiset.le_add_right _ _)
      obtain ⟨dp0, hdp0, hval0⟩ := addList2D7_sound _ dpValid2D7_init (isSZF7_of_le hle hM'_szf)
      refine ⟨dp0, ?_, by simpa using hval0⟩
      have hln := line2D7Vecs_eq_map (![0, 1] : Fin 2 → ZMod 7) [1, 1, 1, 1, 1, 1]
      simpa using hln.symm ▸ hdp0
    obtain ⟨dp1, hdp1, hval1⟩ : ∃ dp1, addList2D7 dp0 (line2D7Vecs 1 0 [1, 1, 1, 1, 1, 1]) = some dp1 ∧
        DPValid2D7 (Multiset.ofList (([1, 1, 1, 1, 1, 1] : List ℕ).map fun (c : ℕ) => (c : ZMod 7) • ![0, 1]) +
          Multiset.ofList (([1, 1, 1, 1, 1, 1] : List ℕ).map fun (c : ℕ) => (c : ZMod 7) • ![1, 0])) dp1 := by
      have hle : Multiset.ofList (([1, 1, 1, 1, 1, 1] : List ℕ).map fun (c : ℕ) => (c : ZMod 7) • ![0, 1]) +
          Multiset.ofList (([1, 1, 1, 1, 1, 1] : List ℕ).map fun (c : ℕ) => (c : ZMod 7) • ![1, 0]) ≤ M' := by
        rw [hM'_split]; exact Multiset.le_add_right _ _
      obtain ⟨dp1, hdp1, hval1⟩ := addList2D7_sound _ hval0 (isSZF7_of_le hle hM'_szf)
      refine ⟨dp1, ?_, hval1⟩
      have hln := line2D7Vecs_eq_map (![1, 0] : Fin 2 → ZMod 7) [1, 1, 1, 1, 1, 1]
      simpa using hln.symm ▸ hdp1
    have hgo := existsW12NonSingleGo_complete
      [stdDir2_7 2, stdDir2_7 3, stdDir2_7 4, stdDir2_7 5, stdDir2_7 6, stdDir2_7 7]
      [pats' 2, pats' 3, pats' 4, pats' 5, pats' 6, pats' 7] 0 0 _ dp1 rfl
      (by
        intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨(hpats'_len 2).symm ▸ hM'_rem_le5 2 (by decide) (by decide), (hpats'_le 2).2⟩
        · exact ⟨(hpats'_len 3).symm ▸ hM'_rem_le5 3 (by decide) (by decide), (hpats'_le 3).2⟩
        · exact ⟨(hpats'_len 4).symm ▸ hM'_rem_le5 4 (by decide) (by decide), (hpats'_le 4).2⟩
        · exact ⟨(hpats'_len 5).symm ▸ hM'_rem_le5 5 (by decide) (by decide), (hpats'_le 5).2⟩
        · exact ⟨(hpats'_len 6).symm ▸ hM'_rem_le5 6 (by decide) (by decide), (hpats'_le 6).2⟩
        · exact ⟨(hpats'_len 7).symm ▸ hM'_rem_le5 7 (by decide) (by decide), (hpats'_le 7).2⟩)
      hval1 (hM'_split ▸ hM'_szf) (by omega) (by omega)
    have hw12_true : existsW12NonSingle = true := by
      unfold existsW12NonSingle; rw [hdp0]; simp only; rw [hdp1]; exact hgo
    exact absurd hw12_true (by rw [lemma_2D7_w12_single_line]; decide)

/-! ### Part 3: Soundness of the 3D Witness-Carrying `CoreCert7` Verifier -/

private def enc3_7 (v : Fin 3 → ZMod 7) : ℕ :=
  (v 0).val * 49 + (v 1).val * 7 + (v 2).val

private def dec3_7 (q : ℕ) : Fin 3 → ZMod 7 :=
  ![((q / 49 : ℕ) : ZMod 7), (((q % 49) / 7 : ℕ) : ZMod 7), ((q % 7 : ℕ) : ZMod 7)]

private lemma enc3_7_lt (v : Fin 3 → ZMod 7) : enc3_7 v < 343 := by
  have := (v 0).val_lt; have := (v 1).val_lt; have := (v 2).val_lt; unfold enc3_7; omega

private lemma enc3_7_pos {v : Fin 3 → ZMod 7} (hv : v ≠ 0) : 1 ≤ enc3_7 v := by
  by_contra h0; push Not at h0
  have heq : enc3_7 v = 0 := by omega
  unfold enc3_7 at heq
  have hv0 : (v 0).val = 0 := by omega
  have hv1 : (v 1).val = 0 := by omega
  have hv2 : (v 2).val = 0 := by omega
  apply hv; funext i; fin_cases i
  · exact ZMod.val_injective 7 (by simpa using hv0)
  · exact ZMod.val_injective 7 (by simpa using hv1)
  · exact ZMod.val_injective 7 (by simpa using hv2)

private lemma dec3_7_enc3_7 (v : Fin 3 → ZMod 7) : dec3_7 (enc3_7 v) = v := by
  have h0 := (v 0).val_lt; have h1 := (v 1).val_lt; have h2 := (v 2).val_lt
  funext i; fin_cases i
  · change (((v 0).val * 49 + (v 1).val * 7 + (v 2).val) / 49 : ℕ) = v 0
    rw [show ((v 0).val * 49 + (v 1).val * 7 + (v 2).val) / 49 = (v 0).val by omega, ZMod.natCast_zmod_val]
  · change ((((v 0).val * 49 + (v 1).val * 7 + (v 2).val) % 49) / 7 : ℕ) = v 1
    rw [show (((v 0).val * 49 + (v 1).val * 7 + (v 2).val) % 49) / 7 = (v 1).val by omega, ZMod.natCast_zmod_val]
  · change (((v 0).val * 49 + (v 1).val * 7 + (v 2).val) % 7 : ℕ) = v 2
    rw [show ((v 0).val * 49 + (v 1).val * 7 + (v 2).val) % 7 = (v 2).val by omega, ZMod.natCast_zmod_val]

private lemma enc3_7_inj {u v : Fin 3 → ZMod 7} (h : enc3_7 u = enc3_7 v) : u = v := by
  rw [← dec3_7_enc3_7 u, ← dec3_7_enc3_7 v, h]

private lemma multiset_replicate_sum_le {α : Type*} [DecidableEq α] {M : Multiset α}
    (s : Finset α) (c : α → ℕ) (hc : ∀ x ∈ s, c x ≤ M.count x) :
    ∑ x ∈ s, Multiset.replicate (c x) x ≤ M := by
  rw [Multiset.le_iff_count]; intro a
  rw [Multiset.count_sum']
  by_cases ha : a ∈ s
  · rw [Finset.sum_eq_single a]
    · simpa [Multiset.count_replicate] using hc a ha
    · intro x _ hxa; simp [Multiset.count_replicate, hxa]
    · intro h; exact absurd ha h
  · rw [Finset.sum_eq_zero]
    · exact Nat.zero_le _
    · intro x hx; simp [Multiset.count_replicate, show x ≠ a from fun h => ha (h ▸ hx)]

/-- Soundness of `checkWit7`: if `checkWit7 a b q1 q2 q3 pack = true`, and `M` has multiplicity
`≥ 6` at `e1, e2, e3, (a,0,b)` and at each `dec3_7 q_i` whose coefficient `u_i` is nonzero, with
all used vectors pairwise distinct, then `M` is not `IsSZF7`. The proof collects the at most `7`
distinct used vectors into a `Finset (Fin 3 → ZMod 7)` and applies
`multiset_replicate_sum_le`. -/
private lemma checkWit7_sound {a b q1 q2 q3 pack : ℕ}
    {M : Multiset (Fin 3 → ZMod 7)} (hszf : IsSZF7 M)
    (ha : 1 ≤ a) (ha6 : a ≤ 6) (hb : 1 ≤ b) (hb6 : b ≤ 6)
    (he1 : 6 ≤ M.count ![1, 0, 0]) (he2 : 6 ≤ M.count ![0, 1, 0]) (he3 : 6 ≤ M.count ![0, 0, 1])
    (hv2 : 6 ≤ M.count ![(a : ZMod 7), 0, (b : ZMod 7)])
    (hq1 : ((pack >>> 3) &&& 7) ≠ 0 → 6 ≤ M.count (dec3_7 q1) ∧
      dec3_7 q1 ∉ ({![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![(a : ZMod 7), 0, (b : ZMod 7)]} : Finset _))
    (hq2 : ((pack >>> 6) &&& 7) ≠ 0 → 6 ≤ M.count (dec3_7 q2) ∧
      dec3_7 q2 ∉ ({![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![(a : ZMod 7), 0, (b : ZMod 7)]} : Finset _) ∧
      (((pack >>> 3) &&& 7) ≠ 0 → dec3_7 q2 ≠ dec3_7 q1))
    (hq3 : ((pack >>> 9) &&& 7) ≠ 0 → 6 ≤ M.count (dec3_7 q3) ∧
      dec3_7 q3 ∉ ({![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![(a : ZMod 7), 0, (b : ZMod 7)]} : Finset _) ∧
      (((pack >>> 3) &&& 7) ≠ 0 → dec3_7 q3 ≠ dec3_7 q1) ∧
      (((pack >>> 6) &&& 7) ≠ 0 → dec3_7 q3 ≠ dec3_7 q2))
    (hchk : checkWit7 a b q1 q2 q3 pack = true) : False := by
  unfold checkWit7 at hchk
  set c4 := pack &&& 7
  set u1 := (pack >>> 3) &&& 7
  set u2 := (pack >>> 6) &&& 7
  set u3 := (pack >>> 9) &&& 7
  have hlt7 : c4 < 7 ∧ u1 < 7 ∧ u2 < 7 ∧ u3 < 7 := by
    by_contra h
    have hbf : (decide (c4 < 7) && decide (u1 < 7) && decide (u2 < 7) && decide (u3 < 7)) = false := by
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; tauto
    simp [hbf] at hchk
  have hcond : (decide (c4 < 7) && decide (u1 < 7) && decide (u2 < 7) && decide (u3 < 7)) = true := by
    simp [hlt7]
  simp only [hcond, ↓reduceIte] at hchk
  set ls := c4 + u1 + u2 + u3
  have hls : 1 ≤ ls ∧ ls ≤ 7 := by
    by_contra h
    have hbf : ((ls == 0) || decide (ls > 7)) = true := by
      simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]; omega
    simp [hbf] at hchk
  have hls_f : ((ls == 0) || decide (ls > 7)) = false := by
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]; omega
  simp only [hls_f, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hchk
  set sx := (c4 * a + u1 * (q1 / 49) + u2 * (q2 / 49) + u3 * (q3 / 49)) % 7
  set sy := (u1 * ((q1 % 49) / 7) + u2 * ((q2 % 49) / 7) + u3 * ((q3 % 49) / 7)) % 7
  set sz := (c4 * b + u1 * (q1 % 7) + u2 * (q2 % 7) + u3 * (q3 % 7)) % 7
  set c1 := (7 - sx) % 7
  set c2 := (7 - sy) % 7
  set c3 := (7 - sz) % 7
  have hc1_le : c1 ≤ 6 := by have := Nat.mod_lt (7 - sx) (by omega : 0 < 7); omega
  have hc2_le : c2 ≤ 6 := by have := Nat.mod_lt (7 - sy) (by omega : 0 < 7); omega
  have hc3_le : c3 ≤ 6 := by have := Nat.mod_lt (7 - sz) (by omega : 0 < 7); omega
  let e1 : Fin 3 → ZMod 7 := ![1, 0, 0]
  let e2 : Fin 3 → ZMod 7 := ![0, 1, 0]
  let e3 : Fin 3 → ZMod 7 := ![0, 0, 1]
  let v2 : Fin 3 → ZMod 7 := ![(a : ZMod 7), 0, (b : ZMod 7)]
  let N : Multiset (Fin 3 → ZMod 7) :=
    Multiset.replicate c1 e1 + Multiset.replicate c2 e2 + Multiset.replicate c3 e3 +
    Multiset.replicate c4 v2 + Multiset.replicate u1 (dec3_7 q1) +
    Multiset.replicate u2 (dec3_7 q2) + Multiset.replicate u3 (dec3_7 q3)
  have hN_le : N ≤ M := by
    rw [Multiset.le_iff_count]; intro x
    simp only [N, Multiset.count_add, Multiset.count_replicate]
    have ha_ne0 : (a : ZMod 7) ≠ 0 := by
      have : a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hb_ne0 : (b : ZMod 7) ≠ 0 := by
      have : b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have he12 : e1 ≠ e2 := by decide
    have he13 : e1 ≠ e3 := by decide
    have he23 : e2 ≠ e3 := by decide
    have hv2_e1 : v2 ≠ e1 := fun h => hb_ne0 (by simpa [v2, e1] using congrFun h 2)
    have hv2_e2 : v2 ≠ e2 := fun h => ha_ne0 (by simpa [v2, e2] using congrFun h 0)
    have hv2_e3 : v2 ≠ e3 := fun h => ha_ne0 (by simpa [v2, e3] using congrFun h 0)
    have hq_not_base : ∀ (v : Fin 3 → ZMod 7),
        v ∈ ({e1, e2, e3, v2} : Finset _) →
        (if dec3_7 q1 = v then u1 else 0) = 0 ∧
        (if dec3_7 q2 = v then u2 else 0) = 0 ∧
        (if dec3_7 q3 = v then u3 else 0) = 0 := by
      intro v hv
      refine ⟨?_, ?_, ?_⟩
      · split_ifs with h; · by_contra hne; exact (hq1 hne).2 (by simpa [h, e1, e2, e3, v2] using hv)
        · rfl
      · split_ifs with h; · by_contra hne; exact (hq2 hne).2.1 (by simpa [h, e1, e2, e3, v2] using hv)
        · rfl
      · split_ifs with h; · by_contra hne; exact (hq3 hne).2.1 (by simpa [h, e1, e2, e3, v2] using hv)
        · rfl
    by_cases hx1 : e1 = x
    · subst hx1
      obtain ⟨h1, h2, h3⟩ := hq_not_base e1 (by simp)
      simp only [↓reduceIte, he12.symm, he13.symm, hv2_e1, h1, h2, h3, add_zero]
      change c1 ≤ M.count ![1, 0, 0]; omega
    · by_cases hx2 : e2 = x
      · subst hx2
        obtain ⟨h1, h2, h3⟩ := hq_not_base e2 (by simp)
        simp only [hx1, ↓reduceIte, he23.symm, hv2_e2, h1, h2, h3, add_zero, zero_add]
        change c2 ≤ M.count ![0, 1, 0]; omega
      · by_cases hx3 : e3 = x
        · subst hx3
          obtain ⟨h1, h2, h3⟩ := hq_not_base e3 (by simp)
          simp only [hx1, hx2, ↓reduceIte, hv2_e3, h1, h2, h3, add_zero, zero_add]
          change c3 ≤ M.count ![0, 0, 1]; omega
        · by_cases hxv2 : v2 = x
          · subst hxv2
            obtain ⟨h1, h2, h3⟩ := hq_not_base v2 (by simp)
            simp only [hx1, hx2, hx3, ↓reduceIte, h1, h2, h3, add_zero, zero_add]
            change c4 ≤ M.count ![(a : ZMod 7), 0, (b : ZMod 7)]; omega
          · simp only [hx1, hx2, hx3, hxv2, ↓reduceIte, zero_add]
            have h1_le : (if dec3_7 q1 = x then u1 else 0) = 0 ∨ (dec3_7 q1 = x ∧ u1 ≠ 0) := by
              by_cases hq : dec3_7 q1 = x
              · by_cases hu : u1 = 0
                · left; simp [hq, hu]
                · right; exact ⟨hq, hu⟩
              · left; simp [hq]
            have h2_le : (if dec3_7 q2 = x then u2 else 0) = 0 ∨ (dec3_7 q2 = x ∧ u2 ≠ 0) := by
              by_cases hq : dec3_7 q2 = x
              · by_cases hu : u2 = 0
                · left; simp [hq, hu]
                · right; exact ⟨hq, hu⟩
              · left; simp [hq]
            have h3_le : (if dec3_7 q3 = x then u3 else 0) = 0 ∨ (dec3_7 q3 = x ∧ u3 ≠ 0) := by
              by_cases hq : dec3_7 q3 = x
              · by_cases hu : u3 = 0
                · left; simp [hq, hu]
                · right; exact ⟨hq, hu⟩
              · left; simp [hq]
            rcases h1_le with h1z | ⟨h1x, hu1⟩ <;>
              rcases h2_le with h2z | ⟨h2x, hu2⟩ <;>
              rcases h3_le with h3z | ⟨h3x, hu3⟩
            · omega
            · have := (hq3 hu3).1; rw [h3x] at this; rw [h1z, h2z]; simp [h3x]; omega
            · have := (hq2 hu2).1; rw [h2x] at this; rw [h1z, h3z]; simp [h2x]; omega
            · exact absurd (h3x.trans h2x.symm) ((hq3 hu3).2.2.2 hu2)
            · have := (hq1 hu1).1; rw [h1x] at this; rw [h2z, h3z]; simp [h1x]; omega
            · exact absurd (h3x.trans h1x.symm) ((hq3 hu3).2.2.1 hu1)
            · exact absurd (h2x.trans h1x.symm) ((hq2 hu2).2.2 hu1)
            · exact absurd (h2x.trans h1x.symm) ((hq2 hu2).2.2 hu1)
  have hN_card1 : 1 ≤ N.card := by simp [N]; omega
  have hN_card7 : N.card ≤ 7 := by simp [N]; omega
  have hN_sum : N.sum = 0 := by
    have hadd_mod7 : ∀ t : ℕ, (((7 - t % 7) % 7 : ℕ) : ZMod 7) + (t : ZMod 7) = 0 := by
      intro t
      rw [← Nat.cast_add, ZMod.natCast_eq_zero_iff]
      have hlt : t % 7 < 7 := Nat.mod_lt t (by omega)
      omega
    funext i; fin_cases i
    · simp [N, e1, e2, e3, v2, dec3_7]
      have hsum_eq : (c1 : ZMod 7) + (c4 : ZMod 7) * (a : ZMod 7) +
          (u1 : ZMod 7) * ((q1 / 49 : ℕ) : ZMod 7) + (u2 : ZMod 7) * ((q2 / 49 : ℕ) : ZMod 7) +
          (u3 : ZMod 7) * ((q3 / 49 : ℕ) : ZMod 7) =
          (((7 - (c4 * a + u1 * (q1 / 49) + u2 * (q2 / 49) + u3 * (q3 / 49)) % 7) % 7 : ℕ) : ZMod 7) +
          ((c4 * a + u1 * (q1 / 49) + u2 * (q2 / 49) + u3 * (q3 / 49) : ℕ) : ZMod 7) := by
        simp only [c1, sx, Nat.cast_add, Nat.cast_mul]; ring
      simpa [add_assoc] using hsum_eq.trans (hadd_mod7 _)
    · simp [N, e1, e2, e3, v2, dec3_7]
      have hsum_eq : (c2 : ZMod 7) +
          (u1 : ZMod 7) * (((q1 % 49) / 7 : ℕ) : ZMod 7) + (u2 : ZMod 7) * (((q2 % 49) / 7 : ℕ) : ZMod 7) +
          (u3 : ZMod 7) * (((q3 % 49) / 7 : ℕ) : ZMod 7) =
          (((7 - (u1 * ((q1 % 49) / 7) + u2 * ((q2 % 49) / 7) + u3 * ((q3 % 49) / 7)) % 7) % 7 : ℕ) : ZMod 7) +
          ((u1 * ((q1 % 49) / 7) + u2 * ((q2 % 49) / 7) + u3 * ((q3 % 49) / 7) : ℕ) : ZMod 7) := by
        simp only [c2, sy, Nat.cast_add, Nat.cast_mul]; ring
      simpa [add_assoc] using hsum_eq.trans (hadd_mod7 _)
    · simp [N, e1, e2, e3, v2, dec3_7]
      have hsum_eq : (c3 : ZMod 7) + (c4 : ZMod 7) * (b : ZMod 7) +
          (u1 : ZMod 7) * ((q1 % 7 : ℕ) : ZMod 7) + (u2 : ZMod 7) * ((q2 % 7 : ℕ) : ZMod 7) +
          (u3 : ZMod 7) * ((q3 % 7 : ℕ) : ZMod 7) =
          (((7 - (c4 * b + u1 * (q1 % 7) + u2 * (q2 % 7) + u3 * (q3 % 7)) % 7) % 7 : ℕ) : ZMod 7) +
          ((c4 * b + u1 * (q1 % 7) + u2 * (q2 % 7) + u3 * (q3 % 7) : ℕ) : ZMod 7) := by
        simp only [c3, sz, Nat.cast_add, Nat.cast_mul]; ring
      simpa [add_assoc] using hsum_eq.trans (hadd_mod7 _)
  exact hszf N hN_le hN_card1 hN_card7 hN_sum

private lemma dec3_7_inj_lt {q1 q2 : ℕ} (h1 : q1 < 343) (h2 : q2 < 343)
    (h : dec3_7 q1 = dec3_7 q2) : q1 = q2 := by
  have c0 := congrFun h 0; have c1 := congrFun h 1; have c2 := congrFun h 2
  simp only [dec3_7, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at c0 c1 c2
  have v0 : q1 / 49 = q2 / 49 := by
    have := congrArg ZMod.val c0
    simp only [ZMod.val_natCast, Nat.mod_eq_of_lt (show q1 / 49 < 7 by omega),
      Nat.mod_eq_of_lt (show q2 / 49 < 7 by omega)] at this; exact this
  have v1 : (q1 % 49) / 7 = (q2 % 49) / 7 := by
    have := congrArg ZMod.val c1
    simp only [ZMod.val_natCast, Nat.mod_eq_of_lt (show (q1 % 49) / 7 < 7 by omega),
      Nat.mod_eq_of_lt (show (q2 % 49) / 7 < 7 by omega)] at this; exact this
  have v2 : q1 % 7 = q2 % 7 := by
    have := congrArg ZMod.val c2
    simp only [ZMod.val_natCast, Nat.mod_eq_of_lt (show q1 % 7 < 7 by omega),
      Nat.mod_eq_of_lt (show q2 % 7 < 7 by omega)] at this; exact this
  omega

private lemma dec3_7_not_mem_base4 {a b q : ℕ} (ha : 1 ≤ a) (ha6 : a ≤ 6) (hb : 1 ≤ b) (hb6 : b ≤ 6)
    (hq : q < 343) (h1 : q ≠ 49) (h2 : q ≠ 7) (h3 : q ≠ 1) (h4 : q ≠ 49 * a + b) :
    dec3_7 q ∉ ({![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![(a : ZMod 7), 0, (b : ZMod 7)]} : Finset _) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro heq; exact h1 (dec3_7_inj_lt hq (by omega) (by simpa [dec3_7] using heq))
  · intro heq; exact h2 (dec3_7_inj_lt hq (by omega) (by simpa [dec3_7] using heq))
  · intro heq; exact h3 (dec3_7_inj_lt hq (by omega) (by simpa [dec3_7] using heq))
  · intro heq
    have hdec : dec3_7 (49 * a + b) = ![(a : ZMod 7), 0, (b : ZMod 7)] := by
      funext i; fin_cases i
      · change (((49 * a + b) / 49 : ℕ) : ZMod 7) = (a : ZMod 7)
        rw [show (49 * a + b) / 49 = a by omega]
      · change ((((49 * a + b) % 49) / 7 : ℕ) : ZMod 7) = 0
        rw [show ((49 * a + b) % 49) / 7 = 0 by omega]; simp
      · change (((49 * a + b) % 7 : ℕ) : ZMod 7) = (b : ZMod 7)
        rw [show (49 * a + b) % 7 = b by omega]
    exact h4 (dec3_7_inj_lt hq (by omega) (heq.trans hdec.symm))

private lemma checkSingle7_sound {a b q pack : ℕ} {M : Multiset (Fin 3 → ZMod 7)} (hszf : IsSZF7 M)
    (ha : 1 ≤ a) (ha6 : a ≤ 6) (hb : 1 ≤ b) (hb6 : b ≤ 6)
    (he1 : 6 ≤ M.count ![1, 0, 0]) (he2 : 6 ≤ M.count ![0, 1, 0]) (he3 : 6 ≤ M.count ![0, 0, 1])
    (hv2 : 6 ≤ M.count ![(a : ZMod 7), 0, (b : ZMod 7)])
    (hq_lt : q < 343) (hq_base : q ≠ 49 ∧ q ≠ 7 ∧ q ≠ 1 ∧ q ≠ 49 * a + b)
    (hqM : 6 ≤ M.count (dec3_7 q)) (hchk : checkSingle7 a b q pack = true) : False := by
  unfold checkSingle7 at hchk
  have hu2_0 : ((pack &&& 63) >>> 6) &&& 7 = 0 := by
    have hlt : pack &&& 63 < 64 := Nat.and_lt_two_pow pack (by norm_num : (63 : ℕ) < 2 ^ 6)
    rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (by omega)]; rfl
  have hu3_0 : ((pack &&& 63) >>> 9) &&& 7 = 0 := by
    have hlt : pack &&& 63 < 64 := Nat.and_lt_two_pow pack (by norm_num : (63 : ℕ) < 2 ^ 6)
    rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (by omega)]; rfl
  exact checkWit7_sound hszf ha ha6 hb hb6 he1 he2 he3 hv2
    (fun _ => ⟨hqM, dec3_7_not_mem_base4 ha ha6 hb hb6 hq_lt hq_base.1 hq_base.2.1 hq_base.2.2.1 hq_base.2.2.2⟩)
    (fun h => absurd hu2_0 h) (fun h => absurd hu3_0 h) hchk

private lemma checkPairAgainst7_sound {a b : ℕ} {extra : List ℕ} {x y tp : ℕ}
    {M : Multiset (Fin 3 → ZMod 7)} (hszf : IsSZF7 M)
    (ha : 1 ≤ a) (ha6 : a ≤ 6) (hb : 1 ≤ b) (hb6 : b ≤ 6)
    (he1 : 6 ≤ M.count ![1, 0, 0]) (he2 : 6 ≤ M.count ![0, 1, 0]) (he3 : 6 ≤ M.count ![0, 0, 1])
    (hv2 : 6 ≤ M.count ![(a : ZMod 7), 0, (b : ZMod 7)])
    (hex : ∀ e ∈ extra, e < 343 ∧ e ≠ 49 ∧ e ≠ 7 ∧ e ≠ 1 ∧ e ≠ 49 * a + b ∧ 6 ≤ M.count (dec3_7 e))
    (hx : x < 343 ∧ x ≠ 49 ∧ x ≠ 7 ∧ x ≠ 1 ∧ x ≠ 49 * a + b ∧ 6 ≤ M.count (dec3_7 x) ∧ x ∉ extra)
    (hy : y < 343 ∧ y ≠ 49 ∧ y ≠ 7 ∧ y ≠ 1 ∧ y ≠ 49 * a + b ∧ 6 ≤ M.count (dec3_7 y) ∧ y ∉ extra)
    (hxy : x ≠ y) (hchk : checkPairAgainst7 a b extra x y tp = true) : False := by
  unfold checkPairAgainst7 at hchk
  set kind := tp >>> 12
  set pack := tp &&& 4095
  cases hk : kind with
  | zero =>
    simp only [hk] at hchk
    have hu3_0 : ((pack &&& 511) >>> 9) &&& 7 = 0 := by
      have hlt : pack &&& 511 < 512 := Nat.and_lt_two_pow pack (by norm_num : (511 : ℕ) < 2 ^ 9)
      rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (by omega)]; rfl
    exact checkWit7_sound hszf ha ha6 hb hb6 he1 he2 he3 hv2
      (fun _ => ⟨hx.2.2.2.2.2.1, dec3_7_not_mem_base4 ha ha6 hb hb6 hx.1 hx.2.1 hx.2.2.1 hx.2.2.2.1 hx.2.2.2.2.1⟩)
      (fun _ => ⟨hy.2.2.2.2.2.1, dec3_7_not_mem_base4 ha ha6 hb hb6 hy.1 hy.2.1 hy.2.2.1 hy.2.2.2.1 hy.2.2.2.2.1,
        fun _ h => hxy (dec3_7_inj_lt hx.1 hy.1 h.symm)⟩)
      (fun h => absurd hu3_0 h) hchk
  | succ k =>
    simp only [hk] at hchk
    cases hget : extra[k]? with
    | none => simp [hget] at hchk
    | some e =>
      simp only [hget] at hchk
      have he_mem : e ∈ extra := List.mem_of_getElem? hget
      have he := hex e he_mem
      have hex_ne : x ≠ e := fun h => hx.2.2.2.2.2.2 (h ▸ he_mem)
      have hey_ne : y ≠ e := fun h => hy.2.2.2.2.2.2 (h ▸ he_mem)
      exact checkWit7_sound hszf ha ha6 hb hb6 he1 he2 he3 hv2
        (fun _ => ⟨he.2.2.2.2.2, dec3_7_not_mem_base4 ha ha6 hb hb6 he.1 he.2.1 he.2.2.1 he.2.2.2.1 he.2.2.2.2.1⟩)
        (fun _ => ⟨hx.2.2.2.2.2.1, dec3_7_not_mem_base4 ha ha6 hb hb6 hx.1 hx.2.1 hx.2.2.1 hx.2.2.2.1 hx.2.2.2.2.1,
          fun _ h => hex_ne (dec3_7_inj_lt hx.1 he.1 h)⟩)
        (fun _ => ⟨hy.2.2.2.2.2.1, dec3_7_not_mem_base4 ha ha6 hb hb6 hy.1 hy.2.1 hy.2.2.1 hy.2.2.2.1 hy.2.2.2.2.1,
          fun _ h => hey_ne (dec3_7_inj_lt hy.1 he.1 h),
          fun _ h => hxy (dec3_7_inj_lt hx.1 hy.1 h.symm)⟩) hchk

private lemma checkRow7_sound {a b : ℕ} {extra : List ℕ} {x : ℕ} :
    ∀ {ys row : List ℕ}, checkRow7 a b extra x ys row = true →
      ∀ y ∈ ys, ∃ tp, checkPairAgainst7 a b extra x y tp = true := by
  intro ys
  induction ys with
  | nil => intro row _ y hy; simp at hy
  | cons y0 ys ih =>
    intro row hchk y hy
    cases row with
    | nil => simp [checkRow7] at hchk
    | cons tp tps =>
      simp only [checkRow7] at hchk
      split_ifs at hchk with h0
      · rcases List.mem_cons.mp hy with rfl | hy'
        · exact ⟨tp, h0⟩
        · exact ih hchk y hy'

private lemma checkClique7_sound {a b : ℕ} {extra : List ℕ} :
    ∀ {cls : List ℕ} {w : List (List ℕ)}, checkClique7 a b extra cls w = true →
      ∀ {x y : ℕ}, x ∈ cls → y ∈ cls → x ≠ y →
        ∃ tp, checkPairAgainst7 a b extra x y tp = true ∨ checkPairAgainst7 a b extra y x tp = true := by
  intro cls
  induction cls with
  | nil => intro w _ x y hx; simp at hx
  | cons x0 xs ih =>
    intro w hchk x y hx hy hne
    cases w with
    | nil => simp [checkClique7] at hchk
    | cons row rows =>
      simp only [checkClique7] at hchk
      split_ifs at hchk with h0
      · rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
        · exact absurd rfl hne
        · obtain ⟨tp, htp⟩ := checkRow7_sound h0 y hy'; exact ⟨tp, Or.inl htp⟩
        · obtain ⟨tp, htp⟩ := checkRow7_sound h0 x hx'; exact ⟨tp, Or.inr htp⟩
        · exact ih hchk hx' hy' hne

private lemma bucketSplit7_go_sound (k : ℕ) :
    ∀ (S assign : List ℕ) (buckets res : List (List ℕ)),
      (hblen : buckets.length = k) →
      bucketSplit7.go k S assign buckets = some res →
      ∃ hlen : res.length = k,
        (∀ x ∈ S, ∃ c : Fin k, x ∈ res[c.val]'(by omega)) ∧
        (∀ c : Fin k, ∀ x ∈ buckets[c.val]'(by omega), x ∈ res[c.val]'(by omega)) := by
  intro S
  induction S with
  | nil =>
    intro assign buckets res hblen hgo
    cases assign with
    | nil =>
      simp only [bucketSplit7.go, Option.some.injEq] at hgo
      subst hgo
      refine ⟨by simp [hblen], fun _ h => by simp at h, fun c x hx => ?_⟩
      simp [List.mem_reverse, hx]
    | cons => simp [bucketSplit7.go] at hgo
  | cons x0 xs ih =>
    intro assign buckets res hblen hgo
    cases assign with
    | nil => simp [bucketSplit7.go] at hgo
    | cons c0 cs =>
      simp only [bucketSplit7.go] at hgo
      split_ifs at hgo with hc0
      have hmod_len : (buckets.modify c0 (x0 :: ·)).length = k := by simp [hblen]
      obtain ⟨hrlen, hxs, hbk⟩ := ih cs (buckets.modify c0 (x0 :: ·)) res hmod_len hgo
      refine ⟨hrlen, ?_, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · refine ⟨⟨c0, hc0⟩, hbk ⟨c0, hc0⟩ x ?_⟩
          simp
        · exact hxs x hx'
      · intro c x hx
        apply hbk c x
        by_cases hcc0 : c.val = c0
        · rw [List.getElem_modify]; simp only [hcc0, ↓reduceIte, List.mem_cons]; exact Or.inr (by simpa [hcc0] using hx)
        · rw [List.getElem_modify]; simp only [Ne.symm hcc0, ↓reduceIte]; exact hx

private lemma checkAllCliques7_get {a b : ℕ} {extra : List ℕ} :
    ∀ {buckets : List (List ℕ)} {ws : List (List (List ℕ))},
      checkAllCliques7 a b extra buckets ws = true →
      ∀ (i : ℕ) (hi : i < buckets.length), ∃ w, checkClique7 a b extra buckets[i] w = true := by
  intro buckets
  induction buckets with
  | nil => intro ws _ i hi; simp at hi
  | cons cls clss ih =>
    intro ws hchk i hi
    cases ws with
    | nil => simp [checkAllCliques7] at hchk
    | cons w0 ws' =>
      simp only [checkAllCliques7] at hchk
      split_ifs at hchk with h0
      · cases i with
        | zero => exact ⟨w0, h0⟩
        | succ i' => exact ih hchk i' (by simp at hi; omega)

private lemma extractAt7_sound :
    ∀ {idx : ℕ} {S : List ℕ} {u : ℕ} {S_rest : List ℕ},
      extractAt7 idx S = some (u, S_rest) →
      u ∈ S ∧ (∀ x ∈ S, x = u ∨ x ∈ S_rest) ∧ (∀ x ∈ S_rest, x ∈ S) := by
  intro idx
  induction idx with
  | zero =>
    intro S u S_rest h
    cases S with
    | nil => simp [extractAt7] at h
    | cons x xs =>
      simp only [extractAt7, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨by simp, fun y hy => List.mem_cons.mp hy, fun y hy => List.mem_cons_of_mem _ hy⟩
  | succ n ih =>
    intro S u S_rest h
    cases S with
    | nil => simp [extractAt7] at h
    | cons x xs =>
      simp only [extractAt7] at h
      cases hsub : extractAt7 n xs with
      | none => simp [hsub] at h
      | some p =>
        simp only [hsub, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        obtain ⟨hu, hmem, hsub'⟩ := ih hsub
        refine ⟨List.mem_cons_of_mem _ hu, ?_, ?_⟩
        · intro y hy; rcases List.mem_cons.mp hy with rfl | hy'
          · exact Or.inr (by simp)
          · rcases hmem y hy' with rfl | hrest
            · exact Or.inl rfl
            · exact Or.inr (List.mem_cons_of_mem _ hrest)
        · intro y hy; rcases List.mem_cons.mp hy with rfl | hy'
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (hsub' y hy')

private lemma filterElim7_sound {a b : ℕ} {extra : List ℕ} {u : ℕ} :
    ∀ {ws es keep : List ℕ}, filterElim7 a b extra u ws es = some keep →
      ∀ w ∈ ws, w ∈ keep ∨ ∃ tp, checkPairAgainst7 a b extra u w tp = true := by
  intro ws
  induction ws with
  | nil => intro es keep _ w hw; simp at hw
  | cons w0 ws ih =>
    intro es keep h w hw
    cases es with
    | nil => simp [filterElim7] at h
    | cons e0 es' =>
      simp only [filterElim7] at h
      split_ifs at h with he0 hchk
      · cases hrec : filterElim7 a b extra u ws es' with
        | none => simp [hrec] at h
        | some k' =>
          simp only [hrec, Option.some.injEq] at h; subst h
          rcases List.mem_cons.mp hw with rfl | hw'
          · exact Or.inl (by simp)
          · rcases ih hrec w hw' with hk | hex
            · exact Or.inl (List.mem_cons_of_mem _ hk)
            · exact Or.inr hex
      · rcases List.mem_cons.mp hw with rfl | hw'
        · exact Or.inr ⟨e0 - 1, hchk⟩
        · exact ih h w hw'

private lemma filterRoot7_go_sound {a b : ℕ} :
    ∀ (ws : List ℕ) (q0 : ℕ) (keep : List ℕ),
      filterRoot7.go a b (49 * a + b) q0 ws = some keep →
      ∀ q : ℕ, q0 ≤ q → q < q0 + ws.length →
        q = 49 ∨ q = 7 ∨ q = 1 ∨ q = 49 * a + b ∨ q ∈ keep ∨ ∃ pk, checkSingle7 a b q pk = true := by
  intro ws
  induction ws with
  | nil => intro q0 keep _ q h1 h2; simp at h2; omega
  | cons w0 ws ih =>
    intro q0 keep h q h1 h2
    simp only [filterRoot7.go] at h
    by_cases hbase : (q0 == 49 || q0 == 7 || q0 == 1 || q0 == 49 * a + b) = true
    · simp only [hbase, ↓reduceIte] at h
      by_cases hqq0 : q = q0
      · subst hqq0
        simp only [Bool.or_eq_true, beq_iff_eq] at hbase
        rcases hbase with ((h | h) | h) | h <;> simp [h]
      · exact ih (q0 + 1) keep h q (by omega) (by simp at h2; omega)
    · have hbf : (q0 == 49 || q0 == 7 || q0 == 1 || q0 == 49 * a + b) = false :=
        Bool.eq_false_iff.mpr hbase
      simp only [hbf, Bool.false_eq_true, ↓reduceIte] at h
      split_ifs at h with hw0 hchk
      · cases hrec : filterRoot7.go a b (49 * a + b) (q0 + 1) ws with
        | none => simp [hrec] at h
        | some k' =>
          simp only [hrec, Option.some.injEq] at h; subst h
          by_cases hqq0 : q = q0
          · subst hqq0; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by simp)))))
          · rcases ih (q0 + 1) k' hrec q (by omega) (by simp at h2; omega) with
              h49 | h7 | h1' | hv | hk | hex
            · exact Or.inl h49
            · exact Or.inr (Or.inl h7)
            · exact Or.inr (Or.inr (Or.inl h1'))
            · exact Or.inr (Or.inr (Or.inr (Or.inl hv)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (List.mem_cons_of_mem _ hk)))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hex))))
      · by_cases hqq0 : q = q0
        · subst hqq0; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨w0 - 1, hchk⟩))))
        · exact ih (q0 + 1) keep h q (by omega) (by simp at h2; omega)

private lemma verifyCert7_sound {a b : ℕ} {M : Multiset (Fin 3 → ZMod 7)} (hszf : IsSZF7 M)
    (ha : 1 ≤ a) (ha6 : a ≤ 6) (hb : 1 ≤ b) (hb6 : b ≤ 6)
    (he1 : 6 ≤ M.count ![1, 0, 0]) (he2 : 6 ≤ M.count ![0, 1, 0]) (he3 : 6 ≤ M.count ![0, 0, 1])
    (hv2 : 6 ≤ M.count ![(a : ZMod 7), 0, (b : ZMod 7)]) :
    ∀ (cert : CoreCert7) (need : ℕ) (extra S : List ℕ) (T : Finset ℕ),
      verifyCert7 a b need extra S cert = true →
      T.card = need →
      (∀ e ∈ extra, e < 343 ∧ e ≠ 49 ∧ e ≠ 7 ∧ e ≠ 1 ∧ e ≠ 49 * a + b ∧ 6 ≤ M.count (dec3_7 e)) →
      (∀ q ∈ T, q ∈ S ∧ q < 343 ∧ q ≠ 49 ∧ q ≠ 7 ∧ q ≠ 1 ∧ q ≠ 49 * a + b ∧
        6 ≤ M.count (dec3_7 q) ∧ q ∉ extra) →
      False := by
  intro cert
  induction cert with
  | color assign classWits =>
    intro need extra S T hver hTcard hex hT
    cases need with
    | zero => simp [verifyCert7] at hver
    | succ need' =>
      simp only [verifyCert7] at hver
      cases hbk : bucketSplit7 need' S assign with
      | none => simp [hbk] at hver
      | some buckets =>
        simp only [hbk] at hver
        obtain ⟨hlen, hmem_bk, _⟩ := bucketSplit7_go_sound need' S assign (List.replicate need' []) buckets (by simp) hbk
        have hex_col : ∀ q ∈ T, ∃ c : Fin need', q ∈ buckets[c.val]'(by omega) :=
          fun q hq => hmem_bk q (hT q hq).1
        -- Define f : T -> Fin need' and apply pigeonhole since T.card = need' + 1 > need'!
        choose col hcol using hex_col
        let f : ℕ → Fin need' := fun q => if hq : q ∈ T then col q hq else ⟨0, by
          by_contra h0; push Not at h0
          have hneed0 : need' = 0 := by omega
          have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
          obtain ⟨q0, hq0⟩ := hTne
          exact absurd (col q0 hq0).isLt (by omega)⟩
        have hlt_card : (Finset.univ : Finset (Fin need')).card < T.card := by simp [hTcard]
        obtain ⟨x, hxT, y, hyT, hxy, hfxy⟩ :=
          Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt_card (fun q _ => Finset.mem_univ (f q))
        set c := col x hxT
        have hc_eq : col y hyT = c := by simpa [f, hxT, hyT] using hfxy.symm
        have hx_in : x ∈ buckets[c.val]'(by omega) := hcol x hxT
        have hy_in : y ∈ buckets[c.val]'(by omega) := by have := hcol y hyT; rwa [hc_eq] at this
        obtain ⟨w, hw⟩ := checkAllCliques7_get hver c.val (by omega)
        obtain ⟨tp, htp | htp⟩ := checkClique7_sound hw hx_in hy_in hxy
        · have hx' := hT x hxT; have hy' := hT y hyT
          exact checkPairAgainst7_sound hszf ha ha6 hb hb6 he1 he2 he3 hv2 hex
            hx'.2 hy'.2 hxy htp
        · have hx' := hT x hxT; have hy' := hT y hyT
          exact checkPairAgainst7_sound hszf ha ha6 hb hb6 he1 he2 he3 hv2 hex
            hy'.2 hx'.2 hxy.symm htp
  | branch idx elimWits sub rest ih_sub ih_rest =>
    intro need extra S T hver hTcard hex hT
    cases need with
    | zero => simp [verifyCert7] at hver
    | succ need' =>
      simp only [verifyCert7] at hver
      cases hext : extractAt7 idx S with
      | none => simp [hext] at hver
      | some p =>
        rcases p with ⟨u, S_rest⟩
        simp only [hext] at hver
        cases hfilt : filterElim7 a b extra u S_rest elimWits with
        | none => simp [hfilt] at hver
        | some S_keep =>
          simp only [hfilt] at hver
          split_ifs at hver with hsub_ok
          · obtain ⟨_, hS_split, _⟩ := extractAt7_sound hext
            by_cases huT : u ∈ T
            · let T' := T.erase u
              have hT'card : T'.card = need' := by rw [Finset.card_erase_of_mem huT, hTcard]; omega
              have hu_props := hT u huT
              have hex' : ∀ e ∈ u :: extra, e < 343 ∧ e ≠ 49 ∧ e ≠ 7 ∧ e ≠ 1 ∧ e ≠ 49 * a + b ∧ 6 ≤ M.count (dec3_7 e) := by
                intro e he; rcases List.mem_cons.mp he with rfl | he'
                · exact ⟨hu_props.2.1, hu_props.2.2.1, hu_props.2.2.2.1, hu_props.2.2.2.2.1, hu_props.2.2.2.2.2.1, hu_props.2.2.2.2.2.2.1⟩
                · exact hex e he'
              refine ih_sub need' (u :: extra) S_keep T' hsub_ok hT'card hex' (fun q hq => ?_)
              have hq_ne_u : q ≠ u := (Finset.mem_erase.mp hq).1
              have hqT : q ∈ T := (Finset.mem_erase.mp hq).2
              have hq_props := hT q hqT
              have hq_rest : q ∈ S_rest := (hS_split q hq_props.1).resolve_left hq_ne_u
              have hq_keep : q ∈ S_keep := by
                rcases filterElim7_sound hfilt q hq_rest with hk | ⟨tp, htp⟩
                · exact hk
                · exact absurd (checkPairAgainst7_sound hszf ha ha6 hb hb6 he1 he2 he3 hv2 hex
                    hu_props.2 hq_props.2 hq_ne_u.symm htp) id
              refine ⟨hq_keep, hq_props.2.1, hq_props.2.2.1, hq_props.2.2.2.1, hq_props.2.2.2.2.1,
                hq_props.2.2.2.2.2.1, hq_props.2.2.2.2.2.2.1, ?_⟩
              simp [hq_ne_u, hq_props.2.2.2.2.2.2.2]
            · refine ih_rest (need' + 1) extra S_rest T hver hTcard hex (fun q hq => ?_)
              have hq_props := hT q hq
              have hq_ne_u : q ≠ u := fun h => huT (h ▸ hq)
              exact ⟨(hS_split q hq_props.1).resolve_left hq_ne_u, hq_props.2⟩

private lemma verifyOrbit7_sound {a b : ℕ} {rootWits : List ℕ} {cert : CoreCert7}
    {M : Multiset (Fin 3 → ZMod 7)} (hszf : IsSZF7 M)
    (ha : 1 ≤ a) (ha6 : a ≤ 6) (hb : 1 ≤ b) (hb6 : b ≤ 6)
    (hver : verifyOrbit7 a b rootWits cert = true)
    (he1 : 6 ≤ M.count ![1, 0, 0]) (he2 : 6 ≤ M.count ![0, 1, 0]) (he3 : 6 ≤ M.count ![0, 0, 1])
    (hv2 : 6 ≤ M.count ![(a : ZMod 7), 0, (b : ZMod 7)])
    (T : Finset (Fin 3 → ZMod 7)) (hTcard : T.card = 5)
    (hT : ∀ v ∈ T, v ≠ 0 ∧ 6 ≤ M.count v ∧
      v ∉ ({![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![(a : ZMod 7), 0, (b : ZMod 7)]} : Finset _)) :
    False := by
  unfold verifyOrbit7 at hver
  cases hfr : filterRoot7 a b rootWits with
  | none => simp [hfr] at hver
  | some S0 =>
    simp only [hfr] at hver
    have hrlen : rootWits.length = 342 := by
      have hgo_len : ∀ (ws : List ℕ) (q0 : ℕ) (keep : List ℕ),
          filterRoot7.go a b (49 * a + b) q0 ws = some keep → q0 + ws.length = 343 := by
        intro ws; induction ws with
        | nil =>
          intro q0 keep h; simp only [filterRoot7.go] at h
          split_ifs at h with hq; simp at hq ⊢; omega
        | cons w0 ws ih =>
          intro q0 keep h; simp only [filterRoot7.go] at h
          by_cases hbase : (q0 == 49 || q0 == 7 || q0 == 1 || q0 == 49 * a + b) = true
          · simp only [hbase, ↓reduceIte] at h
            have := ih (q0 + 1) keep h; simp; omega
          · have hbf : (q0 == 49 || q0 == 7 || q0 == 1 || q0 == 49 * a + b) = false :=
              Bool.eq_false_iff.mpr hbase
            simp only [hbf, Bool.false_eq_true, ↓reduceIte] at h
            split_ifs at h with hw0 hchk
            · cases hrec : filterRoot7.go a b (49 * a + b) (q0 + 1) ws with
              | none => simp [hrec] at h
              | some k' => have := ih (q0 + 1) k' hrec; simp; omega
            · have := ih (q0 + 1) keep h; simp; omega
      have := hgo_len rootWits 1 S0 hfr; omega
    let Tq : Finset ℕ := T.image enc3_7
    have hTq_card : Tq.card = 5 := by
      rw [Finset.card_image_of_injective T (fun _ _ h => enc3_7_inj h), hTcard]
    refine verifyCert7_sound hszf ha ha6 hb hb6 he1 he2 he3 hv2 cert 5 [] S0 Tq hver hTq_card
      (fun _ h => by simp at h) (fun q hq => ?_)
    rcases Finset.mem_image.mp hq with ⟨v, hvT, rfl⟩
    have hv := hT v hvT
    have hlt := enc3_7_lt v
    have hpos := enc3_7_pos hv.1
    have hnot_base : enc3_7 v ≠ 49 ∧ enc3_7 v ≠ 7 ∧ enc3_7 v ≠ 1 ∧ enc3_7 v ≠ 49 * a + b := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro h; exact hv.2.2 (by
          have : v = ![1, 0, 0] := by rw [← dec3_7_enc3_7 v, h]; decide
          simp [this])
      · intro h; exact hv.2.2 (by
          have : v = ![0, 1, 0] := by rw [← dec3_7_enc3_7 v, h]; decide
          simp [this])
      · intro h; exact hv.2.2 (by
          have : v = ![0, 0, 1] := by rw [← dec3_7_enc3_7 v, h]; decide
          simp [this])
      · intro h; exact hv.2.2 (by
          have hdec : dec3_7 (49 * a + b) = ![(a : ZMod 7), 0, (b : ZMod 7)] := by
            funext i; fin_cases i
            · change (((49 * a + b) / 49 : ℕ) : ZMod 7) = (a : ZMod 7)
              rw [show (49 * a + b) / 49 = a by omega]
            · change ((((49 * a + b) % 49) / 7 : ℕ) : ZMod 7) = 0
              rw [show ((49 * a + b) % 49) / 7 = 0 by omega]; simp
            · change (((49 * a + b) % 7 : ℕ) : ZMod 7) = (b : ZMod 7)
              rw [show (49 * a + b) % 7 = b by omega]
          have : v = ![(a : ZMod 7), 0, (b : ZMod 7)] := by rw [← dec3_7_enc3_7 v, h, hdec]
          simp [this])
    have hmem_S0 : enc3_7 v ∈ S0 := by
      rcases filterRoot7_go_sound rootWits 1 S0 hfr (enc3_7 v) hpos (by omega) with
        h49 | h7 | h1 | hv2q | hS0 | ⟨pk, hpk⟩
      · exact absurd h49 hnot_base.1
      · exact absurd h7 hnot_base.2.1
      · exact absurd h1 hnot_base.2.2.1
      · exact absurd hv2q hnot_base.2.2.2
      · exact hS0
      · exact absurd (checkSingle7_sound hszf ha ha6 hb hb6 he1 he2 he3 hv2 hlt hnot_base
          (by rw [dec3_7_enc3_7]; exact hv.2.1) hpk) id
    exact ⟨hmem_S0, hlt, hnot_base.1, hnot_base.2.1, hnot_base.2.2.1, hnot_base.2.2.2,
      by rw [dec3_7_enc3_7]; exact hv.2.1, by simp⟩

/-! ### Part 4: 9-Arc Parity Lemma, `S_3` Orbit Normalization & `η(C_7^3) ≤ 94` -/

/-- **9-Arc Parity Lemma in `PG(2, 7)`**:
Given 9 nonzero vectors in `F_7^3` no two of which are scalar multiples, some 3 of them are
linearly dependent (coplanar). Proof: if no 3 were coplanar, every plane through any `ℓ ∈ K`
contains exactly 2 lines of `K`, hence every plane contains `0` or `2` lines of `K`; picking a
1D line `m ∉ K` (possible since `57 > 9`), the 8 planes through `m` partition `K` into pairs,
contradicting `|K| = 9` odd. -/
private lemma nine_arc_parity_f7 (K : Finset (Fin 3 → ZMod 7)) (hKcard : K.card = 9)
    (hKne0 : ∀ v ∈ K, v ≠ 0)
    (hKlines : ∀ u ∈ K, ∀ v ∈ K, u ≠ v → ∀ c : ZMod 7, u ≠ c • v) :
    ∃ u ∈ K, ∃ v ∈ K, ∃ w ∈ K, u ≠ v ∧ u ≠ w ∧ v ≠ w ∧
      w ∈ Submodule.span (ZMod 7) ({u, v} : Set (Fin 3 → ZMod 7)) := by
  classical
  by_contra hno3
  push Not at hno3
  -- Equivalently: every 2D linear subspace (plane) contains at most 2 vectors of K!
  have hplane_le2 : ∀ P : Submodule (ZMod 7) (Fin 3 → ZMod 7),
      Module.finrank (ZMod 7) P = 2 → (K.filter fun v => v ∈ P).card ≤ 2 := by
    intro P hP2
    by_contra hgt2; push Not at hgt2
    obtain ⟨S3, hS3sub, hS3card⟩ := Finset.exists_subset_card_eq (show 3 ≤ (K.filter fun v => v ∈ P).card by omega)
    obtain ⟨u, v, w, huv, huw, hvw, rfl⟩ := Finset.card_eq_three.mp hS3card
    have hu : u ∈ K ∧ u ∈ P := Finset.mem_filter.mp (hS3sub (by simp))
    have hv : v ∈ K ∧ v ∈ P := Finset.mem_filter.mp (hS3sub (by simp))
    have hw : w ∈ K ∧ w ∈ P := Finset.mem_filter.mp (hS3sub (by simp))
    -- u, v are linearly independent in P (since no two in K are scalar multiples), so span{u,v} = P!
    have hli : LinearIndependent (ZMod 7) ![u, v] := by
      rw [Fintype.linearIndependent_iff]; intro g hg
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hg
      have hg0 : g 0 = 0 := by
        by_contra h0
        have hu_eq : u = (-(g 0)⁻¹ * g 1) • v := by
          have h1 : g 0 • u = (-g 1) • v := by
            have := eq_neg_of_add_eq_zero_left hg; simpa [neg_smul] using this
          calc u = (g 0)⁻¹ • (g 0 • u) := by rw [smul_smul, inv_mul_cancel₀ h0, one_smul]
            _ = (g 0)⁻¹ • ((-g 1) • v) := by rw [h1]
            _ = (-(g 0)⁻¹ * g 1) • v := by rw [smul_smul]; ring_nf
        exact hKlines u hu.1 v hv.1 huv _ hu_eq
      have hg1 : g 1 = 0 := by
        rw [hg0, zero_smul, zero_add] at hg
        exact (smul_eq_zero.mp hg).resolve_right (hKne0 v hv.1)
      intro i; fin_cases i <;> assumption
    have hspan_le : Submodule.span (ZMod 7) ({u, v} : Set (Fin 3 → ZMod 7)) ≤ P := by
      rw [Submodule.span_le]; rintro x (rfl | rfl) <;> [exact hu.2; exact hv.2]
    have hspan_dim : Module.finrank (ZMod 7) (Submodule.span (ZMod 7) ({u, v} : Set (Fin 3 → ZMod 7))) = 2 := by
      have hrange : Set.range ![u, v] = ({u, v} : Set (Fin 3 → ZMod 7)) := by
        ext x; simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one, Set.mem_insert_iff, Set.mem_singleton_iff, eq_comm]
      rw [← hrange, finrank_span_eq_card hli]; simp
    have hspan_eq : Submodule.span (ZMod 7) ({u, v} : Set (Fin 3 → ZMod 7)) = P :=
      Submodule.eq_of_le_of_finrank_eq hspan_le (by rw [hspan_dim, hP2])
    exact hno3 u hu.1 v hv.1 w hw.1 huv huw hvw (hspan_eq.symm ▸ hw.2)
  -- For ANY 1D line spanned by x ≠ 0, there are 8 distinct 2D planes through x, partitioning (F_7^3 \ span{x})!
  -- First show: for every u ∈ K, every 2D plane P containing u has |(K.filter (∈ P))| = 2!
  -- Actually even simpler: pick a vector m ≠ 0 NOT in ⋃_{v ∈ K} span{v}!
  -- Since |⋃_{v ∈ K} (span{v} \ {0})| = 9 * 6 = 54 < 342 = |F_7^3 \ {0}|, such m exists!
  let covered : Finset (Fin 3 → ZMod 7) :=
    insert 0 (K.biUnion fun v => (Finset.univ : Finset (ZMod 7)).image (· • v))
  have hcov_lt : covered.card < Fintype.card (Fin 3 → ZMod 7) := by
    have h1 : covered.card ≤ 1 + ∑ v ∈ K, ((Finset.univ : Finset (ZMod 7)).image (· • v)).card := by
      calc covered.card ≤ (K.biUnion fun v => (Finset.univ : Finset (ZMod 7)).image (· • v)).card + 1 :=
            Finset.card_insert_le _ _
        _ ≤ (∑ v ∈ K, ((Finset.univ : Finset (ZMod 7)).image (· • v)).card) + 1 :=
            Nat.add_le_add_right Finset.card_biUnion_le 1
        _ = 1 + _ := add_comm _ _
    have h2 : ∑ v ∈ K, ((Finset.univ : Finset (ZMod 7)).image (· • v)).card ≤ 9 * 7 := by
      calc _ ≤ ∑ _v ∈ K, 7 := Finset.sum_le_sum fun v _ =>
              Finset.card_image_le.trans (by simp)
        _ = 9 * 7 := by simp [hKcard]
    have h3 : Fintype.card (Fin 3 → ZMod 7) = 343 := by simp
    omega
  obtain ⟨m, hm_not⟩ : ∃ m : Fin 3 → ZMod 7, m ∉ covered := by
    by_contra hall; push Not at hall
    have hsub : (Finset.univ : Finset (Fin 3 → ZMod 7)) ⊆ covered := fun x _ => hall x
    have := Finset.card_le_card hsub; rw [Finset.card_univ] at this; omega
  have hm0 : m ≠ 0 := fun h0 => hm_not (by simp [covered, h0])
  have hm_indep : ∀ v ∈ K, ∀ c : ZMod 7, m ≠ c • v := fun v hv c heq =>
    hm_not (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨v, hv, Finset.mem_image.mpr ⟨c, Finset.mem_univ _, heq.symm⟩⟩))
  -- For any u ∈ K and any plane P of dim 2 containing u, |(K.filter (∈ P))| = 2!
  have hplane_eq2 : ∀ P : Submodule (ZMod 7) (Fin 3 → ZMod 7),
      Module.finrank (ZMod 7) P = 2 → (∃ u ∈ K, u ∈ P) → (K.filter fun v => v ∈ P).card = 2 := by
    intro P hP2 ⟨u, huK, huP⟩
    -- Count: the 8 planes through u partition K \ {u} (size 8), each plane has <= 1 of K \ {u}, so EVERY plane has = 1!
    -- Build the 8 planes through u via a linear equiv sending u -> ![0, 0, 1]!
    obtain ⟨T, hTu⟩ : ∃ T : (Fin 3 → ZMod 7) ≃ₗ[ZMod 7] (Fin 3 → ZMod 7), T u = ![0, 0, 1] := by
      have hu0 := hKne0 u huK
      have hne : u 0 ≠ 0 ∨ u 1 ≠ 0 ∨ u 2 ≠ 0 := by
        by_contra h; push Not at h; exact hu0 (by funext i; fin_cases i <;> simp [h])
      obtain ⟨e1', e2', hli3⟩ : ∃ a b : Fin 3 → ZMod 7, LinearIndependent (ZMod 7) ![a, b, u] := by
        rcases hne with h0 | h1 | h2
        · refine ⟨![0, 1, 0], ![0, 0, 1], ?_⟩
          rw [Fintype.linearIndependent_iff]; intro g hg i
          have c0 := congrFun hg 0; have c1 := congrFun hg 1; have c2 := congrFun hg 2
          simp only [Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
            Matrix.head_cons, mul_zero, zero_add, add_zero, mul_one, Pi.zero_apply] at c0 c1 c2
          have hg2 : g 2 = 0 := (mul_eq_zero.mp c0).resolve_right h0
          have hg0 : g 0 = 0 := by simpa [hg2] using c1
          have hg1 : g 1 = 0 := by simpa [hg2] using c2
          fin_cases i <;> assumption
        · refine ⟨![1, 0, 0], ![0, 0, 1], ?_⟩
          rw [Fintype.linearIndependent_iff]; intro g hg i
          have c0 := congrFun hg 0; have c1 := congrFun hg 1; have c2 := congrFun hg 2
          simp only [Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
            Matrix.head_cons, mul_zero, zero_add, add_zero, mul_one, Pi.zero_apply] at c0 c1 c2
          have hg2 : g 2 = 0 := (mul_eq_zero.mp c1).resolve_right h1
          have hg0 : g 0 = 0 := by simpa [hg2] using c0
          have hg1 : g 1 = 0 := by simpa [hg2] using c2
          fin_cases i <;> assumption
        · refine ⟨![1, 0, 0], ![0, 1, 0], ?_⟩
          rw [Fintype.linearIndependent_iff]; intro g hg i
          have c0 := congrFun hg 0; have c1 := congrFun hg 1; have c2 := congrFun hg 2
          simp only [Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
            Matrix.head_cons, mul_zero, zero_add, add_zero, mul_one, Pi.zero_apply] at c0 c1 c2
          have hg2 : g 2 = 0 := (mul_eq_zero.mp c2).resolve_right h2
          have hg0 : g 0 = 0 := by simpa [hg2] using c0
          have hg1 : g 1 = 0 := by simpa [hg2] using c1
          fin_cases i <;> assumption
      let b := basisOfLinearIndependentOfCardEqFinrank hli3 (by simp)
      refine ⟨b.equivFun, ?_⟩
      have h2 : b 2 = u := by simp [b]
      funext i; rw [← h2, b.equivFun_self]; fin_cases i <;> decide
    let P_k (k : Fin 8) : Submodule (ZMod 7) (Fin 3 → ZMod 7) :=
      (Submodule.span (ZMod 7) ({![stdDir2_7 k 0, stdDir2_7 k 1, 0], ![0, 0, 1]} : Set (Fin 3 → ZMod 7))).comap T.toLinearMap
    have hPk_dim : ∀ k : Fin 8, Module.finrank (ZMod 7) (P_k k) = 2 := by
      intro k
      have h1 : Module.finrank (ZMod 7) (P_k k) =
          Module.finrank (ZMod 7) (Submodule.span (ZMod 7) ({![stdDir2_7 k 0, stdDir2_7 k 1, 0], ![0, 0, 1]} : Set _)) := by
        have heq : P_k k = (Submodule.span (ZMod 7) ({![stdDir2_7 k 0, stdDir2_7 k 1, 0], ![0, 0, 1]} : Set _)).map T.symm.toLinearMap :=
          Submodule.comap_equiv_eq_map_symm T _
        rw [heq]
        exact (Submodule.equivMapOfInjective T.symm.toLinearMap T.symm.injective _).finrank_eq.symm
      rw [h1]
      have hli : LinearIndependent (ZMod 7) ![(![stdDir2_7 k 0, stdDir2_7 k 1, 0] : Fin 3 → ZMod 7), ![0, 0, 1]] := by
        rw [Fintype.linearIndependent_iff]; intro g hg
        have c0 := congrFun hg 0; have c1 := congrFun hg 1; have c2 := congrFun hg 2
        simp only [Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
          Matrix.tail_cons, mul_zero, add_zero, zero_add, mul_one, Pi.zero_apply] at c0 c1 c2
        have hg0 : g 0 = 0 := by
          fin_cases k <;> simp [stdDir2_7] at c0 c1 <;> assumption
        intro i; fin_cases i <;> assumption
      have hrange : Set.range ![(![stdDir2_7 k 0, stdDir2_7 k 1, 0] : Fin 3 → ZMod 7), ![0, 0, 1]] =
          {![stdDir2_7 k 0, stdDir2_7 k 1, 0], ![0, 0, 1]} := by ext x; simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one, Set.mem_insert_iff, Set.mem_singleton_iff, eq_comm]
      rw [← hrange, finrank_span_eq_card hli]; simp
    have hu_in_Pk : ∀ k : Fin 8, u ∈ P_k k := by
      intro k; rw [Submodule.mem_comap]; change T u ∈ _; rw [hTu]
      exact Submodule.subset_span (by simp)
    -- Every v ∈ K.erase u lies in P_k (dir2Idx7 ![T v 0, T v 1])!
    have hK_cover : ∀ v ∈ K.erase u, v ∈ P_k (dir2Idx7 ![T v 0, T v 1]) := by
      intro v hv
      rw [Submodule.mem_comap]; change T v ∈ _
      have hr := dir2_7_recon (![T v 0, T v 1] : Fin 2 → ZMod 7)
      set k := dir2Idx7 ![T v 0, T v 1]
      have hTv : T v = dir2Coord7 ![T v 0, T v 1] • ![stdDir2_7 k 0, stdDir2_7 k 1, 0] + (T v 2) • ![0, 0, 1] := by
        have h0 := congrFun hr 0; have h1 := congrFun hr 1
        simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
        funext i; fin_cases i
        · simpa [k] using h0.symm
        · simpa [k] using h1.symm
        · simp [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      change T v ∈ Submodule.span (ZMod 7) ({![stdDir2_7 k 0, stdDir2_7 k 1, 0], ![0, 0, 1]} : Set _)
      rw [hTv]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
    -- And P equals P_k k0 for some k0 ∈ Fin 8 (pick any w ∈ P \ span{u})!
    have hex_k0 : ∃ k0 : Fin 8, P = P_k k0 := by
      have hspan_lt : Submodule.span (ZMod 7) ({u} : Set (Fin 3 → ZMod 7)) < P := by
        refine lt_of_le_of_ne (Submodule.span_le.mpr (by simp [huP])) ?_
        intro heq
        have h1 : Module.finrank (ZMod 7) (Submodule.span (ZMod 7) ({u} : Set (Fin 3 → ZMod 7))) = 1 :=
          finrank_span_singleton (hKne0 u huK)
        rw [heq] at h1; omega
      obtain ⟨w, hwP, hw_not⟩ : ∃ w ∈ P, w ∉ Submodule.span (ZMod 7) ({u} : Set (Fin 3 → ZMod 7)) := by
        by_contra hall; push Not at hall
        exact hspan_lt.ne (le_antisymm hspan_lt.le hall)
      have hTw_xy : (![T w 0, T w 1] : Fin 2 → ZMod 7) ≠ 0 := by
        intro h0
        have hw0 : T w 0 = 0 := by simpa using congrFun h0 0
        have hw1 : T w 1 = 0 := by simpa using congrFun h0 1
        have hTw : T w = (T w 2) • T u := by
          rw [hTu]; funext i; fin_cases i <;> simp [hw0, hw1]
        have hw_eq : w = (T w 2) • u := T.injective (by rwa [map_smul])
        exact hw_not (hw_eq ▸ Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      let k0 := dir2Idx7 ![T w 0, T w 1]
      refine ⟨k0, ?_⟩
      have hsub : P_k k0 ≤ P := by
        -- Show ![stdDir2_7 k0 0, stdDir2_7 k0 1, 0] ∈ P.map T and ![0,0,1] ∈ P.map T!
        have hr := dir2_7_recon (![T w 0, T w 1] : Fin 2 → ZMod 7)
        have hcw : dir2Coord7 ![T w 0, T w 1] ≠ 0 := fun h0 => by
          rw [h0, zero_smul] at hr; exact hTw_xy hr.symm
        have hgen1 : T.symm ![stdDir2_7 k0 0, stdDir2_7 k0 1, 0] ∈ P := by
          set cw := dir2Coord7 ![T w 0, T w 1]
          have hTv : ![stdDir2_7 k0 0, stdDir2_7 k0 1, 0] =
              cw⁻¹ • (T w - (T w 2) • T u) := by
            have h0 : cw * stdDir2_7 k0 0 = T w 0 := by simpa [cw, k0] using congrFun hr 0
            have h1 : cw * stdDir2_7 k0 1 = T w 1 := by simpa [cw, k0] using congrFun hr 1
            funext i; fin_cases i
            · change stdDir2_7 k0 0 = cw⁻¹ * (T w 0 - T w 2 * T u 0)
              rw [hTu]; simp only [Matrix.cons_val_zero, mul_zero, sub_zero]
              rw [← h0, ← mul_assoc, inv_mul_cancel₀ hcw, one_mul]
            · change stdDir2_7 k0 1 = cw⁻¹ * (T w 1 - T w 2 * T u 1)
              rw [hTu]; simp only [Matrix.cons_val_one, Matrix.cons_val_zero, mul_zero, sub_zero]
              rw [← h1, ← mul_assoc, inv_mul_cancel₀ hcw, one_mul]
            · change (0 : ZMod 7) = cw⁻¹ * (T w 2 - T w 2 * T u 2)
              rw [hTu]; simp
          rw [hTv, map_smul, map_sub, map_smul, T.symm_apply_apply, T.symm_apply_apply]
          exact Submodule.smul_mem _ _ (Submodule.sub_mem _ hwP (Submodule.smul_mem _ _ huP))
        intro x hx
        rw [Submodule.mem_comap] at hx; change T x ∈ _ at hx
        rw [Submodule.mem_span_pair] at hx
        rcases hx with ⟨a1, a2, ha⟩
        have hx_eq : x = a1 • T.symm ![stdDir2_7 k0 0, stdDir2_7 k0 1, 0] + a2 • u := by
          apply T.injective
          rw [map_add, map_smul, map_smul, T.apply_symm_apply, hTu]; exact ha.symm
        rw [hx_eq]
        exact Submodule.add_mem _ (Submodule.smul_mem _ _ hgen1) (Submodule.smul_mem _ _ huP)
      exact (Submodule.eq_of_le_of_finrank_eq hsub (by rw [hPk_dim k0, hP2])).symm
    -- Now each P_k k has |(K.erase u).filter (∈ P_k k)| ≤ 1, and sum over k : Fin 8 is ≥ |K.erase u| = 8!
    have hle1 : ∀ k : Fin 8, ((K.erase u).filter fun v => v ∈ P_k k).card ≤ 1 := by
      intro k
      have hle2 := hplane_le2 (P_k k) (hPk_dim k)
      have hEq : (K.filter fun v => v ∈ P_k k) = insert u ((K.erase u).filter fun v => v ∈ P_k k) := by
        ext v; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
        by_cases hvu : v = u
        · subst hvu; simp [huK, hu_in_Pk k]
        · simp [hvu]
      have hu_not_er : u ∉ (K.erase u).filter (fun v => v ∈ P_k k) := by simp
      rw [hEq, Finset.card_insert_of_notMem hu_not_er] at hle2; omega
    have hsum_ge : 8 ≤ ∑ k : Fin 8, ((K.erase u).filter fun v => v ∈ P_k k).card := by
      have hcard_er : (K.erase u).card = 8 := by rw [Finset.card_erase_of_mem huK, hKcard]
      conv_lhs => rw [← hcard_er]
      calc (K.erase u).card
          ≤ ((Finset.univ : Finset (Fin 8)).biUnion fun k => (K.erase u).filter fun v => v ∈ P_k k).card := by
            apply Finset.card_le_card; intro v hv
            exact Finset.mem_biUnion.mpr ⟨dir2Idx7 ![T v 0, T v 1], Finset.mem_univ _,
              Finset.mem_filter.mpr ⟨hv, hK_cover v hv⟩⟩
        _ ≤ ∑ k : Fin 8, ((K.erase u).filter fun v => v ∈ P_k k).card := Finset.card_biUnion_le
    obtain ⟨k0, rfl⟩ := hex_k0
    have hk0_eq1 : ((K.erase u).filter fun v => v ∈ P_k k0).card = 1 := by
      by_contra hne1
      have h0 : ((K.erase u).filter fun v => v ∈ P_k k0).card = 0 := by have := hle1 k0; omega
      have hsum_lt : ∑ k : Fin 8, ((K.erase u).filter fun v => v ∈ P_k k).card ≤ 7 := by
        have hsplit := (Finset.add_sum_erase Finset.univ (fun k => ((K.erase u).filter fun v => v ∈ P_k k).card) (Finset.mem_univ k0)).symm
        rw [hsplit, h0, zero_add]
        calc ∑ k ∈ Finset.univ.erase k0, ((K.erase u).filter fun v => v ∈ P_k k).card
            ≤ ∑ _k ∈ Finset.univ.erase k0, 1 := Finset.sum_le_sum fun k _ => hle1 k
          _ = 7 := by simp
      omega
    have hEq : (K.filter fun v => v ∈ P_k k0) = insert u ((K.erase u).filter fun v => v ∈ P_k k0) := by
      ext v; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
      by_cases hvu : v = u
      · subst hvu; simp [huK, hu_in_Pk k0]
      · simp [hvu]
    rw [hEq, Finset.card_insert_of_notMem (by simp), hk0_eq1]
  -- Now partition K by the 8 planes through m: every plane has 0 or 2 elements of K, so |K| = 9 is EVEN!
  obtain ⟨Tm, hTm⟩ : ∃ T : (Fin 3 → ZMod 7) ≃ₗ[ZMod 7] (Fin 3 → ZMod 7), T m = ![0, 0, 1] := by
    have hne : m 0 ≠ 0 ∨ m 1 ≠ 0 ∨ m 2 ≠ 0 := by
      by_contra h; push Not at h; exact hm0 (by funext i; fin_cases i <;> simp [h])
    obtain ⟨a, b, hli3⟩ : ∃ a b : Fin 3 → ZMod 7, LinearIndependent (ZMod 7) ![a, b, m] := by
      rcases hne with h0 | h1 | h2
      · refine ⟨![0, 1, 0], ![0, 0, 1], ?_⟩
        rw [Fintype.linearIndependent_iff]; intro g hg i
        have c0 := congrFun hg 0; have c1 := congrFun hg 1; have c2 := congrFun hg 2
        simp only [Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
          Matrix.head_cons, mul_zero, zero_add, add_zero, mul_one, Pi.zero_apply] at c0 c1 c2
        have hg2 : g 2 = 0 := (mul_eq_zero.mp c0).resolve_right h0
        have hg0 : g 0 = 0 := by simpa [hg2] using c1
        have hg1 : g 1 = 0 := by simpa [hg2] using c2
        fin_cases i <;> assumption
      · refine ⟨![1, 0, 0], ![0, 0, 1], ?_⟩
        rw [Fintype.linearIndependent_iff]; intro g hg i
        have c0 := congrFun hg 0; have c1 := congrFun hg 1; have c2 := congrFun hg 2
        simp only [Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
          Matrix.head_cons, mul_zero, zero_add, add_zero, mul_one, Pi.zero_apply] at c0 c1 c2
        have hg2 : g 2 = 0 := (mul_eq_zero.mp c1).resolve_right h1
        have hg0 : g 0 = 0 := by simpa [hg2] using c0
        have hg1 : g 1 = 0 := by simpa [hg2] using c2
        fin_cases i <;> assumption
      · refine ⟨![1, 0, 0], ![0, 1, 0], ?_⟩
        rw [Fintype.linearIndependent_iff]; intro g hg i
        have c0 := congrFun hg 0; have c1 := congrFun hg 1; have c2 := congrFun hg 2
        simp only [Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
          Matrix.head_cons, mul_zero, zero_add, add_zero, mul_one, Pi.zero_apply] at c0 c1 c2
        have hg2 : g 2 = 0 := (mul_eq_zero.mp c2).resolve_right h2
        have hg0 : g 0 = 0 := by simpa [hg2] using c0
        have hg1 : g 1 = 0 := by simpa [hg2] using c1
        fin_cases i <;> assumption
    let b := basisOfLinearIndependentOfCardEqFinrank hli3 (by simp)
    refine ⟨b.equivFun, ?_⟩
    have h2 : b 2 = m := by simp [b]
    funext i; rw [← h2, b.equivFun_self]; fin_cases i <;> decide
  let Q_k (k : Fin 8) : Submodule (ZMod 7) (Fin 3 → ZMod 7) :=
    (Submodule.span (ZMod 7) ({![stdDir2_7 k 0, stdDir2_7 k 1, 0], ![0, 0, 1]} : Set (Fin 3 → ZMod 7))).comap Tm.toLinearMap
  have hQk_dim : ∀ k : Fin 8, Module.finrank (ZMod 7) (Q_k k) = 2 := by
    intro k
    have h1 : Module.finrank (ZMod 7) (Q_k k) =
        Module.finrank (ZMod 7) (Submodule.span (ZMod 7) ({![stdDir2_7 k 0, stdDir2_7 k 1, 0], ![0, 0, 1]} : Set _)) := by
      have heq : Q_k k = (Submodule.span (ZMod 7) ({![stdDir2_7 k 0, stdDir2_7 k 1, 0], ![0, 0, 1]} : Set _)).map Tm.symm.toLinearMap :=
        Submodule.comap_equiv_eq_map_symm Tm _
      rw [heq]
      exact (Submodule.equivMapOfInjective Tm.symm.toLinearMap Tm.symm.injective _).finrank_eq.symm
    rw [h1]
    have hli : LinearIndependent (ZMod 7) ![(![stdDir2_7 k 0, stdDir2_7 k 1, 0] : Fin 3 → ZMod 7), ![0, 0, 1]] := by
      rw [Fintype.linearIndependent_iff]; intro g hg
      have c0 := congrFun hg 0; have c1 := congrFun hg 1; have c2 := congrFun hg 2
      simp only [Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, mul_zero, add_zero, zero_add, mul_one, Pi.zero_apply] at c0 c1 c2
      have hg0 : g 0 = 0 := by fin_cases k <;> simp [stdDir2_7] at c0 c1 <;> assumption
      intro i; fin_cases i <;> assumption
    have hrange : Set.range ![(![stdDir2_7 k 0, stdDir2_7 k 1, 0] : Fin 3 → ZMod 7), ![0, 0, 1]] =
        {![stdDir2_7 k 0, stdDir2_7 k 1, 0], ![0, 0, 1]} := by ext x; simp only [Set.mem_range, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one, Set.mem_insert_iff, Set.mem_singleton_iff, eq_comm]
    rw [← hrange, finrank_span_eq_card hli]; simp
  have hK_part_sum : K.card = ∑ k : Fin 8, (K.filter fun v => v ∈ Q_k k).card := by
    have hK_uniq : ∀ v ∈ K, ∀ k : Fin 8, v ∈ Q_k k ↔ dir2Idx7 ![Tm v 0, Tm v 1] = k := by
      intro v hv k
      have hxy_ne : (![Tm v 0, Tm v 1] : Fin 2 → ZMod 7) ≠ 0 := by
        intro h0
        have hv0 : Tm v 0 = 0 := by simpa using congrFun h0 0
        have hv1 : Tm v 1 = 0 := by simpa using congrFun h0 1
        have hTv : Tm v = (Tm v 2) • Tm m := by rw [hTm]; funext i; fin_cases i <;> simp [hv0, hv1]
        set c2 := Tm v 2
        have hv_eq : v = c2 • m := Tm.injective (by rwa [map_smul])
        have hc0 : c2 ≠ 0 := fun h => hKne0 v hv (by rw [hv_eq, h, zero_smul])
        exact hm_indep v hv c2⁻¹ (by rw [hv_eq, smul_smul, inv_mul_cancel₀ hc0, one_smul])
      constructor
      · intro hvQ
        rw [Submodule.mem_comap] at hvQ; change Tm v ∈ _ at hvQ
        rw [Submodule.mem_span_pair] at hvQ
        rcases hvQ with ⟨a1, a2, ha⟩
        have hxy : (![Tm v 0, Tm v 1] : Fin 2 → ZMod 7) = a1 • stdDir2_7 k := by
          have c0 := congrFun ha 0; have c1 := congrFun ha 1
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
            Matrix.cons_val_one, mul_zero, add_zero] at c0 c1
          funext i; fin_cases i <;> simp [c0, c1]
        have ha1 : a1 ≠ 0 := fun h => hxy_ne (by rw [hxy, h, zero_smul])
        rw [hxy]; exact dir2Idx7_smul k ha1
      · intro hk
        rw [Submodule.mem_comap]; change Tm v ∈ _
        have hr := dir2_7_recon (![Tm v 0, Tm v 1] : Fin 2 → ZMod 7); rw [hk] at hr
        have h0 := congrFun hr 0; have h1 := congrFun hr 1
        simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
        rw [Submodule.mem_span_pair]
        refine ⟨dir2Coord7 ![Tm v 0, Tm v 1], Tm v 2, ?_⟩
        funext i; fin_cases i <;> simp [h0, h1]
    have hfilt_eq : ∀ k : Fin 8, (K.filter fun v => v ∈ Q_k k) =
        K.filter (fun v => dir2Idx7 ![Tm v 0, Tm v 1] = k) := by
      intro k; ext v; simp only [Finset.mem_filter]; constructor
      · rintro ⟨hv, hQ⟩; exact ⟨hv, (hK_uniq v hv k).mp hQ⟩
      · rintro ⟨hv, hk⟩; exact ⟨hv, (hK_uniq v hv k).mpr hk⟩
    simp_rw [hfilt_eq]
    rw [← Finset.card_biUnion]
    · congr 1; ext v; simp
    · intro k1 _ k2 _ hne
      dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro v hv1 hv2
      exact hne ((Finset.mem_filter.mp hv1).2.symm.trans (Finset.mem_filter.mp hv2).2)
  have heven : ∀ k : Fin 8, 2 ∣ (K.filter fun v => v ∈ Q_k k).card := by
    intro k
    by_cases hem : (K.filter fun v => v ∈ Q_k k).Nonempty
    · obtain ⟨u, hu⟩ := hem
      rw [hplane_eq2 (Q_k k) (hQk_dim k) ⟨u, (Finset.mem_filter.mp hu).1, (Finset.mem_filter.mp hu).2⟩]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hem]; simp
  have hdvd9 : 2 ∣ K.card := by
    rw [hK_part_sum]; exact Finset.dvd_sum fun k _ => heven k
  rw [hKcard] at hdvd9; omega

/-- **S_3 Orbit Normalization on `{e1, e2, e3, (a, 0, b)}`**:
If `M` is short-zero-free in `F_7^3` with `6 ≤ M.count` at `e1, e2, e3, (a, 0, b)` (`a, b ∈ {1..6}`),
then `(a, b) ∈ survV2Allowed7`, and there exists `T ∈ GL_3(F_7)` mapping `{e1, e2, e3, (a, 0, b)}`
onto `{e1, e2, e3, (a', 0, b')}` with `(a', b') ∈ {(1, 1), (1, 2), (1, 3)}`. -/
private lemma orbit_S3_normalize7 {M : Multiset (Fin 3 → ZMod 7)} (hszf : IsSZF7 M)
    {a b : ℕ} (ha : 1 ≤ a) (ha6 : a ≤ 6) (hb : 1 ≤ b) (hb6 : b ≤ 6)
    (he1 : 6 ≤ M.count ![1, 0, 0]) (he2 : 6 ≤ M.count ![0, 1, 0]) (he3 : 6 ≤ M.count ![0, 0, 1])
    (hv2 : 6 ≤ M.count ![(a : ZMod 7), 0, (b : ZMod 7)]) :
    ∃ (a' b' : ℕ) (T : (Fin 3 → ZMod 7) ≃ₗ[ZMod 7] (Fin 3 → ZMod 7)),
      ((a' = 1 ∧ b' = 1) ∨ (a' = 1 ∧ b' = 2) ∨ (a' = 1 ∧ b' = 3)) ∧
      ({T ![1, 0, 0], T ![0, 1, 0], T ![0, 0, 1], T ![(a : ZMod 7), 0, (b : ZMod 7)]} : Finset _) =
        {![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![(a' : ZMod 7), 0, (b' : ZMod 7)]} := by
  have hall := survV2_only_15_base3
  simp only [List.all_eq_true, Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hall
  have ha_mem : a ∈ [1, 2, 3, 4, 5, 6] := by
    have : a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 ∨ a = 6 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  have hb_mem : b ∈ [1, 2, 3, 4, 5, 6] := by
    have : b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  have hmem15 : (a, b) ∈ survV2Allowed7 := by
    rcases hall a ha_mem b hb_mem with h | hconf
    · exact h
    · exfalso
      unfold hasBase3Conflict7 at hconf
      rw [List.any_eq_true] at hconf
      obtain ⟨k, hk_mem, hkle⟩ := hconf
      simp only [decide_eq_true_eq] at hkle
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk_mem
      have hconf_k : ∀ k : ℕ, 1 ≤ k → k ≤ 6 → k + (7 - (k * a) % 7) % 7 + (7 - (k * b) % 7) % 7 ≤ 7 → False := by
        intro k hk1 hk6 hk_le
        have h1 : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
        rcases h1 with rfl | rfl | rfl | rfl | rfl | rfl
        · exact checkWit7_sound (q1 := 0) (q2 := 0) (q3 := 0) (pack := 1) hszf ha ha6 hb hb6 he1 he2 he3 hv2 (fun h => absurd (by decide) h) (fun h => absurd (by decide) h) (fun h => absurd (by decide) h) (by simpa [checkWit7] using hk_le)
        · exact checkWit7_sound (q1 := 0) (q2 := 0) (q3 := 0) (pack := 2) hszf ha ha6 hb hb6 he1 he2 he3 hv2 (fun h => absurd (by decide) h) (fun h => absurd (by decide) h) (fun h => absurd (by decide) h) (by simpa [checkWit7] using hk_le)
        · exact checkWit7_sound (q1 := 0) (q2 := 0) (q3 := 0) (pack := 3) hszf ha ha6 hb hb6 he1 he2 he3 hv2 (fun h => absurd (by decide) h) (fun h => absurd (by decide) h) (fun h => absurd (by decide) h) (by simpa [checkWit7] using hk_le)
        · exact checkWit7_sound (q1 := 0) (q2 := 0) (q3 := 0) (pack := 4) hszf ha ha6 hb hb6 he1 he2 he3 hv2 (fun h => absurd (by decide) h) (fun h => absurd (by decide) h) (fun h => absurd (by decide) h) (by simpa [checkWit7] using hk_le)
        · exact checkWit7_sound (q1 := 0) (q2 := 0) (q3 := 0) (pack := 5) hszf ha ha6 hb hb6 he1 he2 he3 hv2 (fun h => absurd (by decide) h) (fun h => absurd (by decide) h) (fun h => absurd (by decide) h) (by simpa [checkWit7] using hk_le)
        · exact checkWit7_sound (q1 := 0) (q2 := 0) (q3 := 0) (pack := 6) hszf ha ha6 hb hb6 he1 he2 he3 hv2 (fun h => absurd (by decide) h) (fun h => absurd (by decide) h) (fun h => absurd (by decide) h) (by simpa [checkWit7] using hk_le)
      have hk_bd : 1 ≤ k ∧ k ≤ 6 := by rcases hk_mem with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
      exact hconf_k k hk_bd.1 hk_bd.2 hkle
  -- Helper: build T ∈ GL_3(F_7) sending (u0, ![0,1,0], u2) -> (e1, e2, e3)
  have mkGL : ∀ (p00 p02 p20 p22 : ZMod 7), p00 * p22 - p02 * p20 ≠ 0 →
      ∃ T : (Fin 3 → ZMod 7) ≃ₗ[ZMod 7] (Fin 3 → ZMod 7),
        ∀ x : Fin 3 → ZMod 7, T x = ![p00 * x 0 + p02 * x 2, x 1, p20 * x 0 + p22 * x 2] := by
    intro p00 p02 p20 p22 hdet
    let inv := (p00 * p22 - p02 * p20)⁻¹
    refine ⟨{
      toFun := fun x => ![p00 * x 0 + p02 * x 2, x 1, p20 * x 0 + p22 * x 2]
      invFun := fun y => ![inv * (p22 * y 0 - p02 * y 2), y 1, inv * (-p20 * y 0 + p00 * y 2)]
      left_inv := fun x => by
        funext i; fin_cases i
        · change inv * (p22 * (p00 * x 0 + p02 * x 2) - p02 * (p20 * x 0 + p22 * x 2)) = x 0
          calc inv * (p22 * (p00 * x 0 + p02 * x 2) - p02 * (p20 * x 0 + p22 * x 2))
              = (inv * (p00 * p22 - p02 * p20)) * x 0 := by ring
            _ = x 0 := by dsimp only [inv]; rw [inv_mul_cancel₀ hdet, one_mul]
        · rfl
        · change inv * (-p20 * (p00 * x 0 + p02 * x 2) + p00 * (p20 * x 0 + p22 * x 2)) = x 2
          calc inv * (-p20 * (p00 * x 0 + p02 * x 2) + p00 * (p20 * x 0 + p22 * x 2))
              = (inv * (p00 * p22 - p02 * p20)) * x 2 := by ring
            _ = x 2 := by dsimp only [inv]; rw [inv_mul_cancel₀ hdet, one_mul]
      right_inv := fun y => by
        funext i; fin_cases i
        · change p00 * (inv * (p22 * y 0 - p02 * y 2)) + p02 * (inv * (-p20 * y 0 + p00 * y 2)) = y 0
          calc p00 * (inv * (p22 * y 0 - p02 * y 2)) + p02 * (inv * (-p20 * y 0 + p00 * y 2))
              = (inv * (p00 * p22 - p02 * p20)) * y 0 := by ring
            _ = y 0 := by dsimp only [inv]; rw [inv_mul_cancel₀ hdet, one_mul]
        · rfl
        · change p20 * (inv * (p22 * y 0 - p02 * y 2)) + p22 * (inv * (-p20 * y 0 + p00 * y 2)) = y 2
          calc p20 * (inv * (p22 * y 0 - p02 * y 2)) + p22 * (inv * (-p20 * y 0 + p00 * y 2))
              = (inv * (p00 * p22 - p02 * p20)) * y 2 := by ring
            _ = y 2 := by dsimp only [inv]; rw [inv_mul_cancel₀ hdet, one_mul]
      map_add' := fun x y => by funext i; fin_cases i <;> simp <;> ring
      map_smul' := fun r x => by funext i; fin_cases i <;> simp <;> ring }, fun _ => rfl⟩
  simp only [survV2Allowed7, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem15
  rcases hmem15 with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨1, 1, LinearEquiv.refl _ _, Or.inl ⟨rfl, rfl⟩, by simp⟩
  · obtain ⟨T, hT⟩ := mkGL 1 0 1 1 (by decide)
    exact ⟨1, 1, T, Or.inl ⟨rfl, rfl⟩, by simp only [hT]; decide⟩
  · obtain ⟨T, hT⟩ := mkGL 0 1 1 1 (by decide)
    exact ⟨1, 1, T, Or.inl ⟨rfl, rfl⟩, by simp only [hT]; decide⟩
  · exact ⟨1, 2, LinearEquiv.refl _ _, Or.inr (Or.inl ⟨rfl, rfl⟩), by simp⟩
  · obtain ⟨T, hT⟩ := mkGL 1 0 2 1 (by decide)
    exact ⟨1, 2, T, Or.inr (Or.inl ⟨rfl, rfl⟩), by simp only [hT]; decide⟩
  · obtain ⟨T, hT⟩ := mkGL 0 1 1 0 (by decide)
    exact ⟨1, 2, T, Or.inr (Or.inl ⟨rfl, rfl⟩), by simp only [hT]; decide⟩
  · obtain ⟨T, hT⟩ := mkGL 1 1 0 2 (by decide)
    exact ⟨1, 2, T, Or.inr (Or.inl ⟨rfl, rfl⟩), by simp only [hT]; decide⟩
  · obtain ⟨T, hT⟩ := mkGL 1 1 2 0 (by decide)
    exact ⟨1, 2, T, Or.inr (Or.inl ⟨rfl, rfl⟩), by simp only [hT]; decide⟩
  · obtain ⟨T, hT⟩ := mkGL 0 1 1 2 (by decide)
    exact ⟨1, 2, T, Or.inr (Or.inl ⟨rfl, rfl⟩), by simp only [hT]; decide⟩
  · exact ⟨1, 3, LinearEquiv.refl _ _, Or.inr (Or.inr ⟨rfl, rfl⟩), by simp⟩
  · obtain ⟨T, hT⟩ := mkGL 1 0 3 1 (by decide)
    exact ⟨1, 3, T, Or.inr (Or.inr ⟨rfl, rfl⟩), by simp only [hT]; decide⟩
  · obtain ⟨T, hT⟩ := mkGL 1 1 0 3 (by decide)
    exact ⟨1, 3, T, Or.inr (Or.inr ⟨rfl, rfl⟩), by simp only [hT]; decide⟩
  · obtain ⟨T, hT⟩ := mkGL 0 1 1 0 (by decide)
    exact ⟨1, 3, T, Or.inr (Or.inr ⟨rfl, rfl⟩), by simp only [hT]; decide⟩
  · obtain ⟨T, hT⟩ := mkGL 0 1 1 3 (by decide)
    exact ⟨1, 3, T, Or.inr (Or.inr ⟨rfl, rfl⟩), by simp only [hT]; decide⟩
  · obtain ⟨T, hT⟩ := mkGL 1 1 3 0 (by decide)
    exact ⟨1, 3, T, Or.inr (Or.inr ⟨rfl, rfl⟩), by simp only [hT]; decide⟩

private def projXY7 (v : Fin 3 → ZMod 7) : Fin 2 → ZMod 7 := ![v 0, v 1]

private def liftPlane7 (k : Fin 8) : (Fin 2 → ZMod 7) →ₗ[ZMod 7] (Fin 3 → ZMod 7) where
  toFun u := ![u 0 * stdDir2_7 k 0, u 0 * stdDir2_7 k 1, u 1]
  map_add' u v := by funext i; fin_cases i <;> simp [add_mul]
  map_smul' c u := by funext i; fin_cases i <;> simp [mul_assoc]

private lemma liftPlane7_inj (k : Fin 8) : Function.Injective (liftPlane7 k) := by
  intro u v h
  have h0 := congrFun h 0; have h1 := congrFun h 1; have h2 := congrFun h 2
  simp only [liftPlane7, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at h0 h1 h2
  funext i; fin_cases i
  · fin_cases k <;> simp [stdDir2_7] at h0 h1 <;> assumption
  · exact h2

private def unliftPlane7 (v : Fin 3 → ZMod 7) : Fin 2 → ZMod 7 :=
  ![dir2Coord7 (projXY7 v), v 2]

private lemma liftPlane7_unliftPlane7 {k : Fin 8} {v : Fin 3 → ZMod 7}
    (hv : projXY7 v = 0 ∨ dir2Idx7 (projXY7 v) = k) :
    liftPlane7 k (unliftPlane7 v) = v := by
  rcases hv with h0 | hk
  · have hv0 : v 0 = 0 := by simpa [projXY7] using congrFun h0 0
    have hv1 : v 1 = 0 := by simpa [projXY7] using congrFun h0 1
    funext i; fin_cases i <;> simp [liftPlane7, unliftPlane7, projXY7, dir2Coord7, hv0, hv1]
  · have hr := dir2_7_recon (projXY7 v); rw [hk] at hr
    have h0 := congrFun hr 0; have h1 := congrFun hr 1
    simp only [Pi.smul_apply, smul_eq_mul] at h0 h1
    funext i; fin_cases i
    · simpa [liftPlane7, unliftPlane7, projXY7] using h0
    · simpa [liftPlane7, unliftPlane7, projXY7] using h1
    · simp [liftPlane7, unliftPlane7]

private lemma exists_linearEquiv_basis3_7 {v0 v1 v2 : Fin 3 → ZMod 7}
    (hli : LinearIndependent (ZMod 7) ![v0, v1, v2]) :
    ∃ T : (Fin 3 → ZMod 7) ≃ₗ[ZMod 7] (Fin 3 → ZMod 7),
      T v0 = ![1, 0, 0] ∧ T v1 = ![0, 1, 0] ∧ T v2 = ![0, 0, 1] := by
  let b := basisOfLinearIndependentOfCardEqFinrank hli (by simp)
  refine ⟨b.equivFun, ?_, ?_, ?_⟩
  · have h0 : b 0 = v0 := by simp [b]
    funext i; rw [← h0, b.equivFun_self]; fin_cases i <;> decide
  · have h1 : b 1 = v1 := by simp [b]
    funext i; rw [← h1, b.equivFun_self]; fin_cases i <;> decide
  · have h2 : b 2 = v2 := by simp [b]
    funext i; rw [← h2, b.equivFun_self]; fin_cases i <;> decide

private lemma exists_linearEquiv_send_to_e2_7 {v0 : Fin 3 → ZMod 7} (hv0 : v0 ≠ 0) :
    ∃ T : (Fin 3 → ZMod 7) ≃ₗ[ZMod 7] (Fin 3 → ZMod 7), T v0 = ![0, 0, 1] := by
  have hne : v0 0 ≠ 0 ∨ v0 1 ≠ 0 ∨ v0 2 ≠ 0 := by
    by_contra h; push Not at h; exact hv0 (by funext i; fin_cases i <;> simp [h])
  obtain ⟨u, w, hli3⟩ : ∃ u w : Fin 3 → ZMod 7, LinearIndependent (ZMod 7) ![u, w, v0] := by
    rcases hne with h0 | h1 | h2
    · refine ⟨![0, 1, 0], ![0, 0, 1], ?_⟩
      rw [Fintype.linearIndependent_iff]; intro g hg i
      have c0 := congrFun hg 0; have c1 := congrFun hg 1; have c2 := congrFun hg 2
      simp only [Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons, mul_zero, zero_add, add_zero, mul_one, Pi.zero_apply] at c0 c1 c2
      have hg2 : g 2 = 0 := (mul_eq_zero.mp c0).resolve_right h0
      have hg0 : g 0 = 0 := by simpa [hg2] using c1
      have hg1 : g 1 = 0 := by simpa [hg2] using c2
      fin_cases i <;> assumption
    · refine ⟨![1, 0, 0], ![0, 0, 1], ?_⟩
      rw [Fintype.linearIndependent_iff]; intro g hg i
      have c0 := congrFun hg 0; have c1 := congrFun hg 1; have c2 := congrFun hg 2
      simp only [Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons, mul_zero, zero_add, add_zero, mul_one, Pi.zero_apply] at c0 c1 c2
      have hg2 : g 2 = 0 := (mul_eq_zero.mp c1).resolve_right h1
      have hg0 : g 0 = 0 := by simpa [hg2] using c0
      have hg1 : g 1 = 0 := by simpa [hg2] using c2
      fin_cases i <;> assumption
    · refine ⟨![1, 0, 0], ![0, 1, 0], ?_⟩
      rw [Fintype.linearIndependent_iff]; intro g hg i
      have c0 := congrFun hg 0; have c1 := congrFun hg 1; have c2 := congrFun hg 2
      simp only [Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons, mul_zero, zero_add, add_zero, mul_one, Pi.zero_apply] at c0 c1 c2
      have hg2 : g 2 = 0 := (mul_eq_zero.mp c2).resolve_right h2
      have hg0 : g 0 = 0 := by simpa [hg2] using c0
      have hg1 : g 1 = 0 := by simpa [hg2] using c1
      fin_cases i <;> assumption
  obtain ⟨T, _, _, hT2⟩ := exists_linearEquiv_basis3_7 hli3
  exact ⟨T, hT2⟩

/-- **Main Theorem (`η(C_7^3) ≤ 94`)**:
Every sequence of length `94` over `C_7^3` contains a nonempty zero-sum subsequence of length `≤ 7`. -/
theorem hasBoundedZeroSum_seven_cube_94 (S : Fin 94 → (Fin 3 → ZMod 7)) :
    HasBoundedZeroSum 7 S := by
  by_contra hno
  let M0 : Multiset (Fin 3 → ZMod 7) := (Finset.univ : Finset (Fin 94)).val.map S
  have hM0_card : M0.card = 94 := by simp [M0]
  have hM0_szf : IsSZF7 M0 := by
    intro N hN h1 h7 hsum
    obtain ⟨Ival, hIval, hImap⟩ := multiset_exists_le_of_le_map hN
    have hInodup : Ival.Nodup := Multiset.nodup_of_le hIval (Finset.univ : Finset (Fin 94)).nodup
    let I : Finset (Fin 94) := ⟨Ival, hInodup⟩
    have hIcard : I.card = N.card := by
      have := congrArg Multiset.card hImap; simpa [I] using this
    have hIsum : ∑ i ∈ I, S i = 0 := by
      change (Ival.map S).sum = 0; rw [hImap, hsum]
    exact hno ⟨I, Finset.card_pos.mp (by omega), by omega, hIsum⟩
  -- For any nonzero v ∈ F_7^3, define line weight w(v) = |(M0.filter (∈ span{v}))|
  let lineWt (v : Fin 3 → ZMod 7) : ℕ :=
    (M0.filter fun x => ∃ c : ZMod 7, x = c • v).card
  have hne0_M0 : ∀ x ∈ M0, x ≠ 0 := fun x hx h0 => by
    subst h0; exact hM0_szf {0} (Multiset.singleton_le.mpr hx) (by simp) (by simp) (by simp)
  have hline_le6 : ∀ v : Fin 3 → ZMod 7, v ≠ 0 → lineWt v ≤ 6 := by
    intro v hv0
    obtain ⟨T, hTv⟩ := exists_linearEquiv_send_to_e2_7 hv0
    let M' := M0.map T
    have hM'_szf : IsSZF7 M' := isSZF7_map_addEquiv T.toAddEquiv hM0_szf
    let Mline := M'.filter (fun x => projXY7 x = 0)
    have hcard_eq : lineWt v = Mline.card := by
      change (M0.filter fun x => ∃ c : ZMod 7, x = c • v).card = ((M0.map T).filter fun x => projXY7 x = 0).card
      conv_rhs => rw [Multiset.filter_map, Multiset.card_map]
      congr 1; apply Multiset.filter_congr; intro x _
      constructor
      · rintro ⟨c, rfl⟩; change projXY7 (T (c • v)) = 0; rw [map_smul, hTv]; funext i; fin_cases i <;> simp [projXY7]
      · intro hxy
        have h0 : T x 0 = 0 := by simpa [projXY7] using congrFun hxy 0
        have h1 : T x 1 = 0 := by simpa [projXY7] using congrFun hxy 1
        refine ⟨T x 2, T.injective ?_⟩
        rw [map_smul, hTv]; funext i; fin_cases i <;> simp [h0, h1]
    rw [hcard_eq]
    let Cz := Mline.map (fun x => x 2)
    have hlift : Cz.map (fun c : ZMod 7 => ![0, 0, c]) = Mline := by
      dsimp only [Cz]; rw [Multiset.map_map]
      conv_rhs => rw [← Multiset.map_id' Mline]
      apply Multiset.map_congr rfl; intro x hx
      have hxy := (Multiset.mem_filter.mp hx).2
      have h0 : x 0 = 0 := by simpa [projXY7] using congrFun hxy 0
      have h1 : x 1 = 0 := by simpa [projXY7] using congrFun hxy 1
      funext i; fin_cases i <;> simp [h0, h1]
    let f : ZMod 7 →+ (Fin 3 → ZMod 7) :=
      { toFun := fun c => ![0, 0, c]
        map_zero' := by funext i; fin_cases i <;> simp
        map_add' := fun a b => by funext i; fin_cases i <;> simp }
    have hCz_szf : IsSZF7 Cz :=
      isSZF7_of_map_inj f (fun a b h => by simpa [f] using congrFun h 2)
        (by change IsSZF7 (Cz.map fun c => ![0, 0, c]); rw [hlift]; exact isSZF7_of_le (Multiset.filter_le _ M') hM'_szf)
    simpa [Cz] using zmod7_multiset_card_le_six hCz_szf
  -- Pick heaviest vector v0 ∈ M0 maximizing lineWt v0!
  have hM0_ne : M0.toFinset.Nonempty := by
    rw [Multiset.toFinset_nonempty]
    intro h0; rw [h0] at hM0_card; simp at hM0_card
  obtain ⟨v0, hv0_mem, hv0_max⟩ := Finset.exists_max_image M0.toFinset lineWt hM0_ne
  have hv0_ne0 : v0 ≠ 0 := hne0_M0 v0 (Multiset.mem_toFinset.mp hv0_mem)
  set m := lineWt v0
  have hm_ge1 : 1 ≤ m := by
    have : v0 ∈ M0.filter (fun x => ∃ c : ZMod 7, x = c • v0) :=
      Multiset.mem_filter.mpr ⟨Multiset.mem_toFinset.mp hv0_mem, 1, by simp⟩
    exact Multiset.card_pos.mpr (fun h0 => by rw [h0] at this; simp at this)
  have hm_le6 : m ≤ 6 := hline_le6 v0 hv0_ne0
  have hall_line_le : ∀ w : Fin 3 → ZMod 7, w ≠ 0 → lineWt w ≤ m := by
    intro w hw0
    by_cases hem : (M0.filter fun x => ∃ c : ZMod 7, x = c • w).card = 0
    · have : lineWt w = 0 := hem; omega
    · obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero (show (M0.filter fun x => ∃ c : ZMod 7, x = c • w) ≠ 0 from fun h0 => hem (by rw [h0]; simp))
      obtain ⟨hxM, c, rfl⟩ := Multiset.mem_filter.mp hx
      have hc0 : c ≠ 0 := fun h0 => hne0_M0 _ hxM (by simp [h0])
      have heq : lineWt w = lineWt (c • w) := by
        dsimp only [lineWt]; congr 1; apply Multiset.filter_congr; intro y _
        constructor
        · rintro ⟨d, rfl⟩; exact ⟨d * c⁻¹, by rw [smul_smul, mul_assoc, inv_mul_cancel₀ hc0, mul_one]⟩
        · rintro ⟨d, rfl⟩; exact ⟨d * c, by rw [smul_smul]⟩
      rw [heq]; exact hv0_max (c • w) (Multiset.mem_toFinset.mpr hxM)
  -- Move v0 -> ![0, 0, 1] via GL_3(F_7)!
  obtain ⟨T0, hT0v⟩ := exists_linearEquiv_send_to_e2_7 hv0_ne0
  let M := M0.map T0
  have hM_card : M.card = 94 := by simp [M, hM0_card]
  have hM_szf : IsSZF7 M := isSZF7_map_addEquiv T0.toAddEquiv hM0_szf
  let M_axis := M.filter (fun x => projXY7 x = 0)
  let M_slice (k : Fin 8) := M.filter (fun x => projXY7 x ≠ 0 ∧ dir2Idx7 (projXY7 x) = k)
  let M_plane (k : Fin 8) := M_axis + M_slice k
  have hM_axis_card : M_axis.card = m := by
    dsimp only [M_axis, M, m, lineWt]
    rw [Multiset.filter_map, Multiset.card_map]
    congr 1; apply Multiset.filter_congr; intro x _
    constructor
    · intro hxy
      have h0 : T0 x 0 = 0 := by simpa [projXY7] using congrFun hxy 0
      have h1 : T0 x 1 = 0 := by simpa [projXY7] using congrFun hxy 1
      refine ⟨T0 x 2, T0.injective ?_⟩
      rw [map_smul, hT0v]; funext i; fin_cases i <;> simp [h0, h1]
    · rintro ⟨c, rfl⟩; simp only [Function.comp, map_smul, hT0v]; funext i; fin_cases i <;> simp [projXY7]
  have hM_part : M = M_axis + ∑ k : Fin 8, M_slice k := by
    ext x; rw [Multiset.count_add, Multiset.count_sum']
    by_cases hxy : projXY7 x = 0
    · rw [Finset.sum_eq_zero]
      · simp [M_axis, hxy]
      · intro k _; simp [M_slice, hxy]
    · rw [Finset.sum_eq_single (dir2Idx7 (projXY7 x))]
      · simp [M_axis, M_slice, hxy]
      · intro k _ hk; simp [M_slice, hxy, Ne.symm hk]
      · intro h; exact absurd (Finset.mem_univ _) h
  have hM_card_sum : 94 = m + ∑ k : Fin 8, (M_slice k).card := by
    have := congrArg Multiset.card hM_part
    rw [hM_card, Multiset.card_add, hM_axis_card, Multiset.card_sum] at this; exact this
  -- Unlift each M_plane k to a 2D multiset P2D k on F_7^2!
  let P2D (k : Fin 8) : Multiset (Fin 2 → ZMod 7) := (M_plane k).map unliftPlane7
  have hP2D_lift : ∀ k : Fin 8, (P2D k).map (liftPlane7 k) = M_plane k := by
    intro k; dsimp only [P2D]; rw [Multiset.map_map]
    conv_rhs => rw [← Multiset.map_id' (M_plane k)]
    apply Multiset.map_congr rfl; intro x hx
    rcases Multiset.mem_add.mp hx with hax | hsl
    · exact liftPlane7_unliftPlane7 (Or.inl (Multiset.mem_filter.mp hax).2)
    · exact liftPlane7_unliftPlane7 (Or.inr (Multiset.mem_filter.mp hsl).2.2)
  have hP2D_szf : ∀ k : Fin 8, IsSZF7 (P2D k) := by
    intro k
    refine isSZF7_of_map_inj (liftPlane7 k).toAddMonoidHom (liftPlane7_inj k) ?_
    change IsSZF7 ((P2D k).map (liftPlane7 k)); rw [hP2D_lift k]
    have hle : M_plane k ≤ M := by
      rw [hM_part]
      exact Multiset.add_le_add_left (Finset.single_le_sum (fun _ _ => Multiset.zero_le _) (Finset.mem_univ k))
    exact isSZF7_of_le hle hM_szf
  have hP2D_card : ∀ k : Fin 8, (P2D k).card = m + (M_slice k).card := by
    intro k; simp [P2D, M_plane, hM_axis_card]
  have hP2D_line_le : ∀ k : Fin 8, ∀ j : Fin 8, ((P2D k).filter fun u => dir2Idx7 u = j).card ≤ m := by
    intro k j
    let w3 : Fin 3 → ZMod 7 := T0.symm (liftPlane7 k (stdDir2_7 j))
    have hw3_ne : w3 ≠ 0 := by
      intro h0
      have h1 : liftPlane7 k (stdDir2_7 j) = 0 := by simpa [w3] using congrArg T0 h0
      have h2 : stdDir2_7 j = 0 := liftPlane7_inj k (by simpa using h1)
      revert h2; fin_cases j <;> decide
    have hle : ((P2D k).filter fun u => dir2Idx7 u = j).card ≤ lineWt w3 := by
      have h1 : (((P2D k).filter fun u => dir2Idx7 u = j).map (liftPlane7 k)).card ≤
          (M.filter fun x => ∃ c : ZMod 7, x = c • liftPlane7 k (stdDir2_7 j)).card := by
        apply Multiset.card_le_card
        have hsub : ((P2D k).filter fun u => dir2Idx7 u = j).map (liftPlane7 k) ≤
            (M_plane k).filter (fun x => ∃ c : ZMod 7, x = c • liftPlane7 k (stdDir2_7 j)) := by
          conv_rhs => rw [← hP2D_lift k, Multiset.filter_map]
          apply Multiset.map_le_map; apply multiset_filter_le_of_imp
          intro u _ huj; exact ⟨dir2Coord7 u, by rw [← map_smul, ← huj, dir2_7_recon u]⟩
        have hpm : M_plane k ≤ M := by
          rw [hM_part]
          exact Multiset.add_le_add_left (Finset.single_le_sum (fun _ _ => Multiset.zero_le _) (Finset.mem_univ k))
        exact hsub.trans (Multiset.filter_le_filter _ hpm)
      rw [Multiset.card_map] at h1
      have h2 : (M.filter fun x => ∃ c : ZMod 7, x = c • liftPlane7 k (stdDir2_7 j)).card = lineWt w3 := by
        dsimp only [M, lineWt, w3]; rw [Multiset.filter_map, Multiset.card_map]
        congr 1; apply Multiset.filter_congr; intro x _
        constructor
        · rintro ⟨c, hc⟩; refine ⟨c, T0.injective ?_⟩; rw [hc, map_smul, T0.apply_symm_apply]
        · rintro ⟨c, rfl⟩; exact ⟨c, by rw [map_smul, T0.apply_symm_apply]⟩
      omega
    exact hle.trans (hall_line_le w3 hw3_ne)
  -- Rule out m <= 5 immediately using plane2D7_card_bound_m12345!
  by_cases hm6 : m ≤ 5
  · have hslice_le : ∀ k : Fin 8, (M_slice k).card ≤ (if m = 1 then 8 else m + 10) - m := by
      intro k
      have h1 := plane2D7_card_bound_m12345 (hP2D_szf k) hm_ge1 hm6 (hP2D_line_le k)
      rw [hP2D_card k] at h1; omega
    have hsum_le : ∑ k : Fin 8, (M_slice k).card ≤ 8 * ((if m = 1 then 8 else m + 10) - m) := by
      calc _ ≤ ∑ _k : Fin 8, ((if m = 1 then 8 else m + 10) - m) := Finset.sum_le_sum fun k _ => hslice_le k
        _ = 8 * _ := by simp
    split_ifs at hsum_le <;> omega
  -- So m = 6!
  have hm_eq6 : m = 6 := by omega
  -- Line 0 in M (M_axis) has card 6, so M_axis = replicate 6 (g • ![0, 0, 1])!
  have haxis_rep : ∃ g : ZMod 7, g ≠ 0 ∧ M_axis = Multiset.replicate 6 (![0, 0, g]) := by
    let Cz := M_axis.map (fun x => x 2)
    have hlift : Cz.map (fun c : ZMod 7 => ![0, 0, c]) = M_axis := by
      dsimp only [Cz]; rw [Multiset.map_map]
      conv_rhs => rw [← Multiset.map_id' M_axis]
      apply Multiset.map_congr rfl; intro x hx
      have hxy := (Multiset.mem_filter.mp hx).2
      have h0 : x 0 = 0 := by simpa [projXY7] using congrFun hxy 0
      have h1 : x 1 = 0 := by simpa [projXY7] using congrFun hxy 1
      funext i; fin_cases i <;> simp [h0, h1]
    let f : ZMod 7 →+ (Fin 3 → ZMod 7) :=
      { toFun := fun c => ![0, 0, c]
        map_zero' := by funext i; fin_cases i <;> simp
        map_add' := fun a b => by funext i; fin_cases i <;> simp }
    have hCz_szf : IsSZF7 Cz :=
      isSZF7_of_map_inj f (fun a b h => by simpa [f] using congrFun h 2)
        (by change IsSZF7 (Cz.map fun c => ![0, 0, c]); rw [hlift]
            exact isSZF7_of_le (Multiset.filter_le _ M) hM_szf)
    obtain ⟨g, hg0, hCz_eq⟩ := zmod7_card6_eq_replicate hCz_szf (by simp [Cz, hM_axis_card, hm_eq6])
    refine ⟨g, hg0, ?_⟩
    rw [← hlift, hCz_eq, Multiset.map_replicate]
  obtain ⟨g, hg0, haxis_eq⟩ := haxis_rep
  -- Rescale M by g⁻¹ so M_axis = replicate 6 ![0, 0, 1]!
  let Mg := M.map (g⁻¹ • ·)
  have hMg_szf : IsSZF7 Mg :=
    isSZF7_map_addEquiv (LinearEquiv.smulOfUnit (Units.mk0 g⁻¹ (inv_ne_zero hg0))).toAddEquiv hM_szf
  -- Apply plane2D7_mult6_struct to each of the 8 planes of Mg!
  have hP2Dg : ∀ k : Fin 8,
      let P := (P2D k).map (g⁻¹ • ·)
      let Poff := P.filter (fun u => dir2Idx7 u ≠ 0)
      Poff.card = (M_slice k).card ∧
      (M_slice k).card ≤ 12 ∧
      ((M_slice k).card = 11 → ∃ x : Fin 3 → ZMod 7, projXY7 x ≠ 0 ∧ dir2Idx7 (projXY7 x) = k ∧
        6 ≤ Mg.count x) ∧
      ((M_slice k).card = 12 → ∃ x₁ x₂ : Fin 3 → ZMod 7,
        projXY7 x₁ ≠ 0 ∧ dir2Idx7 (projXY7 x₁) = k ∧
        projXY7 x₂ ≠ 0 ∧ dir2Idx7 (projXY7 x₂) = k ∧
        (∀ c : ZMod 7, x₁ ≠ c • x₂) ∧ 6 ≤ Mg.count x₁ ∧ 6 ≤ Mg.count x₂) := by
    intro k P Poff
    have hP_szf : IsSZF7 P :=
      isSZF7_map_addEquiv (LinearEquiv.smulOfUnit (Units.mk0 g⁻¹ (inv_ne_zero hg0))).toAddEquiv (hP2D_szf k)
    have h06 : Multiset.replicate 6 (![0, 1] : Fin 2 → ZMod 7) ≤ P := by
      have hax_le : M_axis ≤ M_plane k := Multiset.le_add_right _ _
      have hmap := Multiset.map_le_map (f := fun x => g⁻¹ • unliftPlane7 x) hax_le
      have h1 : M_axis.map (fun x => g⁻¹ • unliftPlane7 x) = Multiset.replicate 6 ![0, 1] := by
        rw [haxis_eq, Multiset.map_replicate]
        congr 1; funext i; fin_cases i <;> simp [unliftPlane7, projXY7, dir2Coord7, inv_mul_cancel₀ hg0]
      rw [h1] at hmap
      simpa [P, P2D, Multiset.map_map] using hmap
    have hPoff_card : Poff.card = (M_slice k).card := by
      have h1 : P.filter (fun u => dir2Idx7 u = 0) = Multiset.replicate 6 ![0, 1] := by
        have hle1 : Multiset.replicate 6 (![0, 1] : Fin 2 → ZMod 7) ≤ P.filter (fun u => dir2Idx7 u = 0) := by
          have h := Multiset.filter_le_filter (fun u => dir2Idx7 u = 0) h06
          have h2 : (Multiset.replicate 6 (![0, 1] : Fin 2 → ZMod 7)).filter (fun u => dir2Idx7 u = 0) =
              Multiset.replicate 6 ![0, 1] :=
            Multiset.filter_eq_self.mpr fun v hv => by rw [Multiset.eq_of_mem_replicate hv]; simp [dir2Idx7]
          rwa [h2] at h
        have hle6 : (P.filter fun u => dir2Idx7 u = 0).card ≤ 6 := by
          have := plane2D7_line_decomp P hP_szf
          rcases this with ⟨pats, hp_le, hp_len, _⟩
          rw [← hp_len 0]; exact (hp_le 0).1
        exact (Multiset.eq_of_le_of_card_le hle1 (by simp; omega)).symm
      have hsplit := Multiset.filter_add_not (fun u => dir2Idx7 u = 0) P
      have hc := congrArg Multiset.card hsplit
      rw [h1, Multiset.card_add, Multiset.card_replicate] at hc
      have hPc : P.card = 6 + (M_slice k).card := by simp [P, hP2D_card k, hm_eq6]
      change (P.filter fun u => ¬ dir2Idx7 u = 0).card = (M_slice k).card
      omega
    obtain ⟨h12, h11_ex, h12_ex⟩ := plane2D7_mult6_struct hP_szf h06
    change Poff.card ≤ 12 at h12
    change Poff.card = 11 → _ at h11_ex
    change Poff.card = 12 → _ at h12_ex
    have hlift_count : ∀ v : Fin 2 → ZMod 7, dir2Idx7 v ≠ 0 → Multiset.replicate 6 v ≤ Poff →
        projXY7 (liftPlane7 k v) ≠ 0 ∧ dir2Idx7 (projXY7 (liftPlane7 k v)) = k ∧
        6 ≤ Mg.count (liftPlane7 k v) := by
      intro v hv0 hv6
      have hv0_ne : v 0 ≠ 0 := fun h => hv0 (by simp [dir2Idx7, h])
      have hpxy : projXY7 (liftPlane7 k v) = v 0 • stdDir2_7 k := by
        funext i; fin_cases i <;> simp [projXY7, liftPlane7]
      have hpxy_ne : projXY7 (liftPlane7 k v) ≠ 0 := by
        rw [hpxy]; intro h0; have := congrArg dir2Coord7 h0
        rw [dir2Coord7_smul] at this; exact hv0_ne (by simpa [dir2Coord7] using this)
      have hpxy_idx : dir2Idx7 (projXY7 (liftPlane7 k v)) = k := by
        rw [hpxy]; exact dir2Idx7_smul k hv0_ne
      have hrep_Mg : Multiset.replicate 6 (liftPlane7 k v) ≤ Mg := by
        have h1 := Multiset.map_le_map (f := liftPlane7 k) (hv6.trans (Multiset.filter_le _ P))
        rw [Multiset.map_replicate] at h1
        have hP_lift : P.map (liftPlane7 k) = (M_plane k).map (g⁻¹ • ·) := by
          change ((P2D k).map (g⁻¹ • ·)).map (liftPlane7 k) = (M_plane k).map (g⁻¹ • ·)
          conv_lhs => rw [Multiset.map_map]
          conv_rhs => rw [← hP2D_lift k, Multiset.map_map]
          apply Multiset.map_congr rfl; intro u _; simp [Function.comp, map_smul]
        rw [hP_lift] at h1
        have hpm : M_plane k ≤ M := by
          rw [hM_part]
          exact Multiset.add_le_add_left (Finset.single_le_sum (fun _ _ => Multiset.zero_le _) (Finset.mem_univ k))
        exact h1.trans (Multiset.map_le_map hpm)
      exact ⟨hpxy_ne, hpxy_idx, by simpa using Multiset.le_iff_count.mp hrep_Mg (liftPlane7 k v)⟩
    refine ⟨hPoff_card, by omega, ?_, ?_⟩
    · intro h11
      obtain ⟨v₁, hv₁0, hv₁6⟩ := h11_ex (by omega)
      exact ⟨liftPlane7 k v₁, hlift_count v₁ hv₁0 hv₁6⟩
    · intro h12'
      obtain ⟨v₁, v₂, hv₁0, hv₂0, hv12, hv₁6, hv₂6⟩ := h12_ex (by omega)
      obtain ⟨h1a, h1b, h1c⟩ := hlift_count v₁ hv₁0 hv₁6
      obtain ⟨h2a, h2b, h2c⟩ := hlift_count v₂ hv₂0 hv₂6
      refine ⟨liftPlane7 k v₁, liftPlane7 k v₂, h1a, h1b, h2a, h2b, ?_, h1c, h2c⟩
      intro c heq
      have hv_eq : v₁ = c • v₂ := liftPlane7_inj k (by simpa [map_smul] using heq)
      have hc0 : c ≠ 0 := fun h0 => hv₁0 (by simp [hv_eq, h0, dir2Idx7])
      have hr2 := dir2_7_recon v₂
      have hc2 : dir2Coord7 v₂ ≠ 0 := fun h0 => by
        rw [h0, zero_smul] at hr2; exact hv₂0 (by simp [← hr2, dir2Idx7])
      have hidx_eq : dir2Idx7 v₁ = dir2Idx7 v₂ := by conv_lhs => rw [hv_eq, ← hr2, smul_smul]; exact dir2Idx7_smul (dir2Idx7 v₂) (mul_ne_zero hc0 hc2)
      exact hv12 hidx_eq
  -- Collect ALL distinct mult-6 vectors in Mg into K!
  let K_all : Finset (Fin 3 → ZMod 7) := Mg.toFinset.filter (fun x => 6 ≤ Mg.count x)
  have hKall_ne0 : ∀ x ∈ K_all, x ≠ 0 := fun x hx h0 => by
    subst h0
    have h6 := (Finset.mem_filter.mp hx).2
    have hmem : (0 : Fin 3 → ZMod 7) ∈ Mg := Multiset.count_pos.mp (by omega)
    exact hMg_szf {0} (Multiset.singleton_le.mpr hmem) (by simp) (by simp) (by simp)
  -- No two distinct vectors in K_all are scalar multiples (else their line has weight >= 12 > 6!)
  have hKall_lines : ∀ u ∈ K_all, ∀ v ∈ K_all, u ≠ v → ∀ c : ZMod 7, u ≠ c • v := by
    intro u hu v hv huv c hucv
    have hu6 := (Finset.mem_filter.mp hu).2
    have hv6 := (Finset.mem_filter.mp hv).2
    have hrep_uv : Multiset.replicate 6 u + Multiset.replicate 6 v ≤ Mg := by
      rw [Multiset.le_iff_count]; intro x; simp only [Multiset.count_add, Multiset.count_replicate]
      by_cases h1 : u = x <;> by_cases h2 : v = x
      · exact absurd (h1.trans h2.symm) huv
      · subst h1; simp [h2]; omega
      · subst h2; simp [h1]; omega
      · simp [h1, h2]
    -- Pull back to M0 and bound line weight <= 6!
    have hv0 : v ≠ 0 := hKall_ne0 v hv
    let v_orig := T0.symm (g • v)
    have hv_orig_ne : v_orig ≠ 0 := fun h0 => by
      have : g • v = 0 := by simpa [v_orig] using congrArg T0 h0
      exact hv0 ((smul_eq_zero.mp this).resolve_left hg0)
    have h12 : 12 ≤ lineWt v_orig := by
      have hcard_eq : lineWt v_orig = (Mg.filter fun x => ∃ d : ZMod 7, x = d • v).card := by
        change (M0.filter fun x => ∃ c : ZMod 7, x = c • v_orig).card =
          (((M0.map T0).map (g⁻¹ • ·)).filter fun x => ∃ d : ZMod 7, x = d • v).card
        conv_rhs => rw [Multiset.map_map, Multiset.filter_map, Multiset.card_map]
        congr 1; apply Multiset.filter_congr; intro x _
        constructor
        · rintro ⟨d, rfl⟩
          refine ⟨d, ?_⟩
          change g⁻¹ • T0 (d • v_orig) = d • v
          dsimp only [v_orig]
          rw [map_smul, T0.apply_symm_apply, smul_smul, smul_smul]
          congr 1; rw [mul_comm g⁻¹ d, mul_assoc, inv_mul_cancel₀ hg0, mul_one]
        · rintro ⟨d, hd⟩
          refine ⟨d, T0.injective ?_⟩
          change g⁻¹ • T0 x = d • v at hd
          have h1 : g • (g⁻¹ • T0 x) = g • (d • v) := congrArg (g • ·) hd
          rw [smul_smul, mul_inv_cancel₀ hg0, one_smul] at h1
          dsimp only [v_orig]
          rw [h1, map_smul, T0.apply_symm_apply, smul_smul, smul_smul, mul_comm]
      rw [hcard_eq]
      have hle := Multiset.filter_le_filter (fun x => ∃ d : ZMod 7, x = d • v) hrep_uv
      have hfilt_eq : (Multiset.replicate 6 u + Multiset.replicate 6 v).filter (fun x => ∃ d : ZMod 7, x = d • v) =
          Multiset.replicate 6 u + Multiset.replicate 6 v := by
        apply Multiset.filter_eq_self.mpr; intro x hx
        rcases Multiset.mem_add.mp hx with h | h
        · rw [Multiset.eq_of_mem_replicate h]; exact ⟨c, hucv⟩
        · rw [Multiset.eq_of_mem_replicate h]; exact ⟨1, by simp⟩
      rw [hfilt_eq] at hle
      have := Multiset.card_le_card hle; simp at this; omega
    have := hline_le6 v_orig hv_orig_ne; omega
  -- Count K_all.card >= 9!
  have he3_in_Kall : (![0, 0, 1] : Fin 3 → ZMod 7) ∈ K_all := by
    have hrep : Multiset.replicate 6 (![0, 0, 1] : Fin 3 → ZMod 7) ≤ Mg := by
      have h1 := Multiset.map_le_map (f := (g⁻¹ • ·)) (Multiset.filter_le (fun x => projXY7 x = 0) M)
      change M_axis.map (g⁻¹ • ·) ≤ Mg at h1
      rw [haxis_eq, Multiset.map_replicate] at h1
      simpa [inv_mul_cancel₀ hg0] using h1
    have h6 : 6 ≤ Mg.count ![0, 0, 1] := by simpa using Multiset.le_iff_count.mp hrep ![0, 0, 1]
    exact Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr (Multiset.count_pos.mp (by omega)), h6⟩
  have hKall_ge9 : 9 ≤ K_all.card := by
    -- Each slice k with card = 12 contributes >= 2 to K_all \ {e3}; card = 11 contributes >= 1!
    have hslice_k : ∀ k : Fin 8,
        ((M_slice k).card - 10 : ℕ) ≤ (K_all.filter fun x => projXY7 x ≠ 0 ∧ dir2Idx7 (projXY7 x) = k).card := by
      intro k
      obtain ⟨_, hle12, h11, h12⟩ := hP2Dg k
      by_cases hc12 : (M_slice k).card = 12
      · obtain ⟨x₁, x₂, h1a, h1b, h2a, h2b, h12_ind, h1c, h2c⟩ := h12 hc12
        have hne12 : x₁ ≠ x₂ := fun h => h12_ind 1 (by simpa using h)
        have hsub : ({x₁, x₂} : Finset _) ⊆ K_all.filter (fun x => projXY7 x ≠ 0 ∧ dir2Idx7 (projXY7 x) = k) := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr (Multiset.count_pos.mp (by omega)), h1c⟩, h1a, h1b⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr (Multiset.count_pos.mp (by omega)), h2c⟩, h2a, h2b⟩
        have := Finset.card_le_card hsub; rw [Finset.card_pair hne12] at this; omega
      · by_cases hc11 : (M_slice k).card = 11
        · obtain ⟨x₁, h1a, h1b, h1c⟩ := h11 hc11
          have hmem : x₁ ∈ K_all.filter (fun x => projXY7 x ≠ 0 ∧ dir2Idx7 (projXY7 x) = k) :=
            Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr (Multiset.count_pos.mp (by omega)), h1c⟩, h1a, h1b⟩
          have := Finset.card_pos.mpr ⟨x₁, hmem⟩; omega
        · omega
    have hsum_excess : 8 ≤ ∑ k : Fin 8, ((M_slice k).card - 10 : ℕ) := by
      have h1 : ∀ k : Fin 8, (M_slice k).card ≤ 10 + ((M_slice k).card - 10) := fun k => by omega
      have h2 : ∑ k : Fin 8, (M_slice k).card ≤ ∑ k : Fin 8, (10 + ((M_slice k).card - 10)) :=
        Finset.sum_le_sum fun k _ => h1 k
      rw [Finset.sum_add_distrib] at h2; simp at h2; omega
    have hdisj_union : (∑ k : Fin 8, (K_all.filter fun x => projXY7 x ≠ 0 ∧ dir2Idx7 (projXY7 x) = k).card) + 1 ≤ K_all.card := by
      have hbi_sub : ((Finset.univ : Finset (Fin 8)).biUnion
          fun k => K_all.filter (fun x => projXY7 x ≠ 0 ∧ dir2Idx7 (projXY7 x) = k)) ⊆ K_all.erase ![0, 0, 1] := by
        intro x hx; rcases Finset.mem_biUnion.mp hx with ⟨k, _, hxk⟩
        obtain ⟨hxK, hpxy, _⟩ := Finset.mem_filter.mp hxk
        exact Finset.mem_erase.mpr ⟨fun h0 => hpxy (by subst h0; funext i; fin_cases i <;> simp [projXY7]), hxK⟩
      have hcard_bi := Finset.card_le_card hbi_sub
      rw [Finset.card_biUnion] at hcard_bi
      · rw [Finset.card_erase_of_mem he3_in_Kall] at hcard_bi
        have hpos : 1 ≤ K_all.card := Finset.card_pos.mpr ⟨_, he3_in_Kall⟩
        omega
      · intro k1 _ k2 _ hne
        dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro x hx1 hx2
        exact hne ((Finset.mem_filter.mp hx1).2.2.symm.trans (Finset.mem_filter.mp hx2).2.2)
    have hsum_le : ∑ k : Fin 8, ((M_slice k).card - 10 : ℕ) ≤
        ∑ k : Fin 8, (K_all.filter fun x => projXY7 x ≠ 0 ∧ dir2Idx7 (projXY7 x) = k).card :=
      Finset.sum_le_sum fun k _ => hslice_k k
    omega
  -- Pick a 9-element subset K ⊆ K_all and apply nine_arc_parity_f7!
  obtain ⟨K, hKsub, hKcard⟩ := Finset.exists_subset_card_eq hKall_ge9
  obtain ⟨u1, hu1K, u3, hu3K, w, hwK, hu13, hu1w, hu3w, hw_span⟩ :=
    nine_arc_parity_f7 K hKcard (fun v hv => hKall_ne0 v (hKsub hv))
      (fun u hu v hv => hKall_lines u (hKsub hu) v (hKsub hv))
  -- Since |K| = 9 and any 2D plane has <= 18 < 54 terms, some u2 ∈ K lies outside span{u1, u3}!
  have hex_u2 : ∃ u2 ∈ K, u2 ∉ Submodule.span (ZMod 7) ({u1, u3} : Set (Fin 3 → ZMod 7)) := by
    by_contra hall; push Not at hall
    -- Then all 9 mult-6 vectors of K lie in a 2D plane -> 54 terms in a 2D plane -> contradicts eta(C_7^2) = 19!
    have hli13 : LinearIndependent (ZMod 7) ![u1, u3] := by
      rw [Fintype.linearIndependent_iff]; intro c hc
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hc
      have hc0 : c 0 = 0 := by
        by_contra h0
        have : u1 = (-(c 0)⁻¹ * c 1) • u3 := by
          have h1 : c 0 • u1 = (-c 1) • u3 := by simpa [neg_smul] using eq_neg_of_add_eq_zero_left hc
          calc u1 = (c 0)⁻¹ • (c 0 • u1) := by rw [smul_smul, inv_mul_cancel₀ h0, one_smul]
            _ = _ := by rw [h1, smul_smul]; ring_nf
        exact hKall_lines u1 (hKsub hu1K) u3 (hKsub hu3K) hu13 _ this
      have hc1 : c 1 = 0 := by
        rw [hc0, zero_smul, zero_add] at hc
        exact (smul_eq_zero.mp hc).resolve_right (hKall_ne0 u3 (hKsub hu3K))
      intro i; fin_cases i <;> assumption
    let emb : (Fin 2 → ZMod 7) →ₗ[ZMod 7] (Fin 3 → ZMod 7) :=
      { toFun := fun x => x 0 • u1 + x 1 • u3
        map_add' := fun x y => by simp [add_smul]; abel
        map_smul' := fun r x => by simp [smul_add, smul_smul] }
    have hemb_inj : Function.Injective emb := by
      intro x y h
      have h0 : (x 0 - y 0) • u1 + (x 1 - y 1) • u3 = 0 := by
        have : (x 0 • u1 + x 1 • u3) - (y 0 • u1 + y 1 • u3) = 0 := sub_eq_zero.mpr h
        rw [sub_smul, sub_smul]; rw [← this]; abel
      have hli_app := Fintype.linearIndependent_iff.mp hli13 ![x 0 - y 0, x 1 - y 1] (by simpa [Fin.sum_univ_two] using h0)
      funext i; fin_cases i
      · exact sub_eq_zero.mp (hli_app 0)
      · exact sub_eq_zero.mp (hli_app 1)
    have hpre : ∀ v ∈ K, ∃ x : Fin 2 → ZMod 7, emb x = v := fun v hv => by
      rcases Submodule.mem_span_pair.mp (hall v hv) with ⟨a1, a2, ha⟩
      exact ⟨![a1, a2], by simpa [emb] using ha⟩
    choose pre hpre_eq using hpre
    let N2 : Multiset (Fin 2 → ZMod 7) := ∑ v ∈ K.attach, Multiset.replicate 6 (pre v.val v.property)
    have hN2_lift : N2.map emb ≤ Mg := by
      change (Multiset.mapAddMonoidHom emb) (∑ v ∈ K.attach, Multiset.replicate 6 (pre v.val v.property)) ≤ Mg; rw [map_sum]
      change ∑ v ∈ K.attach, (Multiset.replicate 6 (pre v.val v.property)).map emb ≤ Mg
      have hsum_eq : (∑ v ∈ K.attach, (Multiset.replicate 6 (pre v.val v.property)).map emb) =
          ∑ v ∈ K, Multiset.replicate 6 v := by
        rw [← Finset.sum_attach K (fun v => Multiset.replicate 6 v)]
        exact Finset.sum_congr rfl fun v _ => by rw [Multiset.map_replicate, hpre_eq v.val v.property]
      rw [hsum_eq]
      exact multiset_replicate_sum_le K (fun _ => 6) fun v hv => (Finset.mem_filter.mp (hKsub hv)).2
    have hN2_szf : IsSZF7 N2 := isSZF7_of_map_inj emb.toAddMonoidHom hemb_inj (isSZF7_of_le hN2_lift hMg_szf)
    have hN2_card : N2.card = 54 := by simp [N2, hKcard]
    have := plane2D7_card_le_18 hN2_szf; omega
  obtain ⟨u2, hu2K, hu2_not⟩ := hex_u2
  -- Show (u1, u2, u3) is a basis of F_7^3!
  have hli123 : LinearIndependent (ZMod 7) ![u1, u2, u3] := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons] at hc
    have hc1 : c 1 = 0 := by
      by_contra h1
      have hu2_eq : u2 = (-(c 1)⁻¹ * c 0) • u1 + (-(c 1)⁻¹ * c 2) • u3 := by
        have hsub : c 1 • u2 = -(c 0 • u1 + c 2 • u3) := by
          have : c 1 • u2 + (c 0 • u1 + c 2 • u3) = 0 := by linear_combination hc
          exact eq_neg_of_add_eq_zero_left this
        calc u2 = (c 1)⁻¹ • (c 1 • u2) := by rw [smul_smul, inv_mul_cancel₀ h1, one_smul]
          _ = (c 1)⁻¹ • -(c 0 • u1 + c 2 • u3) := by rw [hsub]
          _ = _ := by simp [smul_add, smul_neg, smul_smul]; ring_nf
      exact hu2_not (hu2_eq ▸ Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
    rw [hc1, zero_smul, add_zero] at hc
    have hc0 : c 0 = 0 := by
      by_contra h0
      have : u1 = (-(c 0)⁻¹ * c 2) • u3 := by
        have h1 : c 0 • u1 = (-c 2) • u3 := by simpa [neg_smul] using eq_neg_of_add_eq_zero_left hc
        calc u1 = (c 0)⁻¹ • (c 0 • u1) := by rw [smul_smul, inv_mul_cancel₀ h0, one_smul]
          _ = _ := by rw [h1, smul_smul]; ring_nf
      exact hKall_lines u1 (hKsub hu1K) u3 (hKsub hu3K) hu13 _ this
    have hc2 : c 2 = 0 := by
      rw [hc0, zero_smul, zero_add] at hc
      exact (smul_eq_zero.mp hc).resolve_right (hKall_ne0 u3 (hKsub hu3K))
    intro i; fin_cases i <;> assumption
  obtain ⟨Tb, hTb1, hTb2, hTb3⟩ := exists_linearEquiv_basis3_7 hli123
  -- Express w = a0 • u1 + b0 • u3 with a0, b0 ≠ 0!
  rcases Submodule.mem_span_pair.mp hw_span with ⟨a0, b0, hab0⟩
  have ha0_ne : a0 ≠ 0 := fun h0 => by
    rw [h0, zero_smul, zero_add] at hab0
    exact hKall_lines w (hKsub hwK) u3 (hKsub hu3K) hu3w.symm b0 hab0.symm
  have hb0_ne : b0 ≠ 0 := fun h0 => by
    rw [h0, zero_smul, add_zero] at hab0
    exact hKall_lines w (hKsub hwK) u1 (hKsub hu1K) hu1w.symm a0 hab0.symm
  have hTbw : Tb w = ![a0, 0, b0] := by
    rw [← hab0, map_add, map_smul, map_smul, hTb1, hTb3]
    funext i; fin_cases i <;> simp
  let Mb := Mg.map Tb
  have hMb_szf : IsSZF7 Mb := isSZF7_map_addEquiv Tb.toAddEquiv hMg_szf
  have hcount_Tb : ∀ x : Fin 3 → ZMod 7, Mb.count (Tb x) = Mg.count x := fun x =>
    Multiset.count_map_eq_count' Tb Mg Tb.injective x
  have hMb_e1 : 6 ≤ Mb.count ![1, 0, 0] := by rw [← hTb1, hcount_Tb]; exact (Finset.mem_filter.mp (hKsub hu1K)).2
  have hMb_e2 : 6 ≤ Mb.count ![0, 1, 0] := by rw [← hTb2, hcount_Tb]; exact (Finset.mem_filter.mp (hKsub hu2K)).2
  have hMb_e3 : 6 ≤ Mb.count ![0, 0, 1] := by rw [← hTb3, hcount_Tb]; exact (Finset.mem_filter.mp (hKsub hu3K)).2
  have hMb_w : 6 ≤ Mb.count ![(a0.val : ZMod 7), 0, (b0.val : ZMod 7)] := by
    simp only [ZMod.natCast_zmod_val, ← hTbw, hcount_Tb]; exact (Finset.mem_filter.mp (hKsub hwK)).2
  have ha0_pos : 1 ≤ a0.val := by
    have : a0.val ≠ 0 := fun h => ha0_ne (ZMod.val_injective 7 (by simpa using h))
    omega
  have hb0_pos : 1 ≤ b0.val := by
    have : b0.val ≠ 0 := fun h => hb0_ne (ZMod.val_injective 7 (by simpa using h))
    omega
  have ha0_le6 : a0.val ≤ 6 := by have := a0.val_lt; omega
  have hb0_le6 : b0.val ≤ 6 := by have := b0.val_lt; omega
  -- Normalize (a0.val, b0.val) via orbit_S3_normalize7 into {(1,1), (1,2), (1,3)}!
  obtain ⟨a', b', Ts, horb, hTs_set⟩ :=
    orbit_S3_normalize7 hMb_szf ha0_pos ha0_le6 hb0_pos hb0_le6 hMb_e1 hMb_e2 hMb_e3 hMb_w
  let Mf := Mb.map Ts
  have hMf_szf : IsSZF7 Mf := isSZF7_map_addEquiv Ts.toAddEquiv hMb_szf
  have hcount_Ts : ∀ x : Fin 3 → ZMod 7, Mf.count (Ts x) = Mb.count x := fun x =>
    Multiset.count_map_eq_count' Ts Mb Ts.injective x
  -- Every image of the 9 elements of K under Ts ∘ Tb has count >= 6 in Mf and is nonzero!
  let Kf : Finset (Fin 3 → ZMod 7) := K.image (fun x => Ts (Tb x))
  have hKf_card : Kf.card = 9 := by
    dsimp only [Kf]; change (K.image (Ts ∘ Tb)).card = 9; rw [Finset.card_image_of_injective K (Ts.injective.comp Tb.injective), hKcard]
  have hKf_6 : ∀ v ∈ Kf, v ≠ 0 ∧ 6 ≤ Mf.count v := by
    intro v hv; rcases Finset.mem_image.mp hv with ⟨x, hxK, rfl⟩
    refine ⟨fun h0 => hKall_ne0 x (hKsub hxK) (Tb.injective (Ts.injective (by simpa using h0))), ?_⟩
    rw [hcount_Ts, hcount_Tb]; exact (Finset.mem_filter.mp (hKsub hxK)).2
  let base4 : Finset (Fin 3 → ZMod 7) := {![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![(a' : ZMod 7), 0, (b' : ZMod 7)]}
  have hbase4_sub : base4 ⊆ Kf := by
    dsimp only [base4]; rw [← hTs_set]
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact Finset.mem_image.mpr ⟨u1, hu1K, by rw [hTb1]⟩
    · exact Finset.mem_image.mpr ⟨u2, hu2K, by rw [hTb2]⟩
    · exact Finset.mem_image.mpr ⟨u3, hu3K, by rw [hTb3]⟩
    · exact Finset.mem_image.mpr ⟨w, hwK, by simp [hTbw]⟩
  have hbase4_card : base4.card = 4 := by
    rcases horb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have hMf_base : ∀ v ∈ base4, 6 ≤ Mf.count v := fun v hv => (hKf_6 v (hbase4_sub hv)).2
  let T5 := Kf \ base4
  have hT5_card : T5.card = 5 := by
    dsimp only [T5]; rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hbase4_sub, hKf_card, hbase4_card]
  have hT5_props : ∀ v ∈ T5, v ≠ 0 ∧ 6 ≤ Mf.count v ∧ v ∉ base4 := fun v hv =>
    ⟨(hKf_6 v (Finset.mem_sdiff.mp hv).1).1, (hKf_6 v (Finset.mem_sdiff.mp hv).1).2, (Finset.mem_sdiff.mp hv).2⟩
  rcases horb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact verifyOrbit7_sound hMf_szf (by omega) (by omega) (by omega) (by omega) no9core7_orbit1_ok
      (hMf_base _ (by simp [base4])) (hMf_base _ (by simp [base4])) (hMf_base _ (by simp [base4]))
      (hMf_base _ (by simp [base4])) T5 hT5_card hT5_props
  · exact verifyOrbit7_sound hMf_szf (by omega) (by omega) (by omega) (by omega) no9core7_orbit2_ok
      (hMf_base _ (by simp [base4])) (hMf_base _ (by simp [base4])) (hMf_base _ (by simp [base4]))
      (hMf_base _ (by simp [base4])) T5 hT5_card hT5_props
  · exact verifyOrbit7_sound hMf_szf (by omega) (by omega) (by omega) (by omega) no9core7_orbit3_ok
      (hMf_base _ (by simp [base4])) (hMf_base _ (by simp [base4])) (hMf_base _ (by simp [base4]))
      (hMf_base _ (by simp [base4])) T5 hT5_card hT5_props

/-- **`η(C_7^3) ≤ 94`.** -/
theorem etaConstant_seven_cube_le_94 :
    etaConstant 7 (Fin 3 → ZMod 7) ≤ 94 :=
  sLeConstant_le_of_forall hasBoundedZeroSum_seven_cube_94

end DavenportC53
