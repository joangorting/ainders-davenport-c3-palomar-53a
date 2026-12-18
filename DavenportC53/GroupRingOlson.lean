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
# Group-Ring Nilpotency and Olson's Theorem

We work in the commutative group algebra `AddMonoidAlgebra (ZMod p) (Fin r → ZMod q)` for a prime
`p` and prime power `q = p ^ a`. We prove:
1. `augIdeal_pow_eq_bot`: the augmentation ideal `J = (t_0, ..., t_{r-1})` satisfies
   `J ^ (r * (p ^ a - 1) + 1) = ⊥` (in particular, `J ^ (3 * p - 2) = ⊥` for `r = 3, q = p`).
2. `olson_congruence_general` and `olson_sum_over_subseq`: Olson's mod-`p` congruence summed over
   subsequences of length `n - m`.
3. `olson_mod_p_zeroSumCount_congruence`: the mod-`p` length-divisible congruence from `C_p^4`.
4. `davenportConstant_prime_pow`: `D(C_{p^a}^3) = 3 * p^a - 2` for every prime `p` and `a ≥ 1`.
-/

namespace DavenportC53

section GroupRing

variable (p q r : ℕ)

/-- Standard basis vector `e_i` of `Fin r → ZMod q`. -/
def stdBasis (i : Fin r) : Fin r → ZMod q := Pi.single i 1

/-- Augmentation generator `t_i = [e_i] - 1` in `AddMonoidAlgebra (ZMod p) (Fin r → ZMod q)`. -/
noncomputable def augGen (i : Fin r) : AddMonoidAlgebra (ZMod p) (Fin r → ZMod q) :=
  AddMonoidAlgebra.single (stdBasis q r i) 1 - 1

/-- The augmentation ideal `J = Ideal.span {t_0, ..., t_{r-1}}`. -/
noncomputable def augIdeal : Ideal (AddMonoidAlgebra (ZMod p) (Fin r → ZMod q)) :=
  Ideal.span (Set.range (augGen p q r))

lemma single_one_pow {G : Type*} [AddCommMonoid G] {k : Type*} [Semiring k] (g : G) (m : ℕ) :
    (AddMonoidAlgebra.single g (1 : k)) ^ m = AddMonoidAlgebra.single (m • g) 1 := by
  induction m with
  | zero =>
    simp [AddMonoidAlgebra.one_def]
  | succ m ih =>
    rw [pow_succ, ih, AddMonoidAlgebra.single_mul_single, mul_one, succ_nsmul]

lemma prod_single_one {G : Type*} [AddCommMonoid G] {k : Type*} [CommSemiring k]
    {ι : Type*} (s : Finset ι) (f : ι → G) :
    ∏ i ∈ s, AddMonoidAlgebra.single (f i) (1 : k) =
      AddMonoidAlgebra.single (∑ i ∈ s, f i) 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [AddMonoidAlgebra.one_def]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, ih, AddMonoidAlgebra.single_mul_single, mul_one, Finset.sum_insert ha]

lemma addMonoidAlgebra_charP {G : Type*} [AddCommMonoid G] (p : ℕ) [Fact p.Prime] :
    CharP (AddMonoidAlgebra (ZMod p) G) p := by
  constructor
  intro k
  have hcast : (k : AddMonoidAlgebra (ZMod p) G) = AddMonoidAlgebra.single (0 : G) (k : ZMod p) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ, Nat.cast_succ, ih, AddMonoidAlgebra.one_def, AddMonoidAlgebra.single_add]
  rw [hcast]
  constructor
  · intro h
    have h0 := congrArg (fun f : AddMonoidAlgebra (ZMod p) G => f.coeff 0) h
    simp only [AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_zero, Finsupp.single_eq_same,
      Finsupp.zero_apply] at h0
    exact (ZMod.natCast_eq_zero_iff k p).mp h0
  · intro hdvd
    rw [(ZMod.natCast_eq_zero_iff k p).mpr hdvd, AddMonoidAlgebra.single_zero]

/-- In characteristic `p`, `t_i ^ (p ^ a) = 0`. -/
lemma augGen_pow_prime_pow (p a r : ℕ) [Fact p.Prime] (i : Fin r) :
    (augGen p (p ^ a) r i) ^ (p ^ a) = 0 := by
  have : CharP (AddMonoidAlgebra (ZMod p) (Fin r → ZMod (p ^ a))) p := addMonoidAlgebra_charP p
  unfold augGen
  rw [sub_pow_char_pow, one_pow, single_one_pow]
  have hzero : (p ^ a) • stdBasis (p ^ a) r i = 0 := by
    ext j
    simp only [Pi.smul_apply, Pi.zero_apply, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  rw [hzero, ← AddMonoidAlgebra.one_def, sub_self]

/-- Every element `g : Fin r → ZMod q` expands as `∑ i, (g i).val • e_i`. -/
lemma eq_sum_stdBasis (q r : ℕ) [NeZero q] (g : Fin r → ZMod q) :
    g = ∑ i : Fin r, (g i).val • stdBasis q r i := by
  ext j
  simp only [Finset.sum_apply, Pi.smul_apply, stdBasis]
  rw [Finset.sum_eq_single j]
  · simp [Pi.single_eq_same, nsmul_eq_mul]
  · intro b _ hbj
    simp [Pi.single_eq_of_ne (Ne.symm hbj)]
  · intro hj; exact absurd (Finset.mem_univ j) hj

/-- Expanding `[g]` as `∏ i, (1 + t_i) ^ (g i).val`. -/
lemma single_eq_prod_one_add_augGen (p q r : ℕ) [NeZero q] (g : Fin r → ZMod q) :
    AddMonoidAlgebra.single g (1 : ZMod p) =
      ∏ i : Fin r, (1 + augGen p q r i) ^ (g i).val := by
  have h1 : ∀ i : Fin r, 1 + augGen p q r i = AddMonoidAlgebra.single (stdBasis q r i) (1 : ZMod p) := by
    intro i; unfold augGen; ring
  simp_rw [h1, single_one_pow, prod_single_one, ← eq_sum_stdBasis q r g]

/-- For any `g`, `[g] - 1` lies in the augmentation ideal `augIdeal p q r`. -/
lemma single_sub_one_mem_augIdeal (p q r : ℕ) [NeZero q] (g : Fin r → ZMod q) :
    AddMonoidAlgebra.single g (1 : ZMod p) - 1 ∈ augIdeal p q r := by
  rw [single_eq_prod_one_add_augGen]
  have hfactor : ∀ i : Fin r, (1 + augGen p q r i) ^ (g i).val - 1 ∈ augIdeal p q r := by
    intro i
    have ht : augGen p q r i ∈ augIdeal p q r := Ideal.subset_span ⟨i, rfl⟩
    induction (g i).val with
    | zero => simp
    | succ m ih =>
      rw [pow_succ]
      have hdecomp :
          (1 + augGen p q r i) ^ m * (1 + augGen p q r i) - 1 =
          ((1 + augGen p q r i) ^ m - 1) * (1 + augGen p q r i) + augGen p q r i := by ring
      rw [hdecomp]
      exact (augIdeal p q r).add_mem ((augIdeal p q r).mul_mem_right _ ih) ht
  have hprod : ∀ s : Finset (Fin r),
      (∏ i ∈ s, (1 + augGen p q r i) ^ (g i).val) - 1 ∈ augIdeal p q r := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha]
      have hdecomp :
          (1 + augGen p q r a) ^ (g a).val * (∏ i ∈ s, (1 + augGen p q r i) ^ (g i).val) - 1 =
          ((1 + augGen p q r a) ^ (g a).val - 1) * (∏ i ∈ s, (1 + augGen p q r i) ^ (g i).val) +
          ((∏ i ∈ s, (1 + augGen p q r i) ^ (g i).val) - 1) := by ring
      rw [hdecomp]
      exact (augIdeal p q r).add_mem ((augIdeal p q r).mul_mem_right _ (hfactor a)) ih
  exact hprod Finset.univ

/-- The `M`-th power of an ideal generated by `r` elements is contained in the span of all
degree-`M` monomials in those generators. -/
lemma ideal_span_range_pow_le {R : Type*} [CommRing R] {r : ℕ} (f : Fin r → R) (M : ℕ) :
    (Ideal.span (Set.range f)) ^ M ≤
      Ideal.span {x : R | ∃ c : Fin r → ℕ, (∑ i : Fin r, c i = M) ∧ x = ∏ i : Fin r, f i ^ c i} := by
  induction M with
  | zero =>
    rw [pow_zero, Ideal.one_eq_top]
    rw [top_le_iff, Ideal.eq_top_iff_one]
    refine Ideal.subset_span ⟨fun _ => 0, by simp, by simp⟩
  | succ M ih =>
    rw [pow_succ]
    refine Ideal.mul_le.mpr ?_
    intro x hx y hy
    have hx' := ih hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx'
    · rintro _ ⟨c, hc, rfl⟩
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
      · rintro _ ⟨j, rfl⟩
        refine Ideal.subset_span ⟨Function.update c j (c j + 1), ?_, ?_⟩
        · classical
          have hsum : ∑ i : Fin r, Function.update c j (c j + 1) i = (∑ i : Fin r, c i) + 1 := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
                ← Finset.add_sum_erase _ c (Finset.mem_univ j)]
            simp only [Function.update_self]
            have hrest : ∑ i ∈ Finset.univ.erase j, Function.update c j (c j + 1) i =
                ∑ i ∈ Finset.univ.erase j, c i :=
              Finset.sum_congr rfl fun i hi =>
                Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _
            rw [hrest]; omega
          rw [hsum, hc]
        · classical
          have h1 : ∏ i : Fin r, f i ^ c i = f j ^ c j * ∏ i ∈ Finset.univ.erase j, f i ^ c i :=
            (Finset.mul_prod_erase Finset.univ (fun i => f i ^ c i) (Finset.mem_univ j)).symm
          have h2 : ∏ i : Fin r, f i ^ Function.update c j (c j + 1) i =
              f j ^ (c j + 1) * ∏ i ∈ Finset.univ.erase j, f i ^ Function.update c j (c j + 1) i := by
            rw [← Finset.mul_prod_erase Finset.univ
              (fun i => f i ^ Function.update c j (c j + 1) i) (Finset.mem_univ j)]
            simp only [Function.update_self]
          have hrest : ∏ i ∈ Finset.univ.erase j, f i ^ Function.update c j (c j + 1) i =
              ∏ i ∈ Finset.univ.erase j, f i ^ c i :=
            Finset.prod_congr rfl fun i hi => by
              rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
          rw [h1, h2, hrest, pow_succ]
          ring
      · rw [mul_zero]; exact Submodule.zero_mem _
      · intro a b _ _ ha hb; rw [mul_add]; exact Submodule.add_mem _ ha hb
      · intro s a _ ha
        rw [smul_eq_mul, ← mul_assoc, mul_comm _ s, mul_assoc]
        exact Ideal.mul_mem_left _ s ha
    · rw [zero_mul]; exact Submodule.zero_mem _
    · intro a b _ _ ha hb; rw [add_mul]; exact Submodule.add_mem _ ha hb
    · intro s a _ ha
      rw [smul_eq_mul, mul_assoc]
      exact Ideal.mul_mem_left _ s ha

/-- **Olson Nilpotency Theorem**: In `AddMonoidAlgebra (ZMod p) (Fin r → ZMod (p ^ a))`,
the augmentation ideal satisfies `J ^ (r * (p ^ a - 1) + 1) = ⊥`. -/
theorem augIdeal_pow_eq_bot (p a r : ℕ) [Fact p.Prime] :
    (augIdeal p (p ^ a) r) ^ (r * (p ^ a - 1) + 1) = ⊥ := by
  rw [eq_bot_iff]
  refine (ideal_span_range_pow_le (augGen p (p ^ a) r) (r * (p ^ a - 1) + 1)).trans ?_
  rw [Ideal.span_le]
  rintro x ⟨c, hc, rfl⟩
  have hq : 1 ≤ p ^ a := Nat.one_le_pow a p (Fact.out : p.Prime).pos
  have hex : ∃ j : Fin r, p ^ a ≤ c j := by
    by_contra hall
    push Not at hall
    have hle : ∀ i : Fin r, c i ≤ p ^ a - 1 := fun i => by have := hall i; omega
    have hsum : ∑ i : Fin r, c i ≤ r * (p ^ a - 1) := by
      calc ∑ i : Fin r, c i ≤ ∑ _i : Fin r, (p ^ a - 1) := Finset.sum_le_sum fun i _ => hle i
        _ = r * (p ^ a - 1) := by simp
    omega
  rcases hex with ⟨j, hj⟩
  have hzero : augGen p (p ^ a) r j ^ c j = 0 := by
    rw [← Nat.add_sub_of_le hj, pow_add, augGen_pow_prime_pow, zero_mul]
  have hprod : ∏ i : Fin r, augGen p (p ^ a) r i ^ c i = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ j) hzero
  rw [hprod]
  exact Submodule.zero_mem ⊥

/-- Corollary for `r = 3, q = p`: `J ^ (3 * p - 2) = ⊥` in `AddMonoidAlgebra (ZMod p) (Fin 3 → ZMod p)`. -/
theorem augIdeal_cube_pow_eq_bot (p : ℕ) [Fact p.Prime] :
    (augIdeal p p 3) ^ (3 * p - 2) = ⊥ := by
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  have h := augIdeal_pow_eq_bot p 1 3
  rw [pow_one] at h
  have heq : 3 * (p - 1) + 1 = 3 * p - 2 := by omega
  rw [heq] at h
  exact h

/-- A product of `l` elements in an ideal lies in the `l`-th power of the ideal. -/
lemma prod_mem_ideal_pow {R : Type*} [CommRing R] {ι : Type*} (I : Ideal R)
    (s : Finset ι) (f : ι → R) (hf : ∀ i ∈ s, f i ∈ I) :
    ∏ i ∈ s, f i ∈ I ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
    exact Ideal.mul_mem_mul (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- **Olson's Congruence (General Form)**: For any prime `p`, prime power `q = p ^ a`, rank `r`,
and sequence `S : Fin l → (Fin r → ZMod q)` with `l ≥ r * (q - 1) + 1`,
`∑_{I ⊆ Fin l, σ(I) = 0} (-1) ^ |I| = 0` in `ZMod p`. -/
theorem olson_congruence_general (p a q r l : ℕ) [Fact p.Prime] (hq : q = p ^ a)
    (hl : r * (q - 1) + 1 ≤ l) (S : Fin l → (Fin r → ZMod q)) :
    ∑ I ∈ Finset.univ.filter (fun I : Finset (Fin l) => ∑ x ∈ I, S x = 0),
      (-1 : ZMod p) ^ I.card = 0 := by
  subst hq
  have : NeZero (p ^ a) := ⟨pow_ne_zero a (Fact.out : p.Prime).ne_zero⟩
  have hmem : ∏ x : Fin l, (1 - AddMonoidAlgebra.single (S x) (1 : ZMod p)) ∈
      (augIdeal p (p ^ a) r) ^ l := by
    have hcard : (Finset.univ : Finset (Fin l)).card = l := Finset.card_fin l
    have hprod := prod_mem_ideal_pow (augIdeal p (p ^ a) r) (Finset.univ : Finset (Fin l))
      (fun x => 1 - AddMonoidAlgebra.single (S x) (1 : ZMod p)) fun x _ => by
        have := single_sub_one_mem_augIdeal p (p ^ a) r (S x)
        have heq : (1 : AddMonoidAlgebra (ZMod p) (Fin r → ZMod (p ^ a))) -
            AddMonoidAlgebra.single (S x) 1 = -(AddMonoidAlgebra.single (S x) 1 - 1) := by ring
        rw [heq]
        exact (augIdeal p (p ^ a) r).neg_mem this
    rwa [hcard] at hprod
  have hle : (augIdeal p (p ^ a) r) ^ l ≤ (augIdeal p (p ^ a) r) ^ (r * (p ^ a - 1) + 1) :=
    Ideal.pow_le_pow_right hl
  have hzero : ∏ x : Fin l, (1 - AddMonoidAlgebra.single (S x) (1 : ZMod p)) = 0 := by
    have hbot := hle hmem
    rw [augIdeal_pow_eq_bot] at hbot
    exact Ideal.mem_bot.mp hbot
  have hexpand : ∏ x : Fin l, (1 - AddMonoidAlgebra.single (S x) (1 : ZMod p)) =
      ∑ I : Finset (Fin l), (-1 : ZMod p) ^ I.card •
        AddMonoidAlgebra.single (∑ x ∈ I, S x) (1 : ZMod p) := by
    have h1 : ∀ x : Fin l,
        (1 : AddMonoidAlgebra (ZMod p) (Fin r → ZMod (p ^ a))) - AddMonoidAlgebra.single (S x) 1 =
        (- AddMonoidAlgebra.single (S x) 1) + 1 := fun x => by ring
    simp_rw [h1]
    rw [Finset.prod_add]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [Finset.prod_const_one, mul_one]
    have hneg : ∏ x ∈ I, (- AddMonoidAlgebra.single (S x) (1 : ZMod p)) =
        (-1 : ZMod p) ^ I.card • ∏ x ∈ I, AddMonoidAlgebra.single (S x) (1 : ZMod p) := by
      classical
      induction I using Finset.induction_on with
      | empty => simp
      | @insert x s hx ih =>
        rw [Finset.prod_insert hx, Finset.prod_insert hx, Finset.card_insert_of_notMem hx,
            ih (Finset.mem_univ s), pow_succ', neg_mul, mul_smul_comm, neg_mul, one_mul, neg_smul]
    rw [hneg, prod_single_one]
  have hcoeff := congrArg (fun f : AddMonoidAlgebra (ZMod p) (Fin r → ZMod (p ^ a)) =>
      f.coeff (0 : Fin r → ZMod (p ^ a))) hzero
  rw [hexpand, AddMonoidAlgebra.coeff_zero, AddMonoidAlgebra.coeff_sum,
      Finsupp.zero_apply, Finsupp.finsetSum_apply] at hcoeff
  have hterm : ∀ I : Finset (Fin l),
      ((-1 : ZMod p) ^ I.card • AddMonoidAlgebra.single (∑ x ∈ I, S x) (1 : ZMod p)).coeff
        (0 : Fin r → ZMod (p ^ a)) =
      if ∑ x ∈ I, S x = 0 then (-1 : ZMod p) ^ I.card else 0 := by
    intro I
    rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul,
        AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs <;> simp
  simp_rw [hterm] at hcoeff
  rw [← Finset.sum_filter] at hcoeff
  exact hcoeff

/-- **Olson's Theorem** for `C_{p^a}^r`: `D(C_{p^a}^r) ≤ r * (p^a - 1) + 1`. -/
theorem davenportConstant_prime_pow_rank_le (p a r : ℕ) [Fact p.Prime] :
    letI : NeZero (p ^ a) := ⟨pow_ne_zero a (Fact.out : p.Prime).ne_zero⟩
    Constant53.davenportConstant (Fin r → ZMod (p ^ a)) ≤ r * (p ^ a - 1) + 1 := by
  let : NeZero (p ^ a) := ⟨pow_ne_zero a (Fact.out : p.Prime).ne_zero⟩
  apply davenportConstant_le_of_forall
  intro S
  by_contra hno
  unfold HasZeroSum at hno
  push Not at hno
  have hcong := olson_congruence_general p a (p ^ a) r (r * (p ^ a - 1) + 1) rfl le_rfl S
  have hfilt : Finset.univ.filter (fun I : Finset (Fin (r * (p ^ a - 1) + 1)) => ∑ x ∈ I, S x = 0) =
      {∅} := by
    ext I
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hsum
      by_contra hne
      exact hno I (Finset.nonempty_iff_ne_empty.mpr hne) hsum
    · rintro rfl; simp
  rw [hfilt, Finset.sum_singleton, Finset.card_empty, pow_zero] at hcong
  exact one_ne_zero hcong

/-- **Olson's Theorem for `C_{p^a}^3`**: `D(C_{p^a}^3) = 3 * p^a - 2` for every prime `p` and `a : ℕ`. -/
theorem davenportConstant_prime_pow (p a : ℕ) [Fact p.Prime] :
    letI : NeZero (p ^ a) := ⟨pow_ne_zero a (Fact.out : p.Prime).ne_zero⟩
    Constant53.davenportConstant (Fin 3 → ZMod (p ^ a)) = 3 * p ^ a - 2 := by
  let : NeZero (p ^ a) := ⟨pow_ne_zero a (Fact.out : p.Prime).ne_zero⟩
  have hq : 1 ≤ p ^ a := Nat.one_le_pow a p (Fact.out : p.Prime).pos
  have hle := davenportConstant_prime_pow_rank_le p a 3
  have hge := davenportConstant_ge_three_mul_sub_two (p ^ a)
  omega

/-- Specialization of Olson's theorem to `C_p^3`: `D(C_p^3) = 3 * p - 2` (avoiding `p ^ 1` casts). -/
theorem davenportConstant_prime (p : ℕ) [Fact p.Prime] :
    Constant53.davenportConstant (Fin 3 → ZMod p) = 3 * p - 2 := by
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hle : Constant53.davenportConstant (Fin 3 → ZMod p) ≤ 3 * p - 2 := by
    apply davenportConstant_le_of_forall
    intro S
    by_contra hno
    unfold HasZeroSum at hno
    push Not at hno
    have hcong := olson_congruence_general p 1 p 3 (3 * p - 2) (pow_one p).symm (by omega) S
    have hfilt : Finset.univ.filter (fun I : Finset (Fin (3 * p - 2)) => ∑ x ∈ I, S x = 0) = {∅} := by
      ext I
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hsum; by_contra hne; exact hno I (Finset.nonempty_iff_ne_empty.mpr hne) hsum
      · rintro rfl; simp
    rw [hfilt, Finset.sum_singleton, Finset.card_empty, pow_zero] at hcong
    exact one_ne_zero hcong
  have hge := davenportConstant_ge_three_mul_sub_two p
  omega

/-- Number of zero-sum subsequences of `S` of exact length `j`. -/
def zeroSumCount {G : Type*} [AddCommGroup G] [DecidableEq G] {n : ℕ}
    (S : Fin n → G) (j : ℕ) : ℕ :=
  (Finset.univ.filter (fun I : Finset (Fin n) => I.card = j ∧ ∑ x ∈ I, S x = 0)).card

/-- Counting `R ⊆ Fin n` of size `n - m` containing a fixed `I ⊆ Fin n` (when `m ≤ n`). -/
lemma card_powersetCard_superset {n m : ℕ} (hm : m ≤ n) (I : Finset (Fin n)) :
    (((Finset.univ : Finset (Fin n)).powersetCard (n - m)).filter (fun R => I ⊆ R)).card =
      Nat.choose (n - I.card) m := by
  have hI_le : I.card ≤ n := by
    have := Finset.card_le_univ I
    simpa using this
  by_cases hI : n - m < I.card
  · have hempty : (((Finset.univ : Finset (Fin n)).powersetCard (n - m)).filter (fun R => I ⊆ R)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro R hR hsub
      rw [Finset.mem_powersetCard] at hR
      have := Finset.card_le_card hsub
      omega
    rw [hempty, Finset.card_empty]
    symm
    exact Nat.choose_eq_zero_of_lt (by omega)
  · push Not at hI
    have hbij :
        (((Finset.univ : Finset (Fin n)).powersetCard (n - m)).filter (fun R => I ⊆ R)).card =
        ((Finset.univ \ I).powersetCard (n - m - I.card)).card := by
      refine Finset.card_bij (fun R _ => R \ I) ?_ ?_ ?_
      · intro R hR
        simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hR ⊢
        refine ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ R) Finset.Subset.rfl, ?_⟩
        rw [Finset.card_sdiff_of_subset hR.2, hR.1]
      · intro R₁ hR₁ R₂ hR₂ heq
        simp only [Finset.mem_filter] at hR₁ hR₂
        rw [← Finset.sdiff_union_of_subset hR₁.2, ← Finset.sdiff_union_of_subset hR₂.2, heq]
      · intro T hT
        rw [Finset.mem_powersetCard] at hT
        refine ⟨T ∪ I, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
          have hdisj : Disjoint T I := by
            rw [Finset.disjoint_left]
            intro x hxT hxI
            have := hT.1 hxT
            rw [Finset.mem_sdiff] at this
            exact this.2 hxI
          refine ⟨?_, Finset.subset_union_right⟩
          rw [Finset.card_union_of_disjoint hdisj, hT.2]
          omega
        · have hdisj : Disjoint T I := by
            rw [Finset.disjoint_left]
            intro x hxT hxI
            have := hT.1 hxT
            rw [Finset.mem_sdiff] at this
            exact this.2 hxI
          exact Finset.union_sdiff_cancel_right hdisj
    rw [hbij, Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ I),
        Finset.card_univ, Fintype.card_fin]
    have hsymm : n - m - I.card = (n - I.card) - m := by omega
    rw [hsymm]
    exact Nat.choose_symm (by omega)

/-- Olson's congruence summed over all subsequences of length `n - m` (when `r * (q - 1) + 1 ≤ n - m`). -/
theorem olson_sum_over_subseq (p a q r n m : ℕ) [Fact p.Prime] (hq : q = p ^ a)
    (hm : m ≤ n) (hl : r * (q - 1) + 1 ≤ n - m) (S : Fin n → (Fin r → ZMod q)) :
    ∑ I ∈ Finset.univ.filter (fun I : Finset (Fin n) => ∑ x ∈ I, S x = 0),
      (-1 : ZMod p) ^ I.card * (Nat.choose (n - I.card) m : ZMod p) = 0 := by
  have hR : ∀ R ∈ (Finset.univ : Finset (Fin n)).powersetCard (n - m),
      ∑ I ∈ R.powerset.filter (fun I => ∑ x ∈ I, S x = 0), (-1 : ZMod p) ^ I.card = 0 := by
    intro R hR
    rw [Finset.mem_powersetCard] at hR
    let e : Fin (n - m) ≃ R := (Fintype.equivFinOfCardEq (by simp [hR.2])).symm
    let SR : Fin (n - m) → (Fin r → ZMod q) := fun i => S (e i).val
    have hcong := olson_congruence_general p a q r (n - m) hq hl SR
    have hsum :
        ∑ I ∈ R.powerset.filter (fun I => ∑ x ∈ I, S x = 0), (-1 : ZMod p) ^ I.card =
        ∑ J ∈ Finset.univ.filter (fun J : Finset (Fin (n - m)) => ∑ i ∈ J, SR i = 0),
          (-1 : ZMod p) ^ J.card := by
      refine Finset.sum_bij (fun I _ => Finset.univ.filter (fun i : Fin (n - m) => (e i).val ∈ I))
        ?_ ?_ ?_ ?_
      · intro I hI
        simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_univ, true_and] at hI ⊢
        have hEq : ∑ i ∈ Finset.univ.filter (fun i : Fin (n - m) => (e i).val ∈ I), SR i =
            ∑ x ∈ I, S x := by
          refine Finset.sum_bij (fun i _ => (e i).val) ?_ ?_ ?_ ?_
          · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi; exact hi
          · intro a _ b _ h; exact e.injective (Subtype.ext h)
          · intro x hx
            refine ⟨e.symm ⟨x, hI.1 hx⟩, ?_, by simp⟩
            simp [hx]
          · intro i _; rfl
        rw [hEq, hI.2]
      · intro I₁ hI₁ I₂ hI₂ heq
        simp only [Finset.mem_filter, Finset.mem_powerset] at hI₁ hI₂
        ext x
        constructor
        · intro hx
          have hmem : e.symm ⟨x, hI₁.1 hx⟩ ∈
              Finset.univ.filter (fun i : Fin (n - m) => (e i).val ∈ I₁) := by simp [hx]
          rw [heq] at hmem
          simpa using hmem
        · intro hx
          have hmem : e.symm ⟨x, hI₂.1 hx⟩ ∈
              Finset.univ.filter (fun i : Fin (n - m) => (e i).val ∈ I₂) := by simp [hx]
          rw [← heq] at hmem
          simpa using hmem
      · intro J hJ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hJ
        let I : Finset (Fin n) := J.image (fun i => (e i).val)
        refine ⟨I, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_powerset]
          refine ⟨fun x hx => ?_, ?_⟩
          · rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
            exact (e i).property
          · rw [Finset.sum_image (fun a _ b _ h => e.injective (Subtype.ext h))]
            exact hJ
        · ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, I, Finset.mem_image]
          constructor
          · rintro ⟨j, hj, hij⟩
            have : j = i := e.injective (Subtype.ext hij)
            rwa [← this]
          · intro hi; exact ⟨i, hi, rfl⟩
      · intro I hI
        simp only [Finset.mem_filter, Finset.mem_powerset] at hI
        congr 1
        symm
        refine Finset.card_bij (fun i _ => (e i).val) ?_ ?_ ?_
        · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi; exact hi
        · intro a _ b _ h; exact e.injective (Subtype.ext h)
        · intro x hx
          refine ⟨e.symm ⟨x, hI.1 hx⟩, by simp [hx], by simp⟩
    rw [hsum, hcong]
  have htot :
      ∑ R ∈ (Finset.univ : Finset (Fin n)).powersetCard (n - m),
        ∑ I ∈ R.powerset.filter (fun I => ∑ x ∈ I, S x = 0), (-1 : ZMod p) ^ I.card = 0 :=
    Finset.sum_eq_zero hR
  have hswap :
      ∑ R ∈ (Finset.univ : Finset (Fin n)).powersetCard (n - m),
        ∑ I ∈ R.powerset.filter (fun I => ∑ x ∈ I, S x = 0), (-1 : ZMod p) ^ I.card =
      ∑ I ∈ Finset.univ.filter (fun I : Finset (Fin n) => ∑ x ∈ I, S x = 0),
        (-1 : ZMod p) ^ I.card * (Nat.choose (n - I.card) m : ZMod p) := by
    have h1 : ∀ R ∈ (Finset.univ : Finset (Fin n)).powersetCard (n - m),
        ∑ I ∈ R.powerset.filter (fun I => ∑ x ∈ I, S x = 0), (-1 : ZMod p) ^ I.card =
        ∑ I ∈ Finset.univ.filter (fun I : Finset (Fin n) => ∑ x ∈ I, S x = 0),
          if I ⊆ R then (-1 : ZMod p) ^ I.card else 0 := by
      intro R _
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext I
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_univ, true_and]
      tauto
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm,
        card_powersetCard_superset hm I]
  rw [← hswap]
  exact htot

/-- Grouped by cardinality: Olson's congruence for `C_p^3` summed over subsequences of length `n - m`. -/
theorem olson_zeroSumCount_congruence (p n m : ℕ) [Fact p.Prime]
    (hm : m ≤ n) (hl : 3 * p - 2 ≤ n - m) (S : Fin n → (Fin 3 → ZMod p)) :
    ∑ j ∈ Finset.range (n + 1),
      (-1 : ZMod p) ^ j * (Nat.choose (n - j) m : ZMod p) * (zeroSumCount S j : ZMod p) = 0 := by
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hl' : 3 * (p - 1) + 1 ≤ n - m := by omega
  have h := olson_sum_over_subseq p 1 p 3 n m (pow_one p).symm hm hl' S
  let s0 : Finset (Finset (Fin n)) := Finset.univ.filter (fun I : Finset (Fin n) => ∑ x ∈ I, S x = 0)
  have hgroup :
      ∑ I ∈ s0, (-1 : ZMod p) ^ I.card * (Nat.choose (n - I.card) m : ZMod p) =
      ∑ j ∈ Finset.range (n + 1),
        (-1 : ZMod p) ^ j * (Nat.choose (n - j) m : ZMod p) * (zeroSumCount S j : ZMod p) := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := s0) (g := Finset.card)
      (t := Finset.range (n + 1)) (fun I _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (by
        have hle : I.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ I
        simpa using hle)))]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hfilt :
        s0.filter (fun I => I.card = j) =
        Finset.univ.filter (fun I : Finset (Fin n) => I.card = j ∧ ∑ x ∈ I, S x = 0) := by
      ext I; simp [s0, and_comm]
    rw [hfilt]
    have hconst :
        ∑ I ∈ Finset.univ.filter (fun I : Finset (Fin n) => I.card = j ∧ ∑ x ∈ I, S x = 0),
          (-1 : ZMod p) ^ I.card * (Nat.choose (n - I.card) m : ZMod p) =
        ∑ _I ∈ Finset.univ.filter (fun I : Finset (Fin n) => I.card = j ∧ ∑ x ∈ I, S x = 0),
          (-1 : ZMod p) ^ j * (Nat.choose (n - j) m : ZMod p) := by
      refine Finset.sum_congr rfl fun I hI => ?_
      rw [Finset.mem_filter] at hI
      rw [hI.2.1]
    rw [hconst, Finset.sum_const, nsmul_eq_mul, mul_comm]
    rfl
  rw [← hgroup]
  exact h

/-- Grouped by cardinality: Olson's mod-`p` length-divisible congruence for `C_p^3` (from `C_p^4`),
summed over subsequences of length `n - m` (valid whenever `4 * p - 3 ≤ n - m`). -/
theorem olson_mod_p_zeroSumCount_congruence (p n m : ℕ) [Fact p.Prime]
    (hm : m ≤ n) (hl : 4 * p - 3 ≤ n - m) (S : Fin n → (Fin 3 → ZMod p)) :
    ∑ j ∈ (Finset.range (n + 1)).filter (fun j => p ∣ j),
      (-1 : ZMod p) ^ j * (Nat.choose (n - j) m : ZMod p) * (zeroSumCount S j : ZMod p) = 0 := by
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hl' : 4 * (p - 1) + 1 ≤ n - m := by omega
  let S4 : Fin n → (Fin 4 → ZMod p) := fun x => Fin.snoc (S x) 1
  have hS4 := olson_sum_over_subseq p 1 p 4 n m (pow_one p).symm hm hl' S4
  have hiff : ∀ I : Finset (Fin n),
      (∑ x ∈ I, S4 x = 0) ↔ (∑ x ∈ I, S x = 0 ∧ p ∣ I.card) := by
    intro I
    constructor
    · intro h0
      refine ⟨?_, ?_⟩
      · ext i
        have hi := congrArg (fun v : Fin 4 → ZMod p => v i.castSucc) h0
        simp only [Finset.sum_apply, S4, Fin.snoc_castSucc, Pi.zero_apply] at hi ⊢
        exact hi
      · have hlast := congrArg (fun v : Fin 4 → ZMod p => v (Fin.last 3)) h0
        simp only [Finset.sum_apply, S4, Fin.snoc_last, Finset.sum_const, nsmul_eq_mul, mul_one,
          Pi.zero_apply] at hlast
        exact (ZMod.natCast_eq_zero_iff I.card p).mp hlast
    · rintro ⟨hS, hdvd⟩
      ext k
      refine Fin.lastCases ?_ ?_ k
      · simp only [Finset.sum_apply, S4, Fin.snoc_last, Finset.sum_const, nsmul_eq_mul, mul_one,
          Pi.zero_apply]
        exact (ZMod.natCast_eq_zero_iff I.card p).mpr hdvd
      · intro i
        have hi := congrArg (fun v : Fin 3 → ZMod p => v i) hS
        simp only [Finset.sum_apply, S4, Fin.snoc_castSucc, Pi.zero_apply] at hi ⊢
        exact hi
  let s0 : Finset (Finset (Fin n)) :=
    Finset.univ.filter (fun I : Finset (Fin n) => ∑ x ∈ I, S x = 0 ∧ p ∣ I.card)
  have hfilt_eq :
      Finset.univ.filter (fun I : Finset (Fin n) => ∑ x ∈ I, S4 x = 0) = s0 := by
    ext I; simp [s0, hiff]
  rw [hfilt_eq] at hS4
  have hgroup :
      ∑ I ∈ s0, (-1 : ZMod p) ^ I.card * (Nat.choose (n - I.card) m : ZMod p) =
      ∑ j ∈ (Finset.range (n + 1)).filter (fun j => p ∣ j),
        (-1 : ZMod p) ^ j * (Nat.choose (n - j) m : ZMod p) * (zeroSumCount S j : ZMod p) := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := s0) (g := Finset.card)
      (t := (Finset.range (n + 1)).filter (fun j => p ∣ j))
      (fun I hI => by
        simp only [s0, Finset.mem_filter, Finset.mem_univ, true_and] at hI ⊢
        refine ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ?_), hI.2⟩
        have hle : I.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ I
        simpa using hle)]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_filter] at hj
    have hfilt :
        s0.filter (fun I => I.card = j) =
        Finset.univ.filter (fun I : Finset (Fin n) => I.card = j ∧ ∑ x ∈ I, S x = 0) := by
      ext I
      simp only [s0, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h2, h1⟩
      · rintro ⟨h2, h1⟩; exact ⟨⟨h1, h2 ▸ hj.2⟩, h2⟩
    rw [hfilt]
    have hconst :
        ∑ I ∈ Finset.univ.filter (fun I : Finset (Fin n) => I.card = j ∧ ∑ x ∈ I, S x = 0),
          (-1 : ZMod p) ^ I.card * (Nat.choose (n - I.card) m : ZMod p) =
        ∑ _I ∈ Finset.univ.filter (fun I : Finset (Fin n) => I.card = j ∧ ∑ x ∈ I, S x = 0),
          (-1 : ZMod p) ^ j * (Nat.choose (n - j) m : ZMod p) := by
      refine Finset.sum_congr rfl fun I hI => ?_
      rw [Finset.mem_filter] at hI
      rw [hI.2.1]
    rw [hconst, Finset.sum_const, nsmul_eq_mul, mul_comm]
    rfl
  rw [← hgroup]
  exact hS4

end GroupRing

end DavenportC53
