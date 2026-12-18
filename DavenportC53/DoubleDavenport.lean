/-
Copyright (c) 2026 Chucheng Xiang. All rights reserved.
Released under MIT license as described in the file LICENSE.
Ported to Lean v4.36.0 module system from xccElephant/davenport-c53-lean (MIT).
-/
module

public import Mathlib
public import DavenportC53.Defs
public import DavenportC53.GroupRingOlson

@[expose] public section

open scoped BigOperators

/-!
# Exact Second Davenport Bound (`D_2(C_p^3)`) and BSP Lemma 2.1

This module proves:
1. `lucas_zmod` and helper binomial congruences mod `p`.
2. `chu_vandermonde_neg`: the Chu–Vandermonde identity for negative binomial weights.
3. `kDavenport_two_le` (Lemma 4 / Zhao's Lemma generalized):
   For every prime `p ≥ 5`, `D_2(C_p^3) ≤ (9 * p - 5) / 2`.
4. `sLeConstant_bsp_le` (Lemma 5 / Bhowmik–Schlage-Puchta 2012 Lemma 2.1):
   For every odd prime `p ≥ 3`, `s_{≤ (3 * p - 1) / 2}(C_p^3) ≤ 6 * p - 3`.
-/

namespace DavenportC53

section LucasHelpers

/-- Lucas's theorem in `ZMod p`. -/
lemma lucas_zmod (p n k : ℕ) [Fact p.Prime] :
    (Nat.choose n k : ZMod p) =
      (Nat.choose (n % p) (k % p) : ZMod p) * (Nat.choose (n / p) (k / p) : ZMod p) := by
  have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p) (n := n) (k := k)
  rw [← Nat.cast_mul]
  exact (ZMod.natCast_eq_natCast_iff _ _ p).mpr h

/-- For `0 ≤ j ≤ p - 1`, `C(p - 1, j) ≡ (-1)^j (mod p)`. -/
lemma choose_p_sub_one_zmod (p j : ℕ) [Fact p.Prime] (hj : j ≤ p - 1) :
    (Nat.choose (p - 1) j : ZMod p) = (-1 : ZMod p) ^ j := by
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  induction j with
  | zero => simp
  | succ j ih =>
    have hj' : j ≤ p - 1 := by omega
    have hmul : (j + 1) * Nat.choose (p - 1) (j + 1) = (p - 1 - j) * Nat.choose (p - 1) j := by
      have h2 := Nat.choose_succ_right_eq (p - 1) j
      linarith
    have hcast := congrArg (Nat.cast (R := ZMod p)) hmul
    simp only [Nat.cast_mul, ih hj'] at hcast
    have hsub : ((p - 1 - j : ℕ) : ZMod p) = -((j + 1 : ℕ) : ZMod p) := by
      have hsum : (p - 1 - j) + (j + 1) = p := by omega
      have hsum_z := congrArg (Nat.cast (R := ZMod p)) hsum
      rw [Nat.cast_add, ZMod.natCast_self] at hsum_z
      exact eq_neg_of_add_eq_zero_left hsum_z
    rw [hsub] at hcast
    have hne : ((j + 1 : ℕ) : ZMod p) ≠ 0 := by
      intro hz
      have hdvd := (ZMod.natCast_eq_zero_iff (j + 1) p).mp hz
      have hlt : j + 1 < p := by omega
      have := Nat.eq_zero_of_dvd_of_lt hdvd hlt
      omega
    have htarget : ((j + 1 : ℕ) : ZMod p) * (Nat.choose (p - 1) (j + 1) : ZMod p) =
        ((j + 1 : ℕ) : ZMod p) * (-1 : ZMod p) ^ (j + 1) := by
      rw [hcast, pow_succ']
      ring
    exact mul_left_cancel₀ hne htarget

/-- For `0 ≤ j ≤ p - 2`, `C(p - 2, j) ≡ (-1)^j * (j + 1) (mod p)`. -/
lemma choose_p_sub_two_zmod (p j : ℕ) [Fact p.Prime] (hj : j ≤ p - 2) :
    (Nat.choose (p - 2) j : ZMod p) = (-1 : ZMod p) ^ j * ((j + 1 : ℕ) : ZMod p) := by
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  induction j with
  | zero => simp
  | succ j ih =>
    have hpas : Nat.choose (p - 1) (j + 1) = Nat.choose (p - 2) j + Nat.choose (p - 2) (j + 1) := by
      have hp1 : p - 1 = (p - 2) + 1 := by omega
      rw [hp1, Nat.choose_succ_succ]
    have hcast := congrArg (Nat.cast (R := ZMod p)) hpas
    rw [Nat.cast_add, choose_p_sub_one_zmod p (j + 1) (by omega), ih (by omega)] at hcast
    have hsol : (Nat.choose (p - 2) (j + 1) : ZMod p) =
        (-1 : ZMod p) ^ (j + 1) - (-1 : ZMod p) ^ j * ((j + 1 : ℕ) : ZMod p) :=
      eq_sub_of_add_eq' hcast.symm
    rw [hsol, pow_succ']
    push_cast
    ring

end LucasHelpers

section ChuVandermonde

/-- Negative-binomial Chu–Vandermonde sum `∑_{r=0}^d (-1)^{d-r} C(k+d-r-1, d-r) C(x, r)`. -/
def cvSum (k d x : ℕ) : ℤ :=
  ∑ r ∈ Finset.range (d + 1),
    (-1 : ℤ) ^ (d - r) * (Nat.choose (k + d - r - 1) (d - r) : ℤ) * (Nat.choose x r : ℤ)

lemma cvSum_zero_d (k x : ℕ) : cvSum k 0 x = 1 := by
  simp [cvSum]

lemma cvSum_zero_x (k d : ℕ) :
    cvSum k d 0 = (-1 : ℤ) ^ d * (Nat.choose (k + d - 1) d : ℤ) := by
  unfold cvSum
  rw [Finset.sum_eq_single 0]
  · simp
  · intro r _ hr
    have h0 : Nat.choose 0 r = 0 := Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hr)
    simp [h0]
  · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos d)) h0

lemma cvSum_one (d x : ℕ) (hx : 1 ≤ x) :
    cvSum 1 d x = (Nat.choose (x - 1) d : ℤ) := by
  induction d with
  | zero => simp [cvSum]
  | succ d ih =>
    unfold cvSum
    rw [Finset.sum_range_succ]
    have hlast : (-1 : ℤ) ^ (d + 1 - (d + 1)) *
        (Nat.choose (1 + (d + 1) - (d + 1) - 1) (d + 1 - (d + 1)) : ℤ) *
        (Nat.choose x (d + 1) : ℤ) = (Nat.choose x (d + 1) : ℤ) := by simp
    rw [hlast]
    have hprev :
        ∑ r ∈ Finset.range (d + 1),
          (-1 : ℤ) ^ (d + 1 - r) * (Nat.choose (1 + (d + 1) - r - 1) (d + 1 - r) : ℤ) *
            (Nat.choose x r : ℤ) = - cvSum 1 d x := by
      unfold cvSum
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun r hr => ?_
      rw [Finset.mem_range] at hr
      have h1 : d + 1 - r = (d - r) + 1 := by omega
      have h2 : 1 + (d + 1) - r - 1 = d + 1 - r := by omega
      have h3 : 1 + d - r - 1 = d - r := by omega
      rw [h2, h3, Nat.choose_self, Nat.choose_self, h1, pow_succ']
      ring
    rw [hprev, ih]
    have hpas : Nat.choose x (d + 1) = Nat.choose (x - 1) d + Nat.choose (x - 1) (d + 1) := by
      have hx1 : x = (x - 1) + 1 := by omega
      conv_lhs => rw [hx1]
      exact Nat.choose_succ_succ (x - 1) d
    have hcast := congrArg (Nat.cast (R := ℤ)) hpas
    rw [Nat.cast_add] at hcast
    linarith

lemma cvSum_succ_add (k d x : ℕ) (hk : 1 ≤ k) :
    cvSum (k + 1) (d + 1) x + cvSum (k + 1) d x = cvSum k (d + 1) x := by
  unfold cvSum
  rw [Finset.sum_range_succ (n := d + 1), Finset.sum_range_succ (n := d + 1)]
  have hlast1 : (-1 : ℤ) ^ (d + 1 - (d + 1)) *
      (Nat.choose (k + 1 + (d + 1) - (d + 1) - 1) (d + 1 - (d + 1)) : ℤ) *
      (Nat.choose x (d + 1) : ℤ) = (Nat.choose x (d + 1) : ℤ) := by simp
  have hlast2 : (-1 : ℤ) ^ (d + 1 - (d + 1)) *
      (Nat.choose (k + (d + 1) - (d + 1) - 1) (d + 1 - (d + 1)) : ℤ) *
      (Nat.choose x (d + 1) : ℤ) = (Nat.choose x (d + 1) : ℤ) := by simp
  rw [hlast1, hlast2]
  have hcomb :
      (∑ r ∈ Finset.range (d + 1),
        (-1 : ℤ) ^ (d + 1 - r) * (Nat.choose (k + 1 + (d + 1) - r - 1) (d + 1 - r) : ℤ) *
          (Nat.choose x r : ℤ)) +
      (∑ r ∈ Finset.range (d + 1),
        (-1 : ℤ) ^ (d - r) * (Nat.choose (k + 1 + d - r - 1) (d - r) : ℤ) *
          (Nat.choose x r : ℤ)) =
      ∑ r ∈ Finset.range (d + 1),
        (-1 : ℤ) ^ (d + 1 - r) * (Nat.choose (k + (d + 1) - r - 1) (d + 1 - r) : ℤ) *
          (Nat.choose x r : ℤ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [Finset.mem_range] at hr
    have h1 : d + 1 - r = (d - r) + 1 := by omega
    have ha : k + 1 + (d + 1) - r - 1 = (k + d - r) + 1 := by omega
    have hb : k + 1 + d - r - 1 = k + d - r := by omega
    have hc : k + (d + 1) - r - 1 = k + d - r := by omega
    rw [ha, hb, hc, h1, Nat.choose_succ_succ, Nat.cast_add, pow_succ']
    ring
  linarith

/-- **Chu–Vandermonde identity** for `k ≥ 1` and `x ≥ k`:
`∑_{r=0}^d (-1)^{d-r} C(k+d-r-1, d-r) C(x, r) = C(x - k, d)`. -/
theorem cvSum_eq_choose (k d x : ℕ) (hk : 1 ≤ k) (hx : k ≤ x) :
    cvSum k d x = (Nat.choose (x - k) d : ℤ) := by
  induction k generalizing d with
  | zero => omega
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0; exact cvSum_one d x hx
    · have hk1 : 1 ≤ k := by omega
      induction d with
      | zero => simp [cvSum]
      | succ d ihd =>
        have hrec := cvSum_succ_add k d x hk1
        have hih := ih (d + 1) hk1 (by omega)
        have hpas : Nat.choose (x - k) (d + 1) =
            Nat.choose (x - (k + 1)) d + Nat.choose (x - (k + 1)) (d + 1) := by
          have heq : x - k = (x - (k + 1)) + 1 := by omega
          rw [heq, Nat.choose_succ_succ]
        have hcast := congrArg (Nat.cast (R := ℤ)) hpas
        rw [Nat.cast_add] at hcast
        linarith

end ChuVandermonde

section DoubleDavenport

/-- **Lemma 4 (Exact `D_2(C_p^3) ≤ (9 * p - 5) / 2` for all primes `p ≥ 5`)**:
Proved from scratch via Olson's congruence, Chu–Vandermonde elimination, and Lucas's theorem. -/
theorem kDavenport_two_le (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) :
    kDavenport 2 (Fin 3 → ZMod p) ≤ (9 * p - 5) / 2 := by
  have hp_prime : p.Prime := Fact.out
  have hp_odd : Odd p := hp_prime.odd_of_ne_two (by omega)
  rcases hp_odd with ⟨m, hm_eq⟩
  have hm2 : 2 ≤ m := by omega
  have hlen : (9 * p - 5) / 2 = 9 * m + 2 := by omega
  rw [hlen]
  apply kDavenport_le_of_forall
  intro S
  -- Form the zero-sum sequence T of length n = 9m + 3 = (9p - 3)/2
  let n : ℕ := 9 * m + 3
  let T : Fin n → (Fin 3 → ZMod p) := Fin.snoc S (-(∑ x : Fin (9 * m + 2), S x))
  have hTsum : ∑ x : Fin n, T x = 0 := by
    rw [Fin.sum_univ_castSucc]
    simp [T]
  -- Parameters k = 3m + 2 = (3p + 1)/2, d = 3m + 1 = (3p - 1)/2
  let k : ℕ := 3 * m + 2
  let d : ℕ := 3 * m + 1
  -- Claim: T has a nonempty zero-sum subsequence U of length ≤ k - 1 = 3m + 1
  have hU_exists : ∃ U : Finset (Fin n), U.Nonempty ∧ U.card ≤ k - 1 ∧ ∑ x ∈ U, T x = 0 := by
    by_contra hno
    push Not at hno
    -- Thus zeroSumCount T j = 0 for all 1 ≤ j ≤ k - 1
    have hlow : ∀ j : ℕ, 1 ≤ j → j ≤ k - 1 → zeroSumCount T j = 0 := by
      intro j hj1 hj2
      unfold zeroSumCount
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro I _ hI
      exact hno I (Finset.card_pos.mp (by omega)) (by omega) hI.2
    -- By complementation in T (since ∑ T = 0), zeroSumCount T j = 0 for n - (k - 1) ≤ j ≤ n - 1
    have hhigh : ∀ j : ℕ, n - (k - 1) ≤ j → j ≤ n - 1 → zeroSumCount T j = 0 := by
      intro j hj1 hj2
      unfold zeroSumCount
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro I _ hI
      let J := Finset.univ \ I
      have hJcard : J.card = n - j := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ I), Finset.card_univ, Fintype.card_fin,
            hI.1]
      have hJsum : ∑ x ∈ J, T x = 0 := by
        have hsplit := Finset.sum_sdiff (Finset.subset_univ I) (f := T)
        rw [hI.2, add_zero] at hsplit
        rw [hsplit, hTsum]
      exact hno J (Finset.card_pos.mp (by omega)) (by omega) hJsum
    -- zeroSumCount T 0 = 1 and zeroSumCount T n = 1
    have hN0 : zeroSumCount T 0 = 1 := by
      unfold zeroSumCount
      have : Finset.univ.filter (fun I : Finset (Fin n) => I.card = 0 ∧ ∑ x ∈ I, T x = 0) = {∅} := by
        ext I
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Finset.card_eq_zero]
        exact ⟨And.left, by rintro rfl; exact ⟨rfl, Finset.sum_empty⟩⟩
      rw [this, Finset.card_singleton]
    have hNn : zeroSumCount T n = 1 := by
      unfold zeroSumCount
      have : Finset.univ.filter (fun I : Finset (Fin n) => I.card = n ∧ ∑ x ∈ I, T x = 0) =
          {Finset.univ} := by
        ext I
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro h
          exact Finset.eq_univ_of_card I (by simpa using h.1)
        · rintro rfl; exact ⟨by simp, hTsum⟩
      rw [this, Finset.card_singleton]
    -- For every r ≤ d, note 3p - 2 = 6m + 1 ≤ n - r (since n - d = 6m + 2)
    have hOlson : ∀ r ∈ Finset.range (d + 1),
        ∑ j ∈ Finset.range (n + 1),
          (-1 : ZMod p) ^ j * (Nat.choose (n - j) r : ZMod p) * (zeroSumCount T j : ZMod p) = 0 := by
      intro r hr
      rw [Finset.mem_range] at hr
      exact olson_zeroSumCount_congruence p n r (by omega) (by omega) T
    -- Take the weighted sum over r ∈ range (d + 1) with weight (-1)^(d-r) * C(k+d-r-1, d-r)
    have hcomb :
        ∑ r ∈ Finset.range (d + 1),
          ((-1 : ZMod p) ^ (d - r) * (Nat.choose (k + d - r - 1) (d - r) : ZMod p)) *
            (∑ j ∈ Finset.range (n + 1),
              (-1 : ZMod p) ^ j * (Nat.choose (n - j) r : ZMod p) * (zeroSumCount T j : ZMod p)) = 0 :=
      Finset.sum_eq_zero fun r hr => by rw [hOlson r hr, mul_zero]
    -- Swap sums over r and j
    have hswap :
        ∑ j ∈ Finset.range (n + 1),
          (-1 : ZMod p) ^ j * (zeroSumCount T j : ZMod p) * ((cvSum k d (n - j) : ℤ) : ZMod p) = 0 := by
      rw [← hcomb]
      have h1 : ∀ r ∈ Finset.range (d + 1),
          ((-1 : ZMod p) ^ (d - r) * (Nat.choose (k + d - r - 1) (d - r) : ZMod p)) *
            (∑ j ∈ Finset.range (n + 1),
              (-1 : ZMod p) ^ j * (Nat.choose (n - j) r : ZMod p) * (zeroSumCount T j : ZMod p)) =
          ∑ j ∈ Finset.range (n + 1),
            (-1 : ZMod p) ^ j * (zeroSumCount T j : ZMod p) *
              ((-1 : ZMod p) ^ (d - r) * (Nat.choose (k + d - r - 1) (d - r) : ZMod p) *
                (Nat.choose (n - j) r : ZMod p)) := by
        intro r _
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.mul_sum]
      congr 1
      unfold cvSum
      push_cast
      rfl
    -- Every term j ∉ {0, n} vanishes!
    have hvanish : ∀ j ∈ Finset.range (n + 1), j ≠ 0 → j ≠ n →
        (-1 : ZMod p) ^ j * (zeroSumCount T j : ZMod p) * ((cvSum k d (n - j) : ℤ) : ZMod p) = 0 := by
      intro j hj hj0 hjn
      rw [Finset.mem_range] at hj
      by_cases h1 : j ≤ k - 1
      · rw [hlow j (by omega) h1]; simp
      · by_cases h2 : n - (k - 1) ≤ j
        · rw [hhigh j h2 (by omega)]; simp
        · -- Now k ≤ j ≤ n - k, so k ≤ n - j and n - j - k < d
          have hcv := cvSum_eq_choose k d (n - j) (by omega) (by omega)
          have hzero_ch : Nat.choose (n - j - k) d = 0 := Nat.choose_eq_zero_of_lt (by omega)
          rw [hcv, hzero_ch]; simp
    -- Isolate j = 0 and j = n in hswap
    have h0n :
        (-1 : ZMod p) ^ 0 * (zeroSumCount T 0 : ZMod p) * ((cvSum k d (n - 0) : ℤ) : ZMod p) +
        (-1 : ZMod p) ^ n * (zeroSumCount T n : ZMod p) * ((cvSum k d (n - n) : ℤ) : ZMod p) = 0 := by
      rw [← hswap]
      symm
      rw [← Finset.sum_subset (s₁ := ({0, n} : Finset ℕ)) (s₂ := Finset.range (n + 1))]
      · rw [Finset.sum_pair (by omega)]
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rw [Finset.mem_range]
        rcases hx with rfl | rfl <;> omega
      · intro j hj hnot
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        exact hvanish j hj hnot.1 hnot.2
    -- Simplify the two surviving terms!
    rw [Nat.sub_zero, Nat.sub_self, hN0, hNn, pow_zero, one_mul, Nat.cast_one, one_mul, mul_one,
        cvSum_eq_choose k d n (by omega) (by omega), cvSum_zero_x k d] at h0n
    push_cast at h0n
    -- Note (-1)^n * (-1)^d = (-1)^(12m + 4) = 1
    have hsign : (-1 : ZMod p) ^ n * (-1 : ZMod p) ^ d = 1 := by
      rw [← pow_add]
      have heven : Even (n + d) := ⟨6 * m + 2, by omega⟩
      exact heven.neg_one_pow
    have hsum_ch : (Nat.choose (n - k) d : ZMod p) + (Nat.choose (k + d - 1) d : ZMod p) = 0 := by
      have : (-1 : ZMod p) ^ n * ((-1 : ZMod p) ^ d * (Nat.choose (k + d - 1) d : ZMod p)) =
          (Nat.choose (k + d - 1) d : ZMod p) := by
        rw [← mul_assoc, hsign, one_mul]
      rw [this] at h0n
      exact h0n
    -- Compute both binomial coefficients mod p via Lucas's theorem!
    -- n - k = 6m + 1 = 3p - 2, d = 3m + 1 = (3p - 1)/2
    -- By symmetry C(3p - 2, 3m + 1) = C(3p - 2, 3m) = C(2p + (p - 2), 1*p + (m - 1))
    have hch1 : (Nat.choose (n - k) d : ZMod p) =
        2 * (-1 : ZMod p) ^ (m - 1) * (m : ZMod p) := by
      have hsymm : Nat.choose (n - k) d = Nat.choose (3 * p - 2) (3 * m) := by
        have h1 : n - k = 3 * p - 2 := by omega
        have h2 : d = (3 * p - 2) - 3 * m := by omega
        rw [h1, h2, Nat.choose_symm (by omega)]
      rw [hsymm, lucas_zmod p (3 * p - 2) (3 * m)]
      have hmod1 : (3 * p - 2) % p = p - 2 := by
        have : 3 * p - 2 = (p - 2) + p * 2 := by omega
        rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      have hdiv1 : (3 * p - 2) / p = 2 := by
        have : 3 * p - 2 = (p - 2) + p * 2 := by omega
        rw [this, Nat.add_mul_div_left _ _ hp_prime.pos, Nat.div_eq_of_lt (by omega), zero_add]
      have hmod2 : (3 * m) % p = m - 1 := by
        have : 3 * m = (m - 1) + p * 1 := by omega
        rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      have hdiv2 : (3 * m) / p = 1 := by
        have : 3 * m = (m - 1) + p * 1 := by omega
        rw [this, Nat.add_mul_div_left _ _ hp_prime.pos, Nat.div_eq_of_lt (by omega), zero_add]
      rw [hmod1, hdiv1, hmod2, hdiv2, choose_p_sub_two_zmod p (m - 1) (by omega)]
      have h21 : Nat.choose 2 1 = 2 := by decide
      have hm1 : m - 1 + 1 = m := by omega
      rw [h21, hm1]
      push_cast
      ring
    -- k + d - 1 = 6m + 2 = 3p - 1 = 2p + (p - 1), d = 3m + 1 = 1*p + m
    have hch2 : (Nat.choose (k + d - 1) d : ZMod p) = 2 * (-1 : ZMod p) ^ m := by
      have heq : k + d - 1 = 3 * p - 1 := by omega
      rw [heq, lucas_zmod p (3 * p - 1) d]
      have hmod1 : (3 * p - 1) % p = p - 1 := by
        have : 3 * p - 1 = (p - 1) + p * 2 := by omega
        rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      have hdiv1 : (3 * p - 1) / p = 2 := by
        have : 3 * p - 1 = (p - 1) + p * 2 := by omega
        rw [this, Nat.add_mul_div_left _ _ hp_prime.pos, Nat.div_eq_of_lt (by omega), zero_add]
      have hmod2 : d % p = m := by
        have : d = m + p * 1 := by omega
        rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      have hdiv2 : d / p = 1 := by
        have : d = m + p * 1 := by omega
        rw [this, Nat.add_mul_div_left _ _ hp_prime.pos, Nat.div_eq_of_lt (by omega), zero_add]
      rw [hmod1, hdiv1, hmod2, hdiv2, choose_p_sub_one_zmod p m (by omega)]
      have h21 : Nat.choose 2 1 = 2 := by decide
      rw [h21]
      push_cast
      ring
    -- Combine: 2 * (-1)^(m-1) * m + 2 * (-1)^m = (-1)^m * (2 - 2m) = (-1)^m * 3 ≠ 0 in ZMod p!
    rw [hch1, hch2] at hsum_ch
    have h2m : (2 : ZMod p) * (m : ZMod p) = -1 := by
      have hcast := congrArg (Nat.cast (R := ZMod p)) hm_eq
      simp only [ZMod.natCast_self, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at hcast
      exact eq_neg_of_add_eq_zero_left hcast.symm
    have hpow : (-1 : ZMod p) ^ m = -((-1 : ZMod p) ^ (m - 1)) := by
      have hm_eq' : m = (m - 1) + 1 := by omega
      conv_lhs => rw [hm_eq', pow_succ']
      ring
    have h3 : (3 : ZMod p) * (-1 : ZMod p) ^ m = 0 := by
      calc (3 : ZMod p) * (-1 : ZMod p) ^ m
          = (2 - (2 : ZMod p) * (m : ZMod p)) * (-1 : ZMod p) ^ m := by rw [h2m]; ring
        _ = 2 * (-1 : ZMod p) ^ (m - 1) * (m : ZMod p) + 2 * (-1 : ZMod p) ^ m := by
            rw [hpow]; ring
        _ = 0 := hsum_ch
    have hpow_ne : (-1 : ZMod p) ^ m ≠ 0 := pow_ne_zero m (by
      intro h; have := congrArg (fun x : ZMod p => -x) h; simp at this)
    have h3_zero : (3 : ZMod p) = 0 := (mul_eq_zero.mp h3).resolve_right hpow_ne
    have hdvd3 : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp (by simpa using h3_zero)
    have := Nat.le_of_dvd (by decide) hdvd3
    omega
  -- Now partition T = U ∪ V ∪ W into 3 pairwise disjoint nonempty zero-sums!
  rcases hU_exists with ⟨U, hUne, hUcard, hUsum⟩
  let C : Finset (Fin n) := Finset.univ \ U
  have hCcard : 3 * p - 1 ≤ C.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ U), Finset.card_univ, Fintype.card_fin]
    omega
  have hCsum : ∑ x ∈ C, T x = 0 := by
    have hsplit := Finset.sum_sdiff (Finset.subset_univ U) (f := T)
    rw [hUsum, add_zero] at hsplit
    rw [hsplit, hTsum]
  -- Pick x₀ ∈ C; C.erase x₀ has size ≥ 3p - 2 = D(C_p^3), so it has a nonempty zero-sum V
  obtain ⟨x₀, hx₀⟩ : C.Nonempty := Finset.card_pos.mp (by omega)
  let C' := C.erase x₀
  have hC'_card : 3 * p - 2 ≤ C'.card := by
    have h1 : C'.card + 1 = C.card := Finset.card_erase_add_one hx₀
    omega
  let e : Fin C'.card ≃ C' := (Fintype.equivFinOfCardEq (by simp)).symm
  have hD : Constant53.davenportConstant (Fin 3 → ZMod p) ≤ C'.card := by
    rw [davenportConstant_prime p]
    exact hC'_card
  obtain ⟨V₀, hV₀ne, hV₀sum⟩ :=
    hasZeroSum_of_davenportConstant_le (G := Fin 3 → ZMod p) hD (fun i => T (e i).val)
  let emb : Fin C'.card ↪ Fin n := ⟨fun i => (e i).val, fun a b h => e.injective (Subtype.ext h)⟩
  let V : Finset (Fin n) := V₀.map emb
  have hVsub : V ⊆ C' := by
    intro x hx
    rcases Finset.mem_map.mp hx with ⟨i, _, rfl⟩
    exact (e i).property
  have hVsubC : V ⊆ C := hVsub.trans (Finset.erase_subset x₀ C)
  have hVne : V.Nonempty := hV₀ne.map
  have hVsum : ∑ x ∈ V, T x = 0 := by rw [Finset.sum_map]; exact hV₀sum
  let W : Finset (Fin n) := C \ V
  have hWne : W.Nonempty := ⟨x₀, Finset.mem_sdiff.mpr ⟨hx₀, fun hx => (Finset.mem_erase.mp (hVsub hx)).1 rfl⟩⟩
  have hWsum : ∑ x ∈ W, T x = 0 := by
    have hsplit := Finset.sum_sdiff hVsubC (f := T)
    rw [hVsum, add_zero] at hsplit
    rw [hsplit, hCsum]
  -- U, V, W are pairwise disjoint nonempty zero-sums in T; at most one contains Fin.last (9m+2)!
  have hUV : Disjoint U V := Finset.disjoint_sdiff.mono_right hVsubC
  have hUW : Disjoint U W := Finset.disjoint_sdiff.mono_right Finset.sdiff_subset
  have hVW : Disjoint V W := Finset.disjoint_sdiff
  -- Helper: any subset A of Fin n avoiding Fin.last (9m+2) pulls back to Fin (9m+2)
  have pullback : ∀ A : Finset (Fin n), Fin.last (9 * m + 2) ∉ A →
      ∃ A' : Finset (Fin (9 * m + 2)),
        A'.Nonempty ↔ A.Nonempty ∧
        (∑ x ∈ A', S x = ∑ y ∈ A, T y) ∧
        (∀ x : Fin (9 * m + 2), x ∈ A' ↔ x.castSucc ∈ A) := by
    intro A hA
    let A' : Finset (Fin (9 * m + 2)) := Finset.univ.filter (fun x : Fin (9 * m + 2) => x.castSucc ∈ A)
    refine ⟨A', ?_⟩
    have hmem : ∀ x : Fin (9 * m + 2), x ∈ A' ↔ x.castSucc ∈ A := fun x => by simp [A']
    have hsum : ∑ x ∈ A', S x = ∑ y ∈ A, T y := by
      refine Finset.sum_bij (fun x _ => x.castSucc) ?_ ?_ ?_ ?_
      · intro x hx; exact (hmem x).mp hx
      · intro a _ b _ h; exact Fin.castSucc_injective _ h
      · intro y hy
        have hne' : y ≠ Fin.last (9 * m + 2) := fun h => hA (h ▸ hy)
        have hlt : y.val < 9 * m + 2 := by
          have := y.isLt
          have : y.val ≠ 9 * m + 2 := fun h => hne' (Fin.ext h)
          omega
        refine ⟨⟨y.val, hlt⟩, ?_, Fin.ext rfl⟩
        rw [hmem]
        have hcast : (⟨y.val, hlt⟩ : Fin (9 * m + 2)).castSucc = y := Fin.ext rfl
        rw [hcast]; exact hy
      · intro x _; simp [T]
    have hne_iff : A'.Nonempty ↔ A.Nonempty := by
      constructor
      · rintro ⟨x, hx⟩; exact ⟨x.castSucc, (hmem x).mp hx⟩
      · rintro ⟨y, hy⟩
        have hne' : y ≠ Fin.last (9 * m + 2) := fun h => hA (h ▸ hy)
        have hlt : y.val < 9 * m + 2 := by
          have := y.isLt
          have : y.val ≠ 9 * m + 2 := fun h => hne' (Fin.ext h)
          omega
        refine ⟨⟨y.val, hlt⟩, (hmem _).mpr ?_⟩
        have hcast : (⟨y.val, hlt⟩ : Fin (9 * m + 2)).castSucc = y := Fin.ext rfl
        rw [hcast]; exact hy
    exact ⟨fun h => ⟨hne_iff.mp h, hsum, hmem⟩, fun h => hne_iff.mpr h.1⟩
  -- Better: directly pick the 2 of {U, V, W} that avoid Fin.last (9*m+2)
  have mkPair : ∀ A B : Finset (Fin n),
      A.Nonempty → B.Nonempty → ∑ y ∈ A, T y = 0 → ∑ y ∈ B, T y = 0 →
      Disjoint A B → Fin.last (9 * m + 2) ∉ A → Fin.last (9 * m + 2) ∉ B →
      HasDisjointZeroSums 2 S := by
    intro A B hAne hBne hAsum hBsum hAB hAn hBn
    let A' : Finset (Fin (9 * m + 2)) := Finset.univ.filter (fun x : Fin (9 * m + 2) => x.castSucc ∈ A)
    let B' : Finset (Fin (9 * m + 2)) := Finset.univ.filter (fun x : Fin (9 * m + 2) => x.castSucc ∈ B)
    have lift_ne : ∀ (X : Finset (Fin n)), X.Nonempty → Fin.last (9 * m + 2) ∉ X →
        (Finset.univ.filter (fun x : Fin (9 * m + 2) => x.castSucc ∈ X)).Nonempty := by
      intro X ⟨y, hy⟩ hXn
      have hne' : y ≠ Fin.last (9 * m + 2) := fun h => hXn (h ▸ hy)
      have hlt : y.val < 9 * m + 2 := by
        have := y.isLt; have : y.val ≠ 9 * m + 2 := fun h => hne' (Fin.ext h); omega
      refine ⟨⟨y.val, hlt⟩, ?_⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hcast : (⟨y.val, hlt⟩ : Fin (9 * m + 2)).castSucc = y := Fin.ext rfl
      rw [hcast]; exact hy
    have lift_sum : ∀ (X : Finset (Fin n)), Fin.last (9 * m + 2) ∉ X → ∑ y ∈ X, T y = 0 →
        ∑ x ∈ Finset.univ.filter (fun x : Fin (9 * m + 2) => x.castSucc ∈ X), S x = 0 := by
      intro X hXn hXsum
      rw [← hXsum]
      refine Finset.sum_bij (fun x _ => x.castSucc) ?_ ?_ ?_ ?_
      · intro x hx; exact (Finset.mem_filter.mp hx).2
      · intro a _ b _ h; exact Fin.castSucc_injective _ h
      · intro y hy
        have hne' : y ≠ Fin.last (9 * m + 2) := fun h => hXn (h ▸ hy)
        have hlt : y.val < 9 * m + 2 := by
          have := y.isLt; have : y.val ≠ 9 * m + 2 := fun h => hne' (Fin.ext h); omega
        refine ⟨⟨y.val, hlt⟩, ?_, Fin.ext rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hcast : (⟨y.val, hlt⟩ : Fin (9 * m + 2)).castSucc = y := Fin.ext rfl
        rw [hcast]; exact hy
      · intro x _; simp [T]
    have hdisj' : Disjoint A' B' := by
      rw [Finset.disjoint_left]
      intro x hxA hxB
      exact Finset.disjoint_left.mp hAB (Finset.mem_filter.mp hxA).2 (Finset.mem_filter.mp hxB).2
    refine ⟨![A', B'], ?_, ?_, ?_⟩
    · intro i; fin_cases i
      · exact lift_ne A hAne hAn
      · exact lift_ne B hBne hBn
    · intro i; fin_cases i
      · exact lift_sum A hAn hAsum
      · exact lift_sum B hBn hBsum
    · intro i j hij; fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact hdisj'
      · exact hdisj'.symm
      · exact absurd rfl hij
  by_cases hUlast : Fin.last (9 * m + 2) ∈ U
  · exact mkPair V W hVne hWne hVsum hWsum hVW
      (Finset.disjoint_left.mp hUV hUlast) (Finset.disjoint_left.mp hUW hUlast)
  · by_cases hVlast : Fin.last (9 * m + 2) ∈ V
    · exact mkPair U W hUne hWne hUsum hWsum hUW hUlast (Finset.disjoint_left.mp hVW hVlast)
    · exact mkPair U V hUne hVne hUsum hVsum hUV hUlast hVlast

end DoubleDavenport

section BSPLemma

/-- **Lemma 5 (Bhowmik–Schlage-Puchta 2012 Lemma 2.1)**:
For every odd prime `p ≥ 3`, `s_{≤ (3 * p - 1) / 2}(C_p^3) ≤ 6 * p - 3`. -/
theorem sLeConstant_bsp_le (p : ℕ) [Fact p.Prime] (hp3 : 3 ≤ p) :
    sLeConstant ((3 * p - 1) / 2) (Fin 3 → ZMod p) ≤ 6 * p - 3 := by
  have hp_prime : p.Prime := Fact.out
  have hp_odd : Odd p := hp_prime.odd_of_ne_two (by omega)
  rcases hp_odd with ⟨m_odd, hm_odd⟩
  apply sLeConstant_le_of_forall
  intro S
  by_contra hno
  unfold HasBoundedZeroSum at hno
  push Not at hno
  -- Step 1: N^p(S) = 0 (since p ≤ (3p - 1)/2 for p ≥ 3)
  have hNp : zeroSumCount S p = 0 := by
    unfold zeroSumCount
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro I _ hI
    exact hno I (Finset.card_pos.mp (by omega)) (by omega) hI.2
  -- Step 2: N^{3p}(S) = 0 (splitting a 3p-term zero-sum via D(C_p^3) = 3p - 2)
  have hN3p : zeroSumCount S (3 * p) = 0 := by
    unfold zeroSumCount
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro Z _ hZ
    obtain ⟨z₀, hz₀⟩ : Z.Nonempty := Finset.card_pos.mp (by omega)
    let Z' := Z.erase z₀
    have hZ'_card : 3 * p - 2 ≤ Z'.card := by
      have h1 : Z'.card + 1 = Z.card := Finset.card_erase_add_one hz₀
      omega
    let e : Fin Z'.card ≃ Z' := (Fintype.equivFinOfCardEq (by simp)).symm
    have hD : Constant53.davenportConstant (Fin 3 → ZMod p) ≤ Z'.card := by
      rw [davenportConstant_prime p]
      exact hZ'_card
    obtain ⟨Y₀, hY₀ne, hY₀sum⟩ :=
      hasZeroSum_of_davenportConstant_le (G := Fin 3 → ZMod p) hD (fun i => S (e i).val)
    let emb : Fin Z'.card ↪ Fin (6 * p - 3) := ⟨fun i => (e i).val, fun a b h => e.injective (Subtype.ext h)⟩
    let Y : Finset (Fin (6 * p - 3)) := Y₀.map emb
    have hYsub' : Y ⊆ Z' := by
      intro x hx
      rcases Finset.mem_map.mp hx with ⟨i, _, rfl⟩
      exact (e i).property
    have hYsub : Y ⊆ Z := hYsub'.trans (Finset.erase_subset z₀ Z)
    have hYne : Y.Nonempty := hY₀ne.map
    have hYsum : ∑ x ∈ Y, S x = 0 := by rw [Finset.sum_map]; exact hY₀sum
    let W : Finset (Fin (6 * p - 3)) := Z \ Y
    have hWne : W.Nonempty := ⟨z₀, Finset.mem_sdiff.mpr ⟨hz₀, fun hx => (Finset.mem_erase.mp (hYsub' hx)).1 rfl⟩⟩
    have hWsum : ∑ x ∈ W, S x = 0 := by
      have hsplit := Finset.sum_sdiff hYsub (f := S)
      rw [hYsum, add_zero] at hsplit
      rw [hsplit, hZ.2]
    have hcards : Y.card + W.card = 3 * p := by
      rw [Finset.card_sdiff_of_subset hYsub, hZ.1]
      have := Finset.card_le_card hYsub
      omega
    by_cases hYle : Y.card ≤ (3 * p - 1) / 2
    · exact hno Y hYne hYle hYsum
    · exact hno W hWne (by omega) hWsum
  -- Step 3: N^{5p}(S) = 0 (applying mod-p Olson to a (4p-3)-subsequence of any 5p-zero-sum)
  have hN5p : zeroSumCount S (5 * p) = 0 := by
    unfold zeroSumCount
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro Z _ hZ
    have h4le5 : 4 * p - 3 ≤ Z.card := by omega
    obtain ⟨R, hRsub, hRcard⟩ := Finset.exists_subset_card_eq h4le5
    let e : Fin (4 * p - 3) ≃ R := (Fintype.equivFinOfCardEq (by simp [hRcard])).symm
    let SR : Fin (4 * p - 3) → (Fin 3 → ZMod p) := fun i => S (e i).val
    have hcong := olson_mod_p_zeroSumCount_congruence p (4 * p - 3) 0 (Nat.zero_le _) (by omega) SR
    -- For every j ≥ 1 with p ∣ j and j ≤ 4p - 3, j ∈ {p, 2p, 3p}, and zeroSumCount SR j = 0!
    have hRzero : ∀ j ∈ ((Finset.range (4 * p - 3 + 1)).filter (fun j => p ∣ j)), j ≠ 0 →
        zeroSumCount SR j = 0 := by
      intro j hj hj0
      simp only [Finset.mem_filter, Finset.mem_range] at hj
      unfold zeroSumCount
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro I₀ _ hI₀
      let emb : Fin (4 * p - 3) ↪ Fin (6 * p - 3) :=
        ⟨fun i => (e i).val, fun a b h => e.injective (Subtype.ext h)⟩
      let I : Finset (Fin (6 * p - 3)) := I₀.map emb
      have hIcard : I.card = j := by simpa [I] using hI₀.1
      have hIsum : ∑ x ∈ I, S x = 0 := by rw [Finset.sum_map]; exact hI₀.2
      have hIsubZ : I ⊆ Z := by
        intro x hx
        rcases Finset.mem_map.mp hx with ⟨i, _, rfl⟩
        exact hRsub (e i).property
      rcases hj.2 with ⟨c, rfl⟩
      have hc : c = 1 ∨ c = 2 ∨ c = 3 := by
        have hcpos : 1 ≤ c := by
          by_contra hc0; push Not at hc0
          have hc_eq : c = 0 := by omega
          rw [hc_eq, mul_zero] at hj0
          exact hj0 rfl
        have hlt4 : p * c < 4 * p := by omega
        have hcle3 : c ≤ 3 := by nlinarith
        omega
      rcases hc with rfl | rfl | rfl
      · -- j = p: contradicts hNp
        have hmem : I ∈ Finset.univ.filter (fun I : Finset (Fin (6 * p - 3)) => I.card = p ∧ ∑ x ∈ I, S x = 0) := by
          simp [hIcard, hIsum]
        have : 0 < zeroSumCount S p := Finset.card_pos.mpr ⟨I, hmem⟩
        omega
      · -- j = 2p: then Z \ I is a 3p-term zero-sum, contradicting hN3p!
        let W := Z \ I
        have hWcard : W.card = 3 * p := by
          rw [Finset.card_sdiff_of_subset hIsubZ, hZ.1, hIcard]; omega
        have hWsum : ∑ x ∈ W, S x = 0 := by
          have hsplit := Finset.sum_sdiff hIsubZ (f := S)
          rw [hIsum, add_zero] at hsplit
          rw [hsplit, hZ.2]
        have hmem : W ∈ Finset.univ.filter (fun I : Finset (Fin (6 * p - 3)) => I.card = 3 * p ∧ ∑ x ∈ I, S x = 0) := by
          simp [hWcard, hWsum]
        have : 0 < zeroSumCount S (3 * p) := Finset.card_pos.mpr ⟨W, hmem⟩
        omega
      · -- j = 3p: contradicts hN3p
        have hmem : I ∈ Finset.univ.filter (fun I : Finset (Fin (6 * p - 3)) => I.card = 3 * p ∧ ∑ x ∈ I, S x = 0) := by
          simp [hIcard, hIsum, mul_comm]
        have : 0 < zeroSumCount S (3 * p) := Finset.card_pos.mpr ⟨I, hmem⟩
        omega
    -- Only j = 0 survives in hcong, giving 1 = 0!
    rw [Finset.sum_eq_single 0] at hcong
    · have hN0 : zeroSumCount SR 0 = 1 := by
        unfold zeroSumCount
        have : Finset.univ.filter (fun I : Finset (Fin (4 * p - 3)) => I.card = 0 ∧ ∑ x ∈ I, SR x = 0) = {∅} := by
          ext I
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Finset.card_eq_zero]
          exact ⟨And.left, by rintro rfl; exact ⟨rfl, Finset.sum_empty⟩⟩
        rw [this, Finset.card_singleton]
      rw [hN0] at hcong
      simp at hcong
    · intro j hj hj0
      rw [hRzero j hj hj0]; simp
    · intro h0
      exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), dvd_zero p⟩) h0
  -- Step 4: Evaluate the 3 mod-p congruences at m = 0, p, 2p!
  have hN0 : zeroSumCount S 0 = 1 := by
    unfold zeroSumCount
    have : Finset.univ.filter (fun I : Finset (Fin (6 * p - 3)) => I.card = 0 ∧ ∑ x ∈ I, S x = 0) = {∅} := by
      ext I
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Finset.card_eq_zero]
      exact ⟨And.left, by rintro rfl; exact ⟨rfl, Finset.sum_empty⟩⟩
    rw [this, Finset.card_singleton]
  have hfilter :
      (Finset.range (6 * p - 3 + 1)).filter (fun j => p ∣ j) =
        {0, p, 2 * p, 3 * p, 4 * p, 5 * p} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hlt, ⟨c, rfl⟩⟩
      have hlt6 : p * c < 6 * p := by omega
      have hc : c ≤ 5 := by nlinarith
      interval_cases c <;> simp [mul_comm]
    · intro hj
      rcases hj with h | h | h | h | h | h <;> rw [h] <;> refine ⟨by omega, ?_⟩
      · exact dvd_zero p
      · exact dvd_refl p
      · exact dvd_mul_left p 2
      · exact dvd_mul_left p 3
      · exact dvd_mul_left p 4
      · exact dvd_mul_left p 5
  have hreduce : ∀ m : ℕ, m ≤ 2 * p →
      (Nat.choose (6 * p - 3) m : ZMod p) +
      (Nat.choose (4 * p - 3) m : ZMod p) * (zeroSumCount S (2 * p) : ZMod p) +
      (Nat.choose (2 * p - 3) m : ZMod p) * (zeroSumCount S (4 * p) : ZMod p) = 0 := by
    intro m hm
    have hcong := olson_mod_p_zeroSumCount_congruence p (6 * p - 3) m (by omega) (by omega) S
    rw [hfilter] at hcong
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      show (0 : ℕ) ≠ p by omega, show (0 : ℕ) ≠ 2 * p by omega, show (0 : ℕ) ≠ 3 * p by omega,
      show (0 : ℕ) ≠ 4 * p by omega, show (0 : ℕ) ≠ 5 * p by omega,
      show p ≠ 2 * p by omega, show p ≠ 3 * p by omega, show p ≠ 4 * p by omega,
      show p ≠ 5 * p by omega, show 2 * p ≠ 3 * p by omega, show 2 * p ≠ 4 * p by omega,
      show 2 * p ≠ 5 * p by omega, show 3 * p ≠ 4 * p by omega, show 3 * p ≠ 5 * p by omega,
      show 4 * p ≠ 5 * p by omega, or_self, not_false_eq_true] at hcong
    rw [hN0, hNp, hN3p, hN5p] at hcong
    have h2e : Even (2 * p) := ⟨p, by omega⟩
    have h4e : Even (4 * p) := ⟨2 * p, by omega⟩
    rw [pow_zero, h2e.neg_one_pow, h4e.neg_one_pow] at hcong
    have hsub2 : 6 * p - 3 - 2 * p = 4 * p - 3 := by omega
    have hsub4 : 6 * p - 3 - 4 * p = 2 * p - 3 := by omega
    rw [Nat.sub_zero, hsub2, hsub4] at hcong
    simp only [one_mul, Nat.cast_one, mul_one, Nat.cast_zero, mul_zero, add_zero, zero_add] at hcong
    linear_combination hcong
  set x : ZMod p := (zeroSumCount S (2 * p) : ZMod p)
  set y : ZMod p := (zeroSumCount S (4 * p) : ZMod p)
  -- Eq 1 (m = 0): 1 + x + y = 0
  have eq1 : (1 : ZMod p) + x + y = 0 := by
    have h := hreduce 0 (by omega)
    simpa using h
  -- Helper for Lucas at m = k * p and n = c * p - 3 (c ≥ 1)
  have hlucas_cp : ∀ c k : ℕ, 1 ≤ c →
      (Nat.choose (c * p - 3) (k * p) : ZMod p) = (Nat.choose (c - 1) k : ZMod p) := by
    intro c k hc
    rw [lucas_zmod p (c * p - 3) (k * p)]
    have hmod1 : (c * p - 3) % p = p - 3 := by
      have : c * p - 3 = (p - 3) + p * (c - 1) := by
        have : c * p = p + p * (c - 1) := by
          calc c * p = (1 + (c - 1)) * p := by congr 1; omega
            _ = p + p * (c - 1) := by ring
        omega
      rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    have hdiv1 : (c * p - 3) / p = c - 1 := by
      have : c * p - 3 = (p - 3) + p * (c - 1) := by
        have : c * p = p + p * (c - 1) := by
          calc c * p = (1 + (c - 1)) * p := by congr 1; omega
            _ = p + p * (c - 1) := by ring
        omega
      rw [this, Nat.add_mul_div_left _ _ hp_prime.pos, Nat.div_eq_of_lt (by omega), zero_add]
    have hmod2 : (k * p) % p = 0 := Nat.mul_mod_left k p
    have hdiv2 : (k * p) / p = k := Nat.mul_div_cancel k hp_prime.pos
    rw [hmod1, hdiv1, hmod2, hdiv2, Nat.choose_zero_right, Nat.cast_one, one_mul]
  -- Eq 2 (m = p): 5 + 3*x + y = 0
  have eq2 : (5 : ZMod p) + 3 * x + y = 0 := by
    have h := hreduce p (by omega)
    have h6 : (Nat.choose (6 * p - 3) p : ZMod p) = 5 := by
      have := hlucas_cp 6 1 (by omega)
      rw [one_mul] at this
      rw [this]; norm_num
    have h4 : (Nat.choose (4 * p - 3) p : ZMod p) = 3 := by
      have := hlucas_cp 4 1 (by omega)
      rw [one_mul] at this
      rw [this]; norm_num
    have h2 : (Nat.choose (2 * p - 3) p : ZMod p) = 1 := by
      have := hlucas_cp 2 1 (by omega)
      rw [one_mul] at this
      rw [this]; norm_num
    rw [h6, h4, h2, one_mul] at h
    exact h
  -- Eq 3 (m = 2p): 10 + 3*x = 0
  have eq3 : (10 : ZMod p) + 3 * x = 0 := by
    have h := hreduce (2 * p) (by omega)
    rw [hlucas_cp 6 2 (by omega), hlucas_cp 4 2 (by omega), hlucas_cp 2 2 (by omega)] at h
    have hc6 : Nat.choose 5 2 = 10 := by decide
    have hc4 : Nat.choose 3 2 = 3 := by decide
    have hc2 : Nat.choose 1 2 = 0 := by decide
    rw [hc6, hc4, hc2] at h
    simp only [Nat.cast_ofNat, Nat.cast_zero, zero_mul, add_zero] at h
    exact h
  -- Linear elimination: 2*eq3 - 3*(eq2 - eq1) gives 8 = 0 in ZMod p!
  have h8 : (8 : ZMod p) = 0 := by
    have hlin : 2 * ((10 : ZMod p) + 3 * x) - 3 * (((5 : ZMod p) + 3 * x + y) - (1 + x + y)) = 0 := by
      rw [eq1, eq2, eq3]; ring
    have hsimp : 2 * ((10 : ZMod p) + 3 * x) - 3 * (((5 : ZMod p) + 3 * x + y) - (1 + x + y)) = 8 := by
      ring
    rw [hsimp] at hlin
    exact hlin
  have hdvd8 : p ∣ 8 := (ZMod.natCast_eq_zero_iff 8 p).mp (by simpa using h8)
  have hle8 : p ≤ 8 := Nat.le_of_dvd (by decide) hdvd8
  interval_cases p <;> omega

end BSPLemma

end DavenportC53
