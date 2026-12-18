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
public import DavenportC53.SmallPrimes

@[expose] public section

open scoped BigOperators

/-!
# Global Telescoping Invariant for `D(C_n^3)`

This module provides the total-function wrapper `dav3` for `D(C_n^3)` and proves the
telescoping invariant `telescoping_invariant`, the conversion `normalizedDavenport_le_of_linear`,
and the single-stage prime-power bound `single_stage_bound`, which are combined with the
local prime bounds in `DavenportC53/PrimeSevenAndGlobal.lean`.
-/

namespace DavenportC53

section TelescopingHelpers

/-- Total-function wrapper for `D(C_n^3)` avoiding `[NeZero n]` transport issues. -/
noncomputable def dav3 (n : ℕ) : ℕ :=
  if h : n = 0 then 0
  else
    letI : NeZero n := ⟨h⟩
    Constant53.davenportConstant (Fin 3 → ZMod n)

lemma dav3_eq (n : ℕ) [NeZero n] :
    dav3 n = Constant53.davenportConstant (Fin 3 → ZMod n) := by
  unfold dav3
  simp [NeZero.ne n]

lemma dav3_eq_prime_pow (p a : ℕ) [Fact p.Prime] :
    dav3 (p ^ a) = 3 * p ^ a - 2 := by
  have : NeZero (p ^ a) := ⟨pow_ne_zero a (Fact.out : p.Prime).ne_zero⟩
  rw [dav3_eq]
  exact davenportConstant_prime_pow p a

lemma dav3_ge {n : ℕ} (hn : 1 ≤ n) : 3 * n - 2 ≤ dav3 n := by
  have : NeZero n := ⟨by omega⟩
  rw [dav3_eq]
  exact davenportConstant_ge_three_mul_sub_two n

/-- Single prime peeling step: if `D_k(C_r^3) ≤ r * k + A` for `k ≥ kmin`, and `3 * m - 2 ≥ kmin`,
then `dav3 (r * m) ≤ r * dav3 m + A`. -/
lemma dav3_mul_le_of_linear {r m A kmin : ℕ} (hr : 1 ≤ r) (hm : 1 ≤ m)
    (hguard : kmin ≤ 3 * m - 2)
    (hlin : letI : NeZero r := ⟨by omega⟩; ∀ k, kmin ≤ k → kDavenport k (Fin 3 → ZMod r) ≤ r * k + A) :
    dav3 (r * m) ≤ r * dav3 m + A := by
  have : NeZero r := ⟨by omega⟩
  have : NeZero m := ⟨by omega⟩
  have : NeZero (r * m) := ⟨mul_ne_zero (by omega) (by omega)⟩
  rw [dav3_eq (r * m), dav3_eq m]
  have h1 := davenportConstant_mul_le r m
  have h2 : kmin ≤ Constant53.davenportConstant (Fin 3 → ZMod m) :=
    hguard.trans (davenportConstant_ge_three_mul_sub_two m)
  exact h1.trans (hlin _ h2)

/-- The 1-line telescoping invariant in `ℝ`:
if `dav3 m ≤ α * m - C` and for every prime `r ∣ M` we have
`dav3 (r * m') ≤ r * dav3 m' + C * (r - 1)` for all `m' ≥ m`,
then `dav3 (m * M) ≤ α * (m * M) - C`. -/
lemma telescoping_invariant {m M : ℕ} (hm : 1 ≤ m) (hM : 1 ≤ M) (α C : ℝ)
    (hbase : (dav3 m : ℝ) ≤ α * (m : ℝ) - C)
    (hstep : ∀ r : ℕ, r.Prime → r ∣ M → ∀ m' : ℕ, m ≤ m' →
      (dav3 (r * m') : ℝ) ≤ (r : ℝ) * (dav3 m' : ℝ) + C * ((r : ℝ) - 1)) :
    (dav3 (m * M) : ℝ) ≤ α * ((m * M : ℕ) : ℝ) - C := by
  induction M using Nat.strong_induction_on generalizing m with
  | ind M ih =>
    by_cases hM1 : M = 1
    · subst hM1; simpa using hbase
    · obtain ⟨r, hr_prime, hr_dvd⟩ := Nat.exists_prime_and_dvd hM1
      rcases hr_dvd with ⟨M', hM_eq⟩
      have hM'_pos : 1 ≤ M' := by
        by_contra h0; push Not at h0
        have : M' = 0 := by omega
        rw [this, mul_zero] at hM_eq; omega
      have hM'_lt : M' < M := by have := hr_prime.two_le; nlinarith
      have hstep_r := hstep r hr_prime ⟨M', hM_eq⟩ m le_rfl
      have hrm_pos : 1 ≤ r * m := by have := hr_prime.two_le; nlinarith
      have hrm_base : (dav3 (r * m) : ℝ) ≤ α * ((r * m : ℕ) : ℝ) - C := by
        have hr_nonneg : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
        calc (dav3 (r * m) : ℝ)
            ≤ (r : ℝ) * (dav3 m : ℝ) + C * ((r : ℝ) - 1) := hstep_r
          _ ≤ (r : ℝ) * (α * (m : ℝ) - C) + C * ((r : ℝ) - 1) := by nlinarith
          _ = α * ((r * m : ℕ) : ℝ) - C := by push_cast; ring
      have hrec := ih M' hM'_lt hrm_pos hM'_pos hrm_base (fun q hq hqM' m' hm' => by
        have hqM : q ∣ M := by rw [hM_eq]; exact dvd_mul_of_dvd_right hqM' r
        have hle_m : m ≤ m' := le_trans (by have := hr_prime.two_le; nlinarith) hm'
        exact hstep q hq hqM m' hle_m)
      have heq_mul : r * m * M' = m * M := by rw [hM_eq]; ring
      rwa [heq_mul] at hrec

/-- Converting `dav3 n ≤ α * n - C` into `normalizedDavenport n hn ≤ α` (when `α ≤ C + 1`). -/
lemma normalizedDavenport_le_of_linear {n : ℕ} (hn : 2 ≤ n) {α C : ℝ}
    (hD : (dav3 n : ℝ) ≤ α * (n : ℝ) - C) (hαC : α ≤ C + 1) :
    Constant53.normalizedDavenport n hn ≤ α := by
  unfold Constant53.normalizedDavenport
  have : NeZero n := ⟨by omega⟩
  rw [← dav3_eq n]
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  rw [div_le_iff₀ hn1]
  linarith

/-- Single-stage telescoping from a prime power `Q = p ^ a ≥ 2`. -/
lemma single_stage_bound {p a M : ℕ} [Fact p.Prime] (ha : 1 ≤ a) (hM : 1 ≤ M) {C : ℝ} (hC : 2 ≤ C)
    (hstep : ∀ r : ℕ, r.Prime → r ∣ M → ∀ m' : ℕ, p ^ a ≤ m' →
      (dav3 (r * m') : ℝ) ≤ (r : ℝ) * (dav3 m' : ℝ) + C * ((r : ℝ) - 1)) :
    ∀ hn : 2 ≤ p ^ a * M, Constant53.normalizedDavenport (p ^ a * M) hn ≤ 3 + (C - 2) / ((p ^ a : ℕ) : ℝ) := by
  intro hn
  have hQ2 : 2 ≤ p ^ a := by
    have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
    calc 2 ≤ p := hp2
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ a := Nat.pow_le_pow_right (by omega) ha
  have hQpos : (0 : ℝ) < ((p ^ a : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < p ^ a)
  let α : ℝ := 3 + (C - 2) / ((p ^ a : ℕ) : ℝ)
  have hbase : (dav3 (p ^ a) : ℝ) ≤ α * ((p ^ a : ℕ) : ℝ) - C := by
    rw [dav3_eq_prime_pow p a]
    have hsub : ((3 * p ^ a - 2 : ℕ) : ℝ) = 3 * ((p ^ a : ℕ) : ℝ) - 2 := by
      rw [Nat.cast_sub (by omega : 2 ≤ 3 * p ^ a)]; push_cast; ring
    rw [hsub]
    dsimp [α]
    have hmul : (3 + (C - 2) / ((p ^ a : ℕ) : ℝ)) * ((p ^ a : ℕ) : ℝ) - C =
        3 * ((p ^ a : ℕ) : ℝ) - 2 := by
      field_simp; ring
    linarith
  have htel := telescoping_invariant (m := p ^ a) (M := M) (by omega) hM α C hbase hstep
  have hαC : α ≤ C + 1 := by
    dsimp [α]
    have hQ1 : (1 : ℝ) ≤ ((p ^ a : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ p ^ a)
    have hdiv : (C - 2) / ((p ^ a : ℕ) : ℝ) ≤ C - 2 := div_le_self (by linarith) hQ1
    linarith
  exact normalizedDavenport_le_of_linear hn htel hαC

end TelescopingHelpers

end DavenportC53
