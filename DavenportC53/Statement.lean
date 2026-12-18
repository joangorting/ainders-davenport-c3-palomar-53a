/-
Copyright (c) 2026 Chucheng Xiang, Lluís Eriksson, Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

open scoped BigOperators

/-!
# Core `Constant53` Definitions

The definitions `Constant53.davenportConstant`, `Constant53.normalizedDavenport` and
`Constant53.C53`, textually identical to those in `Challenge.lean` and stated over the same
Mathlib imports (reproduced from `FormalConjectures/OptimizationConstants/53a.lean` in
`google-deepmind/formal-conjectures` pull request #9075, Apache-2.0, Copyright 2026 The Formal
Conjectures Authors; the `optimization_constant` attribute is omitted).
As in Challenge, a direct `NeZero` witness replaces the original `by omega` proof.
This prevents module-private auxiliary declarations in the exported definition.
-/

namespace Constant53

/-- The **Davenport constant** `D(G)` of a finite abelian group `G`: the least `l` such that
every sequence `S : Fin l → G` has a nonempty zero-sum subsequence. -/
noncomputable def davenportConstant (G : Type*) [AddCommGroup G] [Fintype G] : ℕ :=
  sInf {l : ℕ | ∀ S : Fin l → G, ∃ I : Finset (Fin l), I.Nonempty ∧ ∑ i ∈ I, S i = 0}

/-- The normalized Davenport constant `(D(C_n^3) - 1) / (n - 1)` of the rank-three group
`C_n^3 = (ZMod n)^3`, for `n ≥ 2`. -/
noncomputable def normalizedDavenport (n : ℕ) (hn : 2 ≤ n) : ℝ :=
  letI : NeZero n := ⟨Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 1) hn)⟩
  ((davenportConstant (Fin 3 → ZMod n) : ℝ) - 1) / ((n : ℝ) - 1)

/-- **Tao Optimization Constant 53a / maximal normalized Davenport constant of `C_n^3`**:
$$C_{53} = \sup_{n \ge 2} \frac{D(C_n^3) - 1}{n - 1}.$$ -/
noncomputable def C53 : ℝ :=
  sSup {r : ℝ | ∃ (n : ℕ) (hn : 2 ≤ n), r = normalizedDavenport n hn}

end Constant53
