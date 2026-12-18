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
# Tao Optimization Constant `53a` (`Constant53.C53 ≤ 461 / 142 < 13 / 4`)

This standalone Mathlib-only Challenge file defines the supremum of the normalized Davenport constants
$$C_{53} := \sup_{n \ge 2} \frac{D(C_n^3) - 1}{n - 1}$$
using the definitions from `FormalConjectures/OptimizationConstants/53a.lean` in
`google-deepmind/formal-conjectures` pull request #9075 (Apache-2.0, Copyright 2026 The Formal
Conjectures Authors; the attribute and the exact-value question are omitted).
The `NeZero` witness uses a direct proof term in place of `by omega` to avoid module-private
helper lemmas. This file states the upper
bound `Constant53.C53 ≤ 461 / 142` (strictly below `13 / 4 = 3.25`), together with the lower
bound `3 ≤ Constant53.C53` and `Constant53.C53 ≤ 4`.

## References

- T. Tao, *Optimization Problems — Constant 53a*:
  https://teorth.github.io/optimizationproblems/constants/53a.html
- `google-deepmind/formal-conjectures`, pull request #9075 (`53a.lean`, Apache-2.0).
- Prior listed upper bounds on Tao's page: `56/17` (Xiang), `62/19` (Eriksson), `463/142` (Wright).
  The solution includes a Lean proof of Wright's earlier bound `s_{≤ 9}(C_7^3) ≤ 79`.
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

/-- Lower bound: `3 ≤ C53`. -/
theorem c53_lower_bound : (3 : ℝ) ≤ C53 := by
  sorry

/-- Main upper bound: `C53 ≤ 461 / 142`. -/
theorem c53_le_461_div_142 : C53 ≤ 461 / 142 := by
  sorry

/-- Strict sub-`3.25` corollary: `C53 < 13 / 4`. -/
theorem c53_lt_13_div_4 : C53 < 13 / 4 := by
  sorry

/-- Upper bound `C53 ≤ 4` (matches `formal-conjectures#9075`). -/
theorem c53_upper_bound : C53 ≤ 4 := by
  sorry

end Constant53
