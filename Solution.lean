/-
Copyright (c) 2026 Chucheng Xiang, Lluís Eriksson, Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

public import DavenportC53.Statement
import DavenportC53.PrimeSevenAndGlobal

@[expose] public section

/-!
# Solution: Proof of `Constant53.C53 ≤ 461 / 142 < 13 / 4`

Proves the four target theorems of `Challenge.lean` without importing `Challenge.lean`.
-/

namespace Constant53

/-- Lower bound: `3 ≤ C53`. -/
theorem c53_lower_bound : (3 : ℝ) ≤ C53 :=
  DavenportC53.C53_ge_three

/-- Main upper bound: `C53 ≤ 461 / 142`. -/
theorem c53_le_461_div_142 : C53 ≤ 461 / 142 :=
  DavenportC53.C53_le_461_div_142

/-- Strict sub-`3.25` corollary: `C53 < 13 / 4`. -/
theorem c53_lt_13_div_4 : C53 < 13 / 4 :=
  DavenportC53.C53_lt_13_div_4

/-- Upper bound `C53 ≤ 4` (matches `formal-conjectures#9075`). -/
theorem c53_upper_bound : C53 ≤ 4 :=
  DavenportC53.C53_le_four

end Constant53
