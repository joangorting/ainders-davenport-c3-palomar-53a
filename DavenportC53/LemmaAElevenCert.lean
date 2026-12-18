/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.
Pure kernel-`decide` (zero `native_decide`) 3-sum double-counting certificates for all 26
Class-2 quadric orbit representatives over `𝔽_11` (2 paraboloids + 12 for `(1,1,1)` + 12 for `(1,1,2)`).
-/
module

public import Mathlib.Data.List.Range

@[expose] public section

namespace DavenportC53

/-- Pure `Nat` evaluation of the diagonal quadric `1 + b·x + ∑ d_i x_i² (mod 11)`. -/
def evalDiag11Nat (d0 d1 d2 b0 b1 b2 x0 x1 x2 : ℕ) : ℕ :=
  (1 + b0 * x0 + b1 * x1 + b2 * x2 + d0 * x0 * x0 + d1 * x1 * x1 + d2 * x2 * x2) % 11

/-- Unrolled 11-way sum (recursion depth 0 in the Lean kernel). -/
def sum11 (f : ℕ → ℕ) : ℕ :=
  f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10

/-- Unrolled 11-way pair sum `(a, b)` (recursion depth 0). -/
def sum11Pair (f : ℕ → ℕ × ℕ) : ℕ × ℕ :=
  let p0 := f 0; let p1 := f 1; let p2 := f 2; let p3 := f 3; let p4 := f 4
  let p5 := f 5; let p6 := f 6; let p7 := f 7; let p8 := f 8; let p9 := f 9; let p10 := f 10
  (p0.1 + p1.1 + p2.1 + p3.1 + p4.1 + p5.1 + p6.1 + p7.1 + p8.1 + p9.1 + p10.1,
   p0.2 + p1.2 + p2.2 + p3.2 + p4.2 + p5.2 + p6.2 + p7.2 + p8.2 + p9.2 + p10.2)

/-- For fixed `(x0, x1)`, list of `x2 ∈ {0..10}` with `evalDiag11Nat = 0`. -/
def zerosX2 (d0 d1 d2 b0 b1 b2 x0 x1 : ℕ) : List ℕ :=
  (List.range 11).filter fun x2 => evalDiag11Nat d0 d1 d2 b0 b1 b2 x0 x1 x2 == 0

/-- Total number of zeros in `{0..10}^3` of `evalDiag11Nat`. -/
def countZeros11 (d0 d1 d2 b0 b1 b2 : ℕ) : ℕ :=
  sum11 fun x0 => sum11 fun x1 => (zerosX2 d0 d1 d2 b0 b1 b2 x0 x1).length

/-- Ordered 3-sum degree of `(x0, x1, x2)` in `Z` via unrolled `sum11` + `zerosX2`. -/
def deg3Fast11 (d0 d1 d2 b0 b1 b2 x0 x1 x2 : ℕ) : ℕ :=
  sum11 fun y0 =>
    let z0 := (22 - x0 - y0) % 11
    sum11 fun y1 =>
      let z1 := (22 - x1 - y1) % 11
      (zerosX2 d0 d1 d2 b0 b1 b2 y0 y1).foldl (fun acc y2 =>
        if y0 == x0 && y1 == x1 && y2 == x2 then acc
        else
          let z2 := (22 - x2 - y2) % 11
          if (z0 == x0 && z1 == x1 && z2 == x2) || (z0 == y0 && z1 == y1 && z2 == y2) then acc
          else if evalDiag11Nat d0 d1 d2 b0 b1 b2 z0 z1 z2 == 0 then acc + 1 else acc) 0

/-- Excess-capped 3-sum double-counting certificate for `(d, b)` with cap `C`. -/
def tripleExcessCheck11 (d0 d1 d2 b0 b1 b2 C : ℕ) : Bool :=
  let nZ := countZeros11 d0 d1 d2 b0 b1 b2
  if nZ ≤ 111 then true
  else
    let k := nZ - 112
    let p := sum11Pair fun x0 => sum11Pair fun x1 =>
      (zerosX2 d0 d1 d2 b0 b1 b2 x0 x1).foldl (fun (acc : ℕ × ℕ) x2 =>
        let dg := deg3Fast11 d0 d1 d2 b0 b1 b2 x0 x1 x2
        (acc.1 + dg, acc.2 + (dg - C))) (0, 0)
    decide (3 * (C * k + p.2) < p.1)

-- 2 paraboloids
theorem cert_parab_1 : tripleExcessCheck11 0 1 1 1 0 0 22 = true := by decide
theorem cert_parab_2 : tripleExcessCheck11 0 1 2 1 0 0 22 = true := by decide

-- 12 nondegenerate reps for d = (1, 1, 1)
theorem cert_111_0 : tripleExcessCheck11 1 1 1 0 0 0 10 = true := by decide
theorem cert_111_r0 : tripleExcessCheck11 1 1 1 1 1 3 22 = true := by decide
theorem cert_111_r1 : tripleExcessCheck11 1 1 1 0 0 1 22 = true := by decide
theorem cert_111_r2 : tripleExcessCheck11 1 1 1 0 1 1 22 = true := by decide
theorem cert_111_r3 : tripleExcessCheck11 1 1 1 0 0 5 22 = true := by decide
theorem cert_111_r4 : tripleExcessCheck11 1 1 1 0 0 2 22 = true := by decide
theorem cert_111_r5 : tripleExcessCheck11 1 1 1 0 0 4 22 = true := by decide
theorem cert_111_r6 : tripleExcessCheck11 1 1 1 0 1 4 22 = true := by decide
theorem cert_111_r7 : tripleExcessCheck11 1 1 1 0 2 5 22 = true := by decide
theorem cert_111_r8 : tripleExcessCheck11 1 1 1 0 2 2 22 = true := by decide
theorem cert_111_r9 : tripleExcessCheck11 1 1 1 0 0 3 22 = true := by decide
theorem cert_111_r10 : tripleExcessCheck11 1 1 1 0 1 3 22 = true := by decide

-- 12 nondegenerate reps for d = (1, 1, 2)
theorem cert_112_0 : tripleExcessCheck11 1 1 2 0 0 0 22 = true := by decide
theorem cert_112_r0 : tripleExcessCheck11 1 1 2 0 1 3 22 = true := by decide
theorem cert_112_r1 : tripleExcessCheck11 1 1 2 0 1 0 22 = true := by decide
theorem cert_112_r2 : tripleExcessCheck11 1 1 2 0 0 2 22 = true := by decide
theorem cert_112_r3 : tripleExcessCheck11 1 1 2 0 1 2 22 = true := by decide
theorem cert_112_r4 : tripleExcessCheck11 1 1 2 0 2 0 22 = true := by decide
theorem cert_112_r5 : tripleExcessCheck11 1 1 2 0 3 5 22 = true := by decide
theorem cert_112_r6 : tripleExcessCheck11 1 1 2 0 0 1 22 = true := by decide
theorem cert_112_r7 : tripleExcessCheck11 1 1 2 0 0 5 22 = true := by decide
theorem cert_112_r8 : tripleExcessCheck11 1 1 2 0 0 4 22 = true := by decide
theorem cert_112_r9 : tripleExcessCheck11 1 1 2 0 1 4 22 = true := by decide
theorem cert_112_r10 : tripleExcessCheck11 1 1 2 0 0 3 22 = true := by decide

end DavenportC53
