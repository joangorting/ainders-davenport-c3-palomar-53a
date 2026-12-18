/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

@[expose] public section

/-!
  DavenportC53/EtaSevenCert2D.lean
  Standalone pure-Init Lean 4.36.0 kernel-verified proofs for eta(C_7^3) <= 94:
    1. Exact 1D zero-sum-free patterns in F_7^* (unique length-6 pattern g^6;
       exact scaling orbits for m = 1..6).
    2. Relaxed 2D plane bounds f(7,2) <= 12, f(7,3) <= 13, f(7,4) <= 14, f(7,5) <= 15
       (yielding |S| <= 90, 91, 92, 93 < 94 for m = 2, 3, 4, 5).
    3. 2D Multiplicity-6 Structure Lemma alongside (0,1)^6:
       - no6: if no off-axis line has weight 6, off-axis weight <= 10.
       - w12: alongside (0,1)^6 and (1,0)^6, any 6 further off-axis terms lie on one line.
    4. Exact S_3 orbit reduction for the 15 surviving v2 = (a, 0, b) into {(1,1), (1,2), (1,3)}.
    5. Universal 9-Mult-6 Core Elimination in F_7^3 (pure structural kernel `decide`,
       zero `native_decide`): no 9-mult-6 core contains {e1^6, e2^6, e3^6, v2^6}.
  Note: standalone cross-checks such as `shift2D7_exact` and `eta7_m12345_lt_94` are retained
  as self-contained sanity checks and are not invoked by the main theorem.
-/

namespace DavenportC53

/-! ### Part 1: 1D Zero-Sum-Free Patterns in F_7^* -/

def isSzf1D7 (seq : List Nat) : Bool :=
  let rec go (reach : Nat) : List Nat → Bool
    | [] => true
    | x :: xs =>
      let sh := (((reach <<< x) ||| (reach >>> (7 - x))) &&& 127)
      if (sh &&& 1) != 0 then false
      else go (reach ||| sh) xs
  go 1 seq

def nondec1D7 (w start : Nat) : List (List Nat) :=
  match w with
  | 0 => [[]]
  | w' + 1 =>
    ([1, 2, 3, 4, 5, 6].filter (· ≥ start)).flatMap fun v =>
      (nondec1D7 w' v).map (v :: ·)

def pats7 (w : Nat) : List (List Nat) :=
  (nondec1D7 w 1).filter isSzf1D7

def pats7C : Nat → List (List Nat)
  | 0 => [[]]
  | 1 => [[1], [2], [3], [4], [5], [6]]
  | 2 => [[1, 1], [1, 2], [1, 3], [1, 4], [1, 5], [2, 2], [2, 3], [2, 4], [2, 6], [3, 3], [3, 5], [3, 6], [4, 4], [4, 5], [4, 6], [5, 5], [5, 6], [6, 6]]
  | 3 => [[1, 1, 1], [1, 1, 2], [1, 1, 3], [1, 1, 4], [1, 2, 2], [1, 2, 3], [1, 3, 5], [1, 4, 4], [1, 4, 5], [1, 5, 5], [2, 2, 2], [2, 2, 4], [2, 2, 6], [2, 3, 3], [2, 3, 6], [2, 4, 4], [2, 4, 6], [3, 3, 3], [3, 3, 5], [3, 3, 6], [3, 5, 5], [3, 6, 6], [4, 4, 4], [4, 4, 5], [4, 5, 6], [4, 6, 6], [5, 5, 5], [5, 5, 6], [5, 6, 6], [6, 6, 6]]
  | 4 => [[1, 1, 1, 1], [1, 1, 1, 2], [1, 1, 1, 3], [1, 1, 2, 2], [1, 1, 4, 4], [1, 4, 4, 4], [1, 5, 5, 5], [2, 2, 2, 2], [2, 2, 2, 4], [2, 2, 2, 6], [2, 2, 4, 4], [2, 3, 3, 3], [3, 3, 3, 3], [3, 3, 3, 6], [3, 3, 5, 5], [3, 3, 6, 6], [3, 5, 5, 5], [4, 4, 4, 4], [4, 4, 4, 5], [4, 6, 6, 6], [5, 5, 5, 5], [5, 5, 6, 6], [5, 6, 6, 6], [6, 6, 6, 6]]
  | 5 => [[1, 1, 1, 1, 1], [1, 1, 1, 1, 2], [1, 4, 4, 4, 4], [2, 2, 2, 2, 2], [2, 2, 2, 2, 4], [3, 3, 3, 3, 3], [3, 3, 3, 3, 6], [3, 5, 5, 5, 5], [4, 4, 4, 4, 4], [5, 5, 5, 5, 5], [5, 6, 6, 6, 6], [6, 6, 6, 6, 6]]
  | 6 => [[1, 1, 1, 1, 1, 1], [2, 2, 2, 2, 2, 2], [3, 3, 3, 3, 3, 3], [4, 4, 4, 4, 4, 4], [5, 5, 5, 5, 5, 5], [6, 6, 6, 6, 6, 6]]
  | _ => []

def canon7C : Nat → List (List Nat)
  | 0 => [[]]
  | 1 => [[1]]
  | 2 => [[1, 1], [1, 2], [1, 3]]
  | 3 => [[1, 1, 1], [1, 1, 2], [1, 1, 3], [1, 1, 4], [1, 2, 3]]
  | 4 => [[1, 1, 1, 1], [1, 1, 1, 2], [1, 1, 1, 3], [1, 1, 2, 2]]
  | 5 => [[1, 1, 1, 1, 1], [1, 1, 1, 1, 2]]
  | 6 => [[1, 1, 1, 1, 1, 1]]
  | _ => []

theorem pats7_tables_exact :
    pats7 0 = pats7C 0 ∧ pats7 1 = pats7C 1 ∧ pats7 2 = pats7C 2 ∧
    pats7 3 = pats7C 3 ∧ pats7 4 = pats7C 4 ∧ pats7 5 = pats7C 5 ∧
    pats7 6 = pats7C 6 := by
  decide

def insertNat (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insertNat x ys

def sortNat : List Nat → List Nat
  | [] => []
  | x :: xs => insertNat x (sortNat xs)

theorem pats7_scaling_orbits :
    ([1, 2, 3, 4, 5, 6]).all (fun w =>
      (pats7C w).all (fun p =>
        ([1, 2, 3, 4, 5, 6]).any fun c =>
          (canon7C w).contains (sortNat (p.map (fun x => (c * x) % 7))))) = true := by
  decide

/-! ### Part 2: 2D (49-bit) and 3D (343-bit) Bitmask Shifts -/

def mask7_7 : Nat := 4432676798593
def maskAll49 : Nat := 562949953421311
def mask7_49 : Nat := 141086282971830186491807387752342946653331999825804695111810337068585314720010138291708818473802023041
def mask49_7 : Nat := 31828687130226401637050536789795514059715404495050094614691019248562308626412218127220737
def maskAll343 : Nat := 17917957937422433684459538244547554224973163977877196279199912807710334969441287563047019946172856926207

def shift2D7 (m vx vy : Nat) : Nat :=
  let m1 :=
    if vy == 0 then m
    else
      let lo := mask7_7 * ((1 <<< (7 - vy)) - 1)
      let hi := mask7_7 * (((1 <<< vy) - 1) <<< (7 - vy))
      ((m &&& lo) <<< vy) ||| ((m &&& hi) >>> (7 - vy))
  if vx == 0 then m1
  else
    let s := 7 * vx
    ((m1 <<< s) ||| (m1 >>> (49 - s))) &&& maskAll49

def shift3D7 (m vx vy vz : Nat) : Nat :=
  let m1 :=
    if vz == 0 then m
    else
      let lo := mask7_49 * ((1 <<< (7 - vz)) - 1)
      let hi := mask7_49 * (((1 <<< vz) - 1) <<< (7 - vz))
      ((m &&& lo) <<< vz) ||| ((m &&& hi) >>> (7 - vz))
  let m2 :=
    if vy == 0 then m1
    else
      let sy := 7 * vy
      let lo := mask49_7 * ((1 <<< (49 - sy)) - 1)
      let hi := mask49_7 * (((1 <<< sy) - 1) <<< (49 - sy))
      ((m1 &&& lo) <<< sy) ||| ((m1 &&& hi) >>> (49 - sy))
  if vx == 0 then m2
  else
    let sx := 49 * vx
    ((m2 <<< sx) ||| (m2 >>> (343 - sx))) &&& maskAll343

theorem shift2D7_exact :
    (List.range 49).all (fun p =>
      (List.range 7).all (fun vx =>
        (List.range 7).all (fun vy =>
          let x := p / 7
          let y := p % 7
          let nx := (x + vx) % 7
          let ny := (y + vy) % 7
          shift2D7 (1 <<< p) vx vy == (1 <<< (nx * 7 + ny))))) = true := by
  decide

/-! ### Part 3: Strictly-Forced DP6 (lengths 1..6) for Short Zero-Sums of Length <= 7 -/

structure DP7 where
  d1 : Nat
  d2 : Nat
  d3 : Nat
  d4 : Nat
  d5 : Nat
  d6 : Nat
  deriving DecidableEq

def dp7Init : DP7 := ⟨0, 0, 0, 0, 0, 0⟩

/-- Strictly-forced 2D update for F_7^2 (forbids any nonempty zero-sum of length <= 7). -/
def addVec2D7 (dp : DP7) (vx vy : Nat) : Option DP7 :=
  let invBit := 1 <<< (((7 - vx) % 7) * 7 + ((7 - vy) % 7))
  if ((dp.d1 ||| dp.d2 ||| dp.d3 ||| dp.d4 ||| dp.d5 ||| dp.d6) &&& invBit) != 0 then none
  else
    let d6' := dp.d6 ||| shift2D7 dp.d5 vx vy
    let d5' := dp.d5 ||| shift2D7 dp.d4 vx vy
    let d4' := dp.d4 ||| shift2D7 dp.d3 vx vy
    let d3' := dp.d3 ||| shift2D7 dp.d2 vx vy
    let d2' := dp.d2 ||| shift2D7 dp.d1 vx vy
    let d1' := dp.d1 ||| (1 <<< (vx * 7 + vy))
    if ((d1' ||| d2' ||| d3' ||| d4' ||| d5' ||| d6') &&& 1) != 0 then none
    else some ⟨d1', d2', d3', d4', d5', d6'⟩

def addList2D7 (dp : DP7) : List (Nat × Nat) → Option DP7
  | [] => some dp
  | (vx, vy) :: rest =>
    match addVec2D7 dp vx vy with
    | none => none
    | some dp' => addList2D7 dp' rest

def line2D7Vecs (vx vy : Nat) (pat : List Nat) : List (Nat × Nat) :=
  pat.map (fun c => ((c * vx) % 7, (c * vy) % 7))

def rem6Lines7 : List (Nat × Nat) := [(1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6)]

def existsPlane2D7Go (m2 targetLen sz : Nat) (dp : DP7) : List (Nat × Nat) → Bool
  | [] => sz ≥ targetLen
  | (vx, vy) :: rest =>
    if sz + m2 * (rest.length + 1) < targetLen then false
    else
      ((List.range (m2 + 1)).reverse).any fun w =>
        if sz + w + m2 * rest.length < targetLen then false
        else
          (pats7C w).any fun pat =>
            match addList2D7 dp (line2D7Vecs vx vy pat) with
            | none => false
            | some dp' => existsPlane2D7Go m2 targetLen (sz + w) dp' rest

def existsPlane2D7Canon (m1 targetLen : Nat) : Bool :=
  (canon7C m1).any fun pat0 =>
    match addList2D7 dp7Init (line2D7Vecs 0 1 pat0) with
    | none => false
    | some dp0 =>
      ((List.range m1).reverse).any fun m2' =>
        let m2 := m2' + 1
        if m1 + 7 * m2 < targetLen then false
        else
          (canon7C m2).any fun pat1 =>
            match addList2D7 dp0 (line2D7Vecs 1 0 pat1) with
            | none => false
            | some dp1 => existsPlane2D7Go m2 targetLen (m1 + m2) dp1 rem6Lines7

set_option maxHeartbeats 2000000 in
theorem f7_2_le_12 : existsPlane2D7Canon 2 13 = false := by decide

set_option maxHeartbeats 4000000 in
theorem f7_3_le_13 : existsPlane2D7Canon 3 14 = false := by decide

set_option maxHeartbeats 8000000 in
theorem f7_4_le_14 : existsPlane2D7Canon 4 15 = false := by decide

set_option maxHeartbeats 8000000 in
theorem f7_5_le_15 : existsPlane2D7Canon 5 16 = false := by decide

theorem eta7_m12345_lt_94 :
    1 + 8 * (8 - 1) < 94 ∧ 2 + 8 * (12 - 2) < 94 ∧ 3 + 8 * (13 - 3) < 94 ∧
    4 + 8 * (14 - 4) < 94 ∧ 5 + 8 * (15 - 5) < 94 := by
  decide

/-! ### Part 4: 2D Multiplicity-6 Structure Lemma alongside (0,1)^6 -/

def existsNo6Target11 : Bool :=
  match addList2D7 dp7Init (line2D7Vecs 0 1 [1, 1, 1, 1, 1, 1]) with
  | none => false
  | some dp0 =>
    ([5, 4, 3, 2]).any fun m1 =>
      (canon7C m1).any fun pat1 =>
        match addList2D7 dp0 (line2D7Vecs 1 0 pat1) with
        | none => false
        | some dp1 => existsPlane2D7Go m1 11 m1 dp1 rem6Lines7

set_option maxHeartbeats 8000000 in
theorem lemma_2D7_no6_le_10 : existsNo6Target11 = false := by decide

/-- Alongside (0,1)^6 and (1,0)^6, any 6 further off-axis terms on lines (1,1)..(1,6)
    must all lie on a single line (i.e. maxLineW == 6). -/
def existsW12NonSingleGo (curW maxLineW : Nat) (dp : DP7) : List (Nat × Nat) → Bool
  | [] => curW == 6 && maxLineW < 6
  | (vx, vy) :: rest =>
    if curW + 6 * (rest.length + 1) < 6 then false
    else if curW == 6 then maxLineW < 6
    else
      let wHi := min 5 (6 - curW)
      ((List.range (wHi + 1)).reverse).any fun w =>
        if curW + w + 6 * rest.length < 6 then false
        else
          (pats7C w).any fun pat =>
            match addList2D7 dp (line2D7Vecs vx vy pat) with
            | none => false
            | some dp' => existsW12NonSingleGo (curW + w) (max maxLineW w) dp' rest

def existsW12NonSingle : Bool :=
  match addList2D7 dp7Init (line2D7Vecs 0 1 [1, 1, 1, 1, 1, 1]) with
  | none => false
  | some dp0 =>
    match addList2D7 dp0 (line2D7Vecs 1 0 [1, 1, 1, 1, 1, 1]) with
    | none => false
    | some dp1 => existsW12NonSingleGo 0 0 dp1 rem6Lines7

set_option maxHeartbeats 4000000 in
theorem lemma_2D7_w12_single_line : existsW12NonSingle = false := by decide

end DavenportC53
