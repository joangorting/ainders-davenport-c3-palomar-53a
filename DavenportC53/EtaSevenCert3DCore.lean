/-
Copyright (c) 2026 Anders Houlberg. All rights reserved.
Released under MIT license as described in the file LICENSE.
-/
module

@[expose] public section

/-!
  DavenportC53/EtaSevenCert3DCore.lean
  Pure-Init witness-carrying certificate verifier for 9-mult-6 core elimination in F_7^3.
  Uses no 343-bit shifts, no bitmasks, and no `native_decide`: every conflict is certified
  by an explicit 12-bit linear-combination witness over {e1, e2, e3, v2, q1, q2, q3}
  summing to (0, 0, 0) mod 7 of length <= 7.
-/

namespace DavenportC53

/-- Verify that `{e1^6, e2^6, e3^6, (a,0,b)^6, q1^6, q2^6, q3^6}` contains a nonempty zero-sum
    of length `<= 7`, witnessed by `pack = c4 + 8*u1 + 64*u2 + 512*u3`.
    When `u_i = 0`, `q_i` is unused (so `q2 = 0` or `q3 = 0` is safe). -/
def checkWit7 (a b q1 q2 q3 pack : Nat) : Bool :=
  let c4 := pack &&& 7
  let u1 := (pack >>> 3) &&& 7
  let u2 := (pack >>> 6) &&& 7
  let u3 := (pack >>> 9) &&& 7
  if c4 < 7 && u1 < 7 && u2 < 7 && u3 < 7 then
    let ls := c4 + u1 + u2 + u3
    if ls == 0 || ls > 7 then false
    else
      let sx := (c4 * a + u1 * (q1 / 49) + u2 * (q2 / 49) + u3 * (q3 / 49)) % 7
      let sy := (u1 * ((q1 % 49) / 7) + u2 * ((q2 % 49) / 7) + u3 * ((q3 % 49) / 7)) % 7
      let sz := (c4 * b + u1 * (q1 % 7) + u2 * (q2 % 7) + u3 * (q3 % 7)) % 7
      ls + (7 - sx) % 7 + (7 - sy) % 7 + (7 - sz) % 7 ≤ 7
  else false

/-- Single-vector conflict against `B4 = {e1, e2, e3, (a,0,b)}`: enforces `u2 = u3 = 0`. -/
def checkSingle7 (a b q pack : Nat) : Bool :=
  checkWit7 a b q 0 0 (pack &&& 63)

/-- Pair conflict `{x, y}` against `B4 ∪ extra`:
    - `kind = 0`: pair conflict `{x, y}` against `B4` (`u3 = 0`)
    - `kind = k + 1`: triple conflict `{extra[k], x, y}` against `B4` (requires `k < extra.length`). -/
def checkPairAgainst7 (a b : Nat) (extra : List Nat) (x y tagPack : Nat) : Bool :=
  let kind := tagPack >>> 12
  let pack := tagPack &&& 4095
  match kind with
  | 0 => checkWit7 a b x y 0 (pack &&& 511)
  | k + 1 =>
    match extra[k]? with
    | none => false
    | some e => checkWit7 a b e x y pack

/-- Verify every pair `(x, y)` in `cls` (with `x` before `y`) conflicts against `B4 ∪ extra`. -/
def checkRow7 (a b : Nat) (extra : List Nat) (x : Nat) : List Nat → List Nat → Bool
  | [], [] => true
  | y :: ys, tp :: tps =>
    if checkPairAgainst7 a b extra x y tp then checkRow7 a b extra x ys tps else false
  | _, _ => false

def checkClique7 (a b : Nat) (extra : List Nat) : List Nat → List (List Nat) → Bool
  | [], [] => true
  | x :: xs, row :: rows =>
    if checkRow7 a b extra x xs row then checkClique7 a b extra xs rows else false
  | _, _ => false

/-- Partition `S` into `k` buckets according to `assign` (all entries `< k`). -/
def bucketSplit7 (k : Nat) (S assign : List Nat) : Option (List (List Nat)) :=
  let rec go (S assign : List Nat) (buckets : List (List Nat)) : Option (List (List Nat)) :=
    match S, assign with
    | [], [] => some (buckets.map List.reverse)
    | x :: xs, c :: cs =>
      if c < k then
        go xs cs (buckets.modify c (x :: ·))
      else none
    | _, _ => none
  go S assign (List.replicate k [])

def checkAllCliques7 (a b : Nat) (extra : List Nat) :
    List (List Nat) → List (List (List Nat)) → Bool
  | [], [] => true
  | cls :: clss, w :: ws =>
    if checkClique7 a b extra cls w then checkAllCliques7 a b extra clss ws else false
  | _, _ => false

/-- Filter `S_rest` in lockstep with `elimWits`:
    `0` keeps `w`; `tp + 1` checks `checkPairAgainst7 a b extra u w tp` and drops `w`. -/
def filterElim7 (a b : Nat) (extra : List Nat) (u : Nat) :
    List Nat → List Nat → Option (List Nat)
  | [], [] => some []
  | w :: ws, e :: es =>
    if e == 0 then
      match filterElim7 a b extra u ws es with
      | none => none
      | some keep => some (w :: keep)
    else
      if checkPairAgainst7 a b extra u w (e - 1) then
        filterElim7 a b extra u ws es
      else none
  | _, _ => none

/-- Split `S` at index `idx` into `(u, S_rest)` preserving all other elements. -/
def extractAt7 : Nat → List Nat → Option (Nat × List Nat)
  | _, [] => none
  | 0, x :: xs => some (x, xs)
  | n + 1, x :: xs =>
    match extractAt7 n xs with
    | none => none
    | some (u, rest) => some (u, x :: rest)

/-- Compact witness-carrying proof tree that NO `need`-subset of `S` extends `B4 ∪ extra`
    to a short-zero-free mult-6 core in F_7^3. -/
inductive CoreCert7 where
  | color (assign : List Nat) (classWits : List (List (List Nat)))
  | branch (idx : Nat) (elimWits : List Nat) (sub : CoreCert7) (rest : CoreCert7)

def verifyCert7 (a b : Nat) : Nat → List Nat → List Nat → CoreCert7 → Bool
  | 0, _, _, _ => false
  | need' + 1, extra, S, .color assign classWits =>
    match bucketSplit7 need' S assign with
    | none => false
    | some buckets => checkAllCliques7 a b extra buckets classWits
  | need' + 1, extra, S, .branch idx elimWits sub rest =>
    match extractAt7 idx S with
    | none => false
    | some (u, S_rest) =>
      match filterElim7 a b extra u S_rest elimWits with
      | none => false
      | some S_keep =>
        if verifyCert7 a b need' (u :: extra) S_keep sub then
          verifyCert7 a b (need' + 1) extra S_rest rest
        else false

/-- Filter `{1..342} \ {49, 7, 1, 49*a+b}` at root using `rootWits` (length 342). -/
def filterRoot7 (a b : Nat) (rootWits : List Nat) : Option (List Nat) :=
  let v2q := 49 * a + b
  let rec go (q : Nat) : List Nat → Option (List Nat)
    | [] => if q == 343 then some [] else none
    | w :: ws =>
      if q == 49 || q == 7 || q == 1 || q == v2q then
        go (q + 1) ws
      else if w == 0 then
        match go (q + 1) ws with
        | none => none
        | some keep => some (q :: keep)
      else
        if checkSingle7 a b q (w - 1) then go (q + 1) ws else none
  go 1 rootWits

def verifyOrbit7 (a b : Nat) (rootWits : List Nat) (cert : CoreCert7) : Bool :=
  match filterRoot7 a b rootWits with
  | none => false
  | some S0 => verifyCert7 a b 5 [] S0 cert

/-- Verify the 15 surviving `(a, b) ∈ {1..6}^2` with `{e1^6, e2^6, e3^6, (a,0,b)^6}`
    short-zero-free: all other 21 pairs have a direct conflict against `{e1,e2,e3}`. -/
def survV2Allowed7 : List (Nat × Nat) :=
  [(1,1), (1,6), (6,1),
   (1,2), (1,5), (2,1), (3,4), (4,3), (5,1),
   (1,3), (1,4), (2,5), (3,1), (4,1), (5,2)]

def hasBase3Conflict7 (a b : Nat) : Bool :=
  ([1, 2, 3, 4, 5, 6]).any fun k =>
    k + (7 - (k * a) % 7) % 7 + (7 - (k * b) % 7) % 7 ≤ 7

theorem survV2_only_15_base3 :
    ([1, 2, 3, 4, 5, 6]).all (fun a =>
      ([1, 2, 3, 4, 5, 6]).all fun b =>
        survV2Allowed7.contains (a, b) || hasBase3Conflict7 a b) = true := by
  decide

end DavenportC53
