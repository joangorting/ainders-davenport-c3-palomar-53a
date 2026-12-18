/-
Copyright (c) 2026 Chucheng Xiang. All rights reserved.
Released under MIT license as described in the file LICENSE.
Ported to Lean v4.36.0 module system from xccElephant/davenport-c53-lean (MIT).
-/
module

public import Mathlib
public import DavenportC53.Statement

@[expose] public section

open scoped BigOperators

/-!
# Auxiliary Zero-Sum Constants for the Davenport Constant of `C_n^3` (`C_{53}`)

The statement-level definitions `Constant53.davenportConstant`, `Constant53.normalizedDavenport`
and `Constant53.C53` live in `DavenportC53/Statement.lean`.

This file defines, in the `DavenportC53` namespace, the auxiliary zero-sum constants
(`kDavenport`, `sLeConstant`, `etaConstant`, `sConstant`) and their basic properties, including
the bridge `davenportConstant_eq_kDavenport_one` and the lower bound
`davenportConstant_ge_three_mul_sub_two`.
-/

namespace DavenportC53

section ZeroSumDefs

variable {G : Type*} [AddCommGroup G]

/-- A sequence `S : Fin l → G` has a nonempty zero-sum subsequence. -/
def HasZeroSum {l : ℕ} (S : Fin l → G) : Prop :=
  ∃ I : Finset (Fin l), I.Nonempty ∧ ∑ i ∈ I, S i = 0

/-- A sequence `S : Fin l → G` has `k` pairwise disjoint nonempty zero-sum subsequences. -/
def HasDisjointZeroSums (k : ℕ) {l : ℕ} (S : Fin l → G) : Prop :=
  ∃ f : Fin k → Finset (Fin l),
    (∀ i, (f i).Nonempty) ∧
    (∀ i, ∑ x ∈ f i, S x = 0) ∧
    Pairwise (fun i j => Disjoint (f i) (f j))

/-- A sequence `S : Fin l → G` has a nonempty zero-sum subsequence of length at most `L`. -/
def HasBoundedZeroSum (L : ℕ) {l : ℕ} (S : Fin l → G) : Prop :=
  ∃ I : Finset (Fin l), I.Nonempty ∧ I.card ≤ L ∧ ∑ i ∈ I, S i = 0

/-- A sequence `S : Fin l → G` has a zero-sum subsequence of exact length `L`. -/
def HasExactZeroSum (L : ℕ) {l : ℕ} (S : Fin l → G) : Prop :=
  ∃ I : Finset (Fin l), I.card = L ∧ ∑ i ∈ I, S i = 0

/-- The `k`-th generalized Davenport constant `D_k(G)`: the least `l` such that every sequence
of length `l` over `G` contains `k` pairwise disjoint nonempty zero-sum subsequences. -/
noncomputable def kDavenport (k : ℕ) (G : Type*) [AddCommGroup G] [Fintype G] : ℕ :=
  sInf {l : ℕ | ∀ S : Fin l → G, HasDisjointZeroSums k S}

/-- The short zero-sum constant `s_{≤ L}(G)`: the least `l` such that every sequence of length `l`
over `G` has a nonempty zero-sum subsequence of length at most `L`. -/
noncomputable def sLeConstant (L : ℕ) (G : Type*) [AddCommGroup G] [Fintype G] : ℕ :=
  sInf {l : ℕ | ∀ S : Fin l → G, HasBoundedZeroSum L S}

/-- The constant `η(G)` (parameterized by exponent `exp`): `s_{≤ exp}(G)`.
For `G = C_n^3`, `etaConstant n (Fin 3 → ZMod n)` is the standard constant `η(C_n^3)`. -/
noncomputable def etaConstant (exp : ℕ) (G : Type*) [AddCommGroup G] [Fintype G] : ℕ :=
  sLeConstant exp G

/-- The exact-length zero-sum constant `s_L(G)`: the least `l` such that every sequence of length
`l` over `G` has a zero-sum subsequence of exact length `L`.
For `G = C_n^3`, `sConstant n (Fin 3 → ZMod n)` is the standard Erdős–Ginzburg–Ziv constant
`s(C_n^3)`. -/
noncomputable def sConstant (L : ℕ) (G : Type*) [AddCommGroup G] [Fintype G] : ℕ :=
  sInf {l : ℕ | ∀ S : Fin l → G, HasExactZeroSum L S}

end ZeroSumDefs

section MonoProperties

variable {G : Type*} [AddCommGroup G]

lemma hasZeroSum_iff_hasDisjointZeroSums_one {l : ℕ} (S : Fin l → G) :
    HasZeroSum S ↔ HasDisjointZeroSums 1 S := by
  constructor
  · rintro ⟨I, hI, hsum⟩
    refine ⟨fun _ => I, fun _ => hI, fun _ => hsum, ?_⟩
    intro i j hij
    exact absurd (Subsingleton.elim i j) hij
  · rintro ⟨f, hne, hsum, _⟩
    exact ⟨f 0, hne 0, hsum 0⟩

lemma hasDisjointZeroSums_mono {k l₁ l₂ : ℕ} (hle : l₁ ≤ l₂) {S : Fin l₂ → G}
    (h : HasDisjointZeroSums k (fun i : Fin l₁ => S (Fin.castLE hle i))) :
    HasDisjointZeroSums k S := by
  rcases h with ⟨f, hne, hsum, hdisj⟩
  let emb : Fin l₁ ↪ Fin l₂ := ⟨Fin.castLE hle, Fin.castLE_injective hle⟩
  refine ⟨fun i => (f i).map emb, ?_, ?_, ?_⟩
  · intro i
    exact (hne i).map
  · intro i
    simpa [Finset.sum_map, emb] using hsum i
  · intro i j hij
    exact (Finset.disjoint_map emb).mpr (hdisj hij)

lemma hasBoundedZeroSum_mono {L l₁ l₂ : ℕ} (hle : l₁ ≤ l₂) {S : Fin l₂ → G}
    (h : HasBoundedZeroSum L (fun i : Fin l₁ => S (Fin.castLE hle i))) :
    HasBoundedZeroSum L S := by
  rcases h with ⟨I, hne, hcard, hsum⟩
  let emb : Fin l₁ ↪ Fin l₂ := ⟨Fin.castLE hle, Fin.castLE_injective hle⟩
  refine ⟨I.map emb, hne.map, by simpa using hcard, ?_⟩
  simpa [Finset.sum_map, emb] using hsum

lemma hasExactZeroSum_mono {L l₁ l₂ : ℕ} (hle : l₁ ≤ l₂) {S : Fin l₂ → G}
    (h : HasExactZeroSum L (fun i : Fin l₁ => S (Fin.castLE hle i))) :
    HasExactZeroSum L S := by
  rcases h with ⟨I, hcard, hsum⟩
  let emb : Fin l₁ ↪ Fin l₂ := ⟨Fin.castLE hle, Fin.castLE_injective hle⟩
  refine ⟨I.map emb, by simpa using hcard, ?_⟩
  simpa [Finset.sum_map, emb] using hsum

end MonoProperties

section BasicProperties

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- Exact equivalence between `Constant53.davenportConstant` and `kDavenport 1`. -/
theorem davenportConstant_eq_kDavenport_one :
    Constant53.davenportConstant G = kDavenport 1 G := by
  unfold Constant53.davenportConstant kDavenport
  congr 1
  ext l
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro h S
    exact (hasZeroSum_iff_hasDisjointZeroSums_one S).mp (h S)
  · intro h S
    exact (hasZeroSum_iff_hasDisjointZeroSums_one S).mpr (h S)

lemma kDavenport_le_of_forall {k B : ℕ} (h : ∀ S : Fin B → G, HasDisjointZeroSums k S) :
    kDavenport k G ≤ B :=
  Nat.sInf_le h

lemma davenportConstant_le_of_forall {B : ℕ} (h : ∀ S : Fin B → G, HasZeroSum S) :
    Constant53.davenportConstant G ≤ B :=
  Nat.sInf_le h

lemma sLeConstant_le_of_forall {L B : ℕ} (h : ∀ S : Fin B → G, HasBoundedZeroSum L S) :
    sLeConstant L G ≤ B :=
  Nat.sInf_le h

lemma sConstant_le_of_forall {L B : ℕ} (h : ∀ S : Fin B → G, HasExactZeroSum L S) :
    sConstant L G ≤ B :=
  Nat.sInf_le h

/-- Every sequence over `G` of length `|G| + 1` has a nonempty zero-sum subsequence
(via pigeonhole on partial sums). -/
lemma hasZeroSum_of_card_lt {l : ℕ} (hl : Fintype.card G < l) (S : Fin l → G) :
    HasZeroSum S := by
  let ps : Fin (l + 1) → G := fun k =>
    ∑ i ∈ Finset.univ.filter (fun i : Fin l => i.val < k.val), S i
  have hcard : Fintype.card G < Fintype.card (Fin (l + 1)) := by
    simp only [Fintype.card_fin]
    omega
  obtain ⟨a, b, hab, hps⟩ := Fintype.exists_ne_map_eq_of_card_lt ps hcard
  wlog hlt : a.val < b.val generalizing a b
  · exact this b a hab.symm hps.symm (by omega)
  let I : Finset (Fin l) := Finset.univ.filter (fun i : Fin l => a.val ≤ i.val ∧ i.val < b.val)
  have hIa : Disjoint (Finset.univ.filter (fun i : Fin l => i.val < a.val)) I := by
    rw [Finset.disjoint_filter]
    intro i _ h1 h2
    omega
  have hunion :
      (Finset.univ.filter (fun i : Fin l => i.val < a.val)) ∪ I =
      Finset.univ.filter (fun i : Fin l => i.val < b.val) := by
    ext i
    simp only [I, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  have hsum_union : ps a + ∑ i ∈ I, S i = ps b := by
    dsimp [ps]
    rw [← Finset.sum_union hIa, hunion]
  have hsum : ∑ i ∈ I, S i = 0 := by
    have : ps a + ∑ i ∈ I, S i = ps a + 0 := by rw [hsum_union, hps, add_zero]
    exact add_left_cancel this
  have hne : I.Nonempty := by
    refine ⟨⟨a.val, by omega⟩, ?_⟩
    simp only [I, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨le_rfl, hlt⟩
  exact ⟨I, hne, hsum⟩

/-- Every finite abelian group admits `k` disjoint nonempty zero-sums for sufficiently long
sequences. -/
lemma kDavenport_set_nonempty (k : ℕ) :
    {l : ℕ | ∀ S : Fin l → G, HasDisjointZeroSums k S}.Nonempty := by
  induction k with
  | zero =>
    refine ⟨0, fun S => ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩⟩
  | succ k ih =>
    rcases ih with ⟨l, hl⟩
    refine ⟨l + (Fintype.card G + 1), fun S => ?_⟩
    let S₁ : Fin l → G := fun i => S ⟨i.val, by omega⟩
    let S₂ : Fin (Fintype.card G + 1) → G := fun i => S ⟨l + i.val, by omega⟩
    obtain ⟨f, hne, hsum, hdisj⟩ := hl S₁
    obtain ⟨J, hJne, hJsum⟩ := hasZeroSum_of_card_lt (by omega) S₂
    let emb₁ : Fin l ↪ Fin (l + (Fintype.card G + 1)) :=
      ⟨fun i => ⟨i.val, by omega⟩, fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
    let emb₂ : Fin (Fintype.card G + 1) ↪ Fin (l + (Fintype.card G + 1)) :=
      ⟨fun i => ⟨l + i.val, by omega⟩, fun a b h => Fin.ext (by
        have := congrArg Fin.val h; dsimp at this; omega)⟩
    let g : Fin (k + 1) → Finset (Fin (l + (Fintype.card G + 1))) :=
      Fin.snoc (fun i => (f i).map emb₁) (J.map emb₂)
    refine ⟨g, ?_, ?_, ?_⟩
    · intro i
      refine Fin.lastCases ?_ ?_ i
      · simp [g, hJne.map]
      · intro j; simp [g, (hne j).map]
    · intro i
      refine Fin.lastCases ?_ ?_ i
      · simp only [g, Fin.snoc_last, Finset.sum_map]
        exact hJsum
      · intro j
        simp only [g, Fin.snoc_castSucc, Finset.sum_map]
        exact hsum j
    · intro i j hij
      have hdisj12 : ∀ a : Fin k, Disjoint ((f a).map emb₁) (J.map emb₂) := by
        intro a
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        rcases Finset.mem_map.mp hx1 with ⟨u, _, rfl⟩
        rcases Finset.mem_map.mp hx2 with ⟨v, _, hv⟩
        have hval := congrArg Fin.val hv
        change l + v.val = u.val at hval
        omega
      revert hij
      refine Fin.lastCases ?_ ?_ i
      · refine Fin.lastCases ?_ ?_ j
        · intro h; exact absurd rfl h
        · intro b _; simpa [g] using (hdisj12 b).symm
      · intro a
        refine Fin.lastCases ?_ ?_ j
        · intro _; simpa [g] using hdisj12 a
        · intro b hab
          have hab' : a ≠ b := fun h => hab (by rw [h])
          simpa [g] using (Finset.disjoint_map emb₁).mpr (hdisj hab')

/-- `kDavenport k G` satisfies the defining property for all `l ≥ kDavenport k G`. -/
lemma hasDisjointZeroSums_of_kDavenport_le {k l : ℕ} (hl : kDavenport k G ≤ l)
    (S : Fin l → G) : HasDisjointZeroSums k S := by
  have hmem := Nat.sInf_mem (kDavenport_set_nonempty (G := G) k)
  exact hasDisjointZeroSums_mono hl (hmem (fun i => S (Fin.castLE hl i)))

/-- `davenportConstant G` satisfies the defining property for all `l ≥ davenportConstant G`. -/
lemma hasZeroSum_of_davenportConstant_le {l : ℕ} (hl : Constant53.davenportConstant G ≤ l)
    (S : Fin l → G) : HasZeroSum S := by
  rw [davenportConstant_eq_kDavenport_one] at hl
  exact (hasZeroSum_iff_hasDisjointZeroSums_one S).mpr
    (hasDisjointZeroSums_of_kDavenport_le hl S)

/-- If `{l | ∀ S : Fin l → G, HasBoundedZeroSum L S}` is nonempty (e.g., witnessed by an upper
bound `B`), then every sequence of length `≥ sLeConstant L G` has a bounded zero-sum. -/
lemma hasBoundedZeroSum_of_sLeConstant_le {L B l : ℕ}
    (hB : ∀ S : Fin B → G, HasBoundedZeroSum L S)
    (hl : sLeConstant L G ≤ l) (S : Fin l → G) : HasBoundedZeroSum L S := by
  have hmem := Nat.sInf_mem (⟨B, hB⟩ : {n : ℕ | ∀ S : Fin n → G, HasBoundedZeroSum L S}.Nonempty)
  exact hasBoundedZeroSum_mono hl (hmem (fun i => S (Fin.castLE hl i)))

/-- Padding a sequence with `L - 1` zeros converts an `s_L(G)` upper bound into an `s_{≤ L}(G)`
upper bound: if `s_L(G) ≤ B` and `1 ≤ L ≤ B`, then `s_{≤ L}(G) ≤ B - (L - 1)`. -/
lemma sLeConstant_le_of_hasExactZeroSum {L B : ℕ} (hL : 1 ≤ L) (hLB : L - 1 ≤ B)
    (hB : ∀ S : Fin B → G, HasExactZeroSum L S) :
    sLeConstant L G ≤ B - (L - 1) := by
  apply sLeConstant_le_of_forall
  intro S
  let m := B - (L - 1)
  have hmB : m + (L - 1) = B := by omega
  let S' : Fin B → G := fun i =>
    if hi : i.val < m then S ⟨i.val, hi⟩ else 0
  obtain ⟨I, hIcard, hIsum⟩ := hB S'
  let I₀ : Finset (Fin B) := I.filter (fun i => i.val < m)
  let I₁ : Finset (Fin B) := I.filter (fun i => ¬ i.val < m)
  have hI₁_card : I₁.card ≤ L - 1 := by
    have hsub : I₁ ⊆ Finset.univ.filter (fun i : Fin B => m ≤ i.val) := by
      intro x hx
      simp only [I₁, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      omega
    calc I₁.card
        ≤ (Finset.univ.filter (fun i : Fin B => m ≤ i.val)).card := Finset.card_le_card hsub
      _ = B - m := by
          have hbij : (Finset.univ.filter (fun i : Fin B => m ≤ i.val)).card =
              (Finset.Ico m B).card := by
            refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
            · intro i hi
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico] at hi ⊢
              exact ⟨hi, i.isLt⟩
            · intro a _ b _ h; exact Fin.ext h
            · intro b hb
              simp only [Finset.mem_Ico] at hb
              refine ⟨⟨b, hb.2⟩, ?_, rfl⟩
              simp [hb.1]
          rw [hbij, Nat.card_Ico]
      _ = L - 1 := by omega
  have hI₀_ne : I₀.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hpart : I₀.card + I₁.card = I.card :=
      Finset.card_filter_add_card_filter_not (s := I) (p := fun i => i.val < m)
    rw [hempty, Finset.card_empty, zero_add] at hpart
    omega
  have hI₀_sum : ∑ i ∈ I₀, S' i = 0 := by
    have hsplit : ∑ i ∈ I₀, S' i + ∑ i ∈ I₁, S' i = ∑ i ∈ I, S' i :=
      Finset.sum_filter_add_sum_filter_not I (fun i => i.val < m) S'
    have hzero : ∑ i ∈ I₁, S' i = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      simp only [I₁, Finset.mem_filter] at hi
      simp [S', hi.2]
    rw [hzero, add_zero, hIsum] at hsplit
    exact hsplit
  have hlt_of_mem : ∀ x ∈ I₀, x.val < m := fun x hx => (Finset.mem_filter.mp hx).2
  let J : Finset (Fin m) := I₀.attach.image (fun x => ⟨x.1.val, hlt_of_mem x.1 x.2⟩)
  have hinj : ∀ a ∈ I₀.attach, ∀ b ∈ I₀.attach,
      (⟨a.1.val, hlt_of_mem a.1 a.2⟩ : Fin m) = ⟨b.1.val, hlt_of_mem b.1 b.2⟩ → a = b := by
    intro a _ b _ h
    exact Subtype.ext (Fin.ext (by simpa using congrArg Fin.val h))
  refine ⟨J, ?_, ?_, ?_⟩
  · rcases hI₀_ne with ⟨x, hx⟩
    exact ⟨⟨x.val, hlt_of_mem x hx⟩, Finset.mem_image.mpr ⟨⟨x, hx⟩, Finset.mem_attach _ _, rfl⟩⟩
  · calc J.card = I₀.attach.card := Finset.card_image_of_injOn (fun a ha b hb h => hinj a ha b hb h)
      _ = I₀.card := Finset.card_attach
      _ ≤ I.card := Finset.card_filter_le _ _
      _ = L := hIcard
  · rw [Finset.sum_image (fun a ha b hb h => hinj a ha b hb h)]
    have hEq : ∑ x ∈ I₀.attach, S ⟨x.1.val, hlt_of_mem x.1 x.2⟩ = ∑ i ∈ I₀, S' i := by
      rw [← Finset.sum_attach I₀ S']
      refine Finset.sum_congr rfl fun x _ => ?_
      have hx : x.1.val < m := hlt_of_mem x.1 x.2
      simp [S', hx]
    rw [hEq, hI₀_sum]

/-- Lower bound `3 * n - 2 ≤ D(C_n^3)` for every `n ≥ 1`, witnessed by `n - 1` copies of each of
the 3 standard basis vectors. -/
theorem davenportConstant_ge_three_mul_sub_two (n : ℕ) [NeZero n] :
    3 * n - 2 ≤ Constant53.davenportConstant (Fin 3 → ZMod n) := by
  have hn : 1 ≤ n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hnot : ∀ l ≤ 3 * (n - 1), ¬ (∀ S : Fin l → (Fin 3 → ZMod n), HasZeroSum S) := by
    intro l hl hAll
    let S₀ : Fin (3 * (n - 1)) → (Fin 3 → ZMod n) := fun i =>
      if i.val < n - 1 then Pi.single 0 1
      else if i.val < 2 * (n - 1) then Pi.single 1 1
      else Pi.single 2 1
    let S : Fin l → (Fin 3 → ZMod n) := fun i => S₀ (Fin.castLE hl i)
    obtain ⟨I, hIne, hIsum⟩ := hAll S
    let emb : Fin l ↪ Fin (3 * (n - 1)) := ⟨Fin.castLE hl, Fin.castLE_injective hl⟩
    let J := I.map emb
    have hJne : J.Nonempty := hIne.map
    have hJsum : ∑ i ∈ J, S₀ i = 0 := by
      simpa [J, Finset.sum_map, emb, S] using hIsum
    let J₀ := J.filter (fun i : Fin (3 * (n - 1)) => i.val < n - 1)
    let J₁ := J.filter (fun i : Fin (3 * (n - 1)) => n - 1 ≤ i.val ∧ i.val < 2 * (n - 1))
    let J₂ := J.filter (fun i : Fin (3 * (n - 1)) => 2 * (n - 1) ≤ i.val)
    have hJ₀_card : J₀.card ≤ n - 1 := by
      have hsub : J₀ ⊆ Finset.univ.filter (fun i : Fin (3 * (n - 1)) => i.val < n - 1) :=
        fun x hx => by simp only [J₀, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; exact hx.2
      calc J₀.card ≤ (Finset.univ.filter (fun i : Fin (3 * (n - 1)) => i.val < n - 1)).card :=
            Finset.card_le_card hsub
        _ = (Finset.range (n - 1)).card := by
            refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
            · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hi ⊢; exact hi
            · intro a _ b _ h; exact Fin.ext h
            · intro b hb; rw [Finset.mem_range] at hb; exact ⟨⟨b, by omega⟩, by simp [hb], rfl⟩
        _ = n - 1 := Finset.card_range _
    have hJ₁_card : J₁.card ≤ n - 1 := by
      have hsub : J₁ ⊆ Finset.univ.filter (fun i : Fin (3 * (n - 1)) => n - 1 ≤ i.val ∧ i.val < 2 * (n - 1)) :=
        fun x hx => by simp only [J₁, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; exact hx.2
      calc J₁.card ≤ (Finset.univ.filter (fun i : Fin (3 * (n - 1)) => n - 1 ≤ i.val ∧ i.val < 2 * (n - 1))).card :=
            Finset.card_le_card hsub
        _ = (Finset.Ico (n - 1) (2 * (n - 1))).card := by
            refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
            · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico] at hi ⊢; exact hi
            · intro a _ b _ h; exact Fin.ext h
            · intro b hb; rw [Finset.mem_Ico] at hb; exact ⟨⟨b, by omega⟩, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hb, rfl⟩
        _ = n - 1 := by rw [Nat.card_Ico]; omega
    have hJ₂_card : J₂.card ≤ n - 1 := by
      have hsub : J₂ ⊆ Finset.univ.filter (fun i : Fin (3 * (n - 1)) => 2 * (n - 1) ≤ i.val) :=
        fun x hx => by simp only [J₂, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; exact hx.2
      calc J₂.card ≤ (Finset.univ.filter (fun i : Fin (3 * (n - 1)) => 2 * (n - 1) ≤ i.val)).card :=
            Finset.card_le_card hsub
        _ = (Finset.Ico (2 * (n - 1)) (3 * (n - 1))).card := by
            refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
            · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico] at hi ⊢; exact ⟨hi, i.isLt⟩
            · intro a _ b _ h; exact Fin.ext h
            · intro b hb; rw [Finset.mem_Ico] at hb; exact ⟨⟨b, hb.2⟩, by simp [hb.1], rfl⟩
        _ = n - 1 := by rw [Nat.card_Ico]; omega
    have hcoord0 : (∑ i ∈ J, S₀ i) 0 = (J₀.card : ZMod n) := by
      rw [Finset.sum_apply, Finset.card_eq_sum_ones, Nat.cast_sum]
      rw [← Finset.sum_filter_add_sum_filter_not J (fun i : Fin (3 * (n - 1)) => i.val < n - 1)]
      have hrest : ∑ i ∈ J.filter (fun i : Fin (3 * (n - 1)) => ¬ i.val < n - 1), S₀ i 0 = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        simp only [Finset.mem_filter] at hi
        dsimp [S₀]
        split_ifs <;> simp_all
      rw [hrest, add_zero]
      refine Finset.sum_congr rfl fun i hi => ?_
      simp only [J₀, Finset.mem_filter] at hi
      simp [S₀, hi.2]
    have hcoord1 : (∑ i ∈ J, S₀ i) 1 = (J₁.card : ZMod n) := by
      rw [Finset.sum_apply, Finset.card_eq_sum_ones, Nat.cast_sum]
      rw [← Finset.sum_filter_add_sum_filter_not J (fun i : Fin (3 * (n - 1)) => n - 1 ≤ i.val ∧ i.val < 2 * (n - 1))]
      have hrest : ∑ i ∈ J.filter (fun i : Fin (3 * (n - 1)) => ¬ (n - 1 ≤ i.val ∧ i.val < 2 * (n - 1))), S₀ i 1 = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        simp only [Finset.mem_filter] at hi
        dsimp [S₀]
        split_ifs with h1 h2
        · simp
        · exfalso; exact hi.2 ⟨by omega, h2⟩
        · simp
      rw [hrest, add_zero]
      refine Finset.sum_congr rfl fun i hi => ?_
      simp only [J₁, Finset.mem_filter] at hi
      have h1 : ¬ i.val < n - 1 := by omega
      simp [S₀, h1, hi.2.2]
    have hcoord2 : (∑ i ∈ J, S₀ i) 2 = (J₂.card : ZMod n) := by
      rw [Finset.sum_apply, Finset.card_eq_sum_ones, Nat.cast_sum]
      rw [← Finset.sum_filter_add_sum_filter_not J (fun i : Fin (3 * (n - 1)) => 2 * (n - 1) ≤ i.val)]
      have hrest : ∑ i ∈ J.filter (fun i : Fin (3 * (n - 1)) => ¬ 2 * (n - 1) ≤ i.val), S₀ i 2 = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        simp only [Finset.mem_filter] at hi
        dsimp [S₀]
        split_ifs with h1 h2
        · simp
        · simp
        · omega
      rw [hrest, add_zero]
      refine Finset.sum_congr rfl fun i hi => ?_
      simp only [J₂, Finset.mem_filter] at hi
      have h1 : ¬ i.val < n - 1 := by omega
      have h2 : ¬ i.val < 2 * (n - 1) := by omega
      simp [S₀, h1, h2]
    have h0 : J₀.card = 0 := by
      have hz : (J₀.card : ZMod n) = 0 := by rw [← hcoord0, hJsum]; rfl
      have hdvd : n ∣ J₀.card := (ZMod.natCast_eq_zero_iff J₀.card n).mp hz
      exact Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
    have h1 : J₁.card = 0 := by
      have hz : (J₁.card : ZMod n) = 0 := by rw [← hcoord1, hJsum]; rfl
      have hdvd : n ∣ J₁.card := (ZMod.natCast_eq_zero_iff J₁.card n).mp hz
      exact Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
    have h2 : J₂.card = 0 := by
      have hz : (J₂.card : ZMod n) = 0 := by rw [← hcoord2, hJsum]; rfl
      have hdvd : n ∣ J₂.card := (ZMod.natCast_eq_zero_iff J₂.card n).mp hz
      exact Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
    rcases hJne with ⟨x, hx⟩
    by_cases hx0 : x.val < n - 1
    · have : x ∈ J₀ := Finset.mem_filter.mpr ⟨hx, hx0⟩
      rw [Finset.card_eq_zero] at h0; simp [h0] at this
    · by_cases hx1 : x.val < 2 * (n - 1)
      · have : x ∈ J₁ := Finset.mem_filter.mpr ⟨hx, ⟨by omega, hx1⟩⟩
        rw [Finset.card_eq_zero] at h1; simp [h1] at this
      · have : x ∈ J₂ := Finset.mem_filter.mpr ⟨hx, by omega⟩
        rw [Finset.card_eq_zero] at h2; simp [h2] at this
  have hne : {l : ℕ | ∀ S : Fin l → (Fin 3 → ZMod n),
      ∃ I : Finset (Fin l), I.Nonempty ∧ ∑ i ∈ I, S i = 0}.Nonempty :=
    ⟨Fintype.card (Fin 3 → ZMod n) + 1, fun S => hasZeroSum_of_card_lt (by omega) S⟩
  have hmem : ∀ S : Fin (Constant53.davenportConstant (Fin 3 → ZMod n)) → (Fin 3 → ZMod n),
      HasZeroSum S := Nat.sInf_mem hne
  by_contra hlt
  push Not at hlt
  have hle : Constant53.davenportConstant (Fin 3 → ZMod n) ≤ 3 * (n - 1) := by omega
  exact hnot _ hle hmem

end BasicProperties

end DavenportC53
