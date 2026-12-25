# Tao Optimization Constant 53a — Lean 4 (`v4.36.0`) Palomar Package (v2.0.0)

**Repository:** https://github.com/joangorting/ainders-davenport-c3-palomar-53a (release tag `v2.0.0`, archive `tao_53a_palomar_v2_0_0.zip`)

Unconditional formal proof in Lean 4 (`v4.36.0`) that Tao's optimization constant $C_{53}$
— the supremum of the normalized Davenport constants of the rank-three groups $C_n^3$ — satisfies

$$3 \le C_{53} := \sup_{n \ge 2} \frac{D(C_n^3) - 1}{n - 1} \le \frac{461}{142} < \frac{13}{4} = 3.25.$$

For $n = 143$, the proof gives $D(C_{143}^3) \le 462$. This closes the exception to the strict inequality below $13/4$ in the earlier $231/71$ bound. The proof does not establish equality at $n = 143$ or determine the exact value of $C_{53}$.

## Target theorems (`Challenge.lean` / `Solution.lean` / `comparator.json`)

| Theorem | Statement | Axioms |
|---|---|---|
| `Constant53.c53_lower_bound` | `(3 : ℝ) ≤ C53` | `propext`, `Classical.choice`, `Quot.sound` |
| `Constant53.c53_le_461_div_142` | `C53 ≤ 461 / 142` | `propext`, `Classical.choice`, `Quot.sound` |
| `Constant53.c53_lt_13_div_4` | `C53 < 13 / 4` | `propext`, `Classical.choice`, `Quot.sound` |
| `Constant53.c53_upper_bound` | `C53 ≤ 4` | `propext`, `Classical.choice`, `Quot.sound` |

- **Zero `sorry`** outside the 4 intended stubs in `Challenge.lean`.
- **Zero `native_decide`**, `ofReduceBool`, `axiom`, `unsafe`, `implemented_by`, `extern`, or `partial`.
- **100% `module` headers** across all 28 `.lean` files (`Challenge.lean` is 71 lines and imports only Mathlib; `Solution.lean` does not import `Challenge.lean`).
- **Toolchain:** `leanprover/lean4:v4.36.0`, Mathlib pinned at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (`v4.36.0`).

## Proof overview

1. **Definitions & Base Cases** (`Statement.lean`, `Defs.lean`, `GroupRingOlson.lean`, `FreezeSchmid.lean`, `DoubleDavenport.lean`, `HanZhang.lean`, `SmallPrimes.lean`, `Telescoping.lean`):
   Olson's theorem $D(C_{p^a}^3) = 3p^a - 2$, Freeze–Schmid inductive peeling, Bhowmik–Schlage-Puchta ladder, local bounds $A(2) = 3$, $A(3) = 6$, and the universal bound $D_k(C_p^3) \le pk + (355p - 507)/54$ for primes $p \ge 7$, $k \ge 12$.
2. **Reiher & Two-Pack Steinitz Interpolation** (`ReiherSq.lean`, `TwoPack.lean`, `SteinitzTwoPack.lean`):
   Reiher's theorem $s(C_p^2) \le 4p - 3$ and, for primes $p \ge 5$ and integers $r \ge 0$ satisfying $2r + 3 \le p$, the two-pack Steinitz-exchange estimate $s_{\le p+r}(C_p^3) \le \max(18p - 29 - 8r,\; 19p - 36 - 17r)$.
3. **Prime $p = 5$** (`EtaFiveCert.lean`, `EtaFive47.lean`):
   Pure kernel-`decide` certificates establishing $\eta(C_5^3) \le 47$ and $A(5) = 16$ ($k \ge 1$).
4. **Prime $p = 11$** (`MatroidUnion.lean`, `QuadricGeometry.lean`, `LemmaAElevenCert.lean`, `LemmaAEleven.lean`, `QuadricLemmaA.lean`):
   Edmonds' matroid-union reserve descent, Dickson's affine quadric dichotomy, and pure kernel-`decide` 3-sum certificates over $\mathbb{F}_{11}$ establishing $s_{\le 14}(C_{11}^3) \le 141$, $s_{\le 15}(C_{11}^3) \le 127$, and $A(11) = 55$ ($k \ge 10$).
5. **Prime $p = 7$** (`EtaSevenCert2D.lean`, `EtaSevenCert3DCore.lean`, `EtaSevenCert3D_1.lean`, `EtaSevenCert3D_2.lean`, `EtaSevenCert3D_3.lean`, `EtaSeven94.lean`):
   Pure kernel-`decide` 2D/3D certificates establishing $\eta(C_7^3) \le 94$, combined with the reserve-descent engine to yield $A(7) = 30$ ($k \ge 8$).
6. **Global Combination** (`PrimeSevenAndGlobal.lean`):
   The local bounds use $A(13) = 69$ and $A(17) = 94$. A prime-power divisor $p^a \ge 19$ gives a normalized upper bound of $175/54 < 461/142$. Of the remaining 479 integers, 465 are handled by kernel `decide` (`checkAll465Divisors_ok`) and 14 by a separate case analysis and arithmetic proof. The largest of the resulting upper estimates is $461/142$ at $n=143$.

## Build and verification commands

```bash
# 1. Fetch Mathlib cache (optional, speeds up initial setup)
lake exe cache get

# 2. Strict zero-warning build of library and Solution. Challenge has four intended stubs.
lake --wfail build
lake build Challenge

# 3. Lean kernel replay (note: invoke one explicit module per process)
lake env leanchecker -v Solution
lake env leanchecker -v --fresh Solution

# 4. Optional local diagnostic export for NanoDa (four targets)
lake env leanexport Solution -- \
  Constant53.c53_lower_bound \
  Constant53.c53_le_461_div_142 \
  Constant53.c53_lt_13_div_4 \
  Constant53.c53_upper_bound > /tmp/solution_53a.ndjson
# Run nanoda_bin on /tmp/solution_53a.ndjson with permitted_axioms =
# ["propext", "Classical.choice", "Quot.sound"] and unpermitted_axiom_hard_error = true.
```

These local checks and the four-target diagnostic export cover different aspects of the proof.
Palomar separately compares the exported Challenge and Solution, then requires an independent
kernel check, normally con-ron. The registry controls the checkers and their configuration.
See the [submission instructions](https://github.com/PalomarRegistry/PalomarSubmission).

## Provenance and licensing

The project uses the MIT License (see `LICENSE`). See `THIRD_PARTY_NOTICES.md` and `LICENSES/Apache-2.0.txt` for third-party material. Portions derive from `xccElephant/davenport-c53-lean`
(Chucheng Xiang, MIT) and `lluiseriksson/davenport-c53-steinitz` (Lluís Eriksson, MIT;
`EtaFiveCert.lean`). Core `Constant53` definitions and `c53_lower_bound` / `c53_upper_bound`
statements follow `google-deepmind/formal-conjectures` PR #9075 (Apache-2.0, Copyright 2026
The Formal Conjectures Authors; see `THIRD_PARTY_NOTICES.md`).

The [53a history](https://teorth.github.io/optimizationproblems/constants/53a.html) includes
$56/17$ (Xiang), $62/19$ (Eriksson), and $463/142$ (Wright).
[Wright's earlier argument](https://github.com/d3lefts/d3lefts/blob/3f2d5f2d8e8a9808b32c751ff92968b620ca7514/research/optimization-constants/2026-12-16/53a/PROOF.md)
proves $s_{\le 9}(C_7^3) \le 79$. This package proves the same lemma in Lean as
`DavenportC53.sLeConstant_seven_9_le` without taking it as a hypothesis.
[Houlberg](https://github.com/teorth/optimizationproblems/pull/1084) and
[Tiruviluamala](https://github.com/teorth/optimizationproblems/pull/1092) proposed
$231/71 = 462/142$ in two separate contributions. The bound proved here improves it by $1/142$.

## AI-Assisted Research & Verification Disclosure

This work was conducted by **Anders Houlberg** (Research Lead, Ainders Math Lab, Copenhagen, Denmark) using Ainders Math Lab's AI-assisted mathematical research and formal-verification workflow, covering literature analysis, search-heuristic engineering, formalization, code synthesis, and independent multi-model adversarial review. Every mathematical claim and certificate in this repository is independently machine-checked by formal proof kernels and/or deterministic external verifiers, and the human author takes full responsibility for the release.
