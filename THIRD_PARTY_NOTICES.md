# Third-party notices

## MIT components

Portions of the proof derive from [Chucheng Xiang’s Lean development](https://github.com/xccElephant/davenport-c53-lean) and from [Lluís Eriksson’s formalization](https://github.com/lluiseriksson/davenport-c53-steinitz), including the use of `EtaFiveCert.lean`. The [MIT licence](LICENSE) includes their original copyright notices.

## Apache-2.0 components

Copyright 2026 The Formal Conjectures Authors.

The definitions `Constant53.davenportConstant`, `Constant53.normalizedDavenport`, and `Constant53.C53`, and the two statements `Constant53.c53_lower_bound` and `Constant53.c53_upper_bound` are based on [Formal Conjectures PR #9075](https://github.com/google-deepmind/formal-conjectures/pull/9075). See the [compared source revision](https://github.com/hamster-codemaker/formal-conjectures/blob/5073b51bc77aecad714ec80d65910db1a14c2616/FormalConjectures/OptimizationConstants/53a.lean) and the [Apache License, Version 2.0](LICENSES/Apache-2.0.txt).

The files `Challenge.lean` and `DavenportC53/Statement.lean` use direct Mathlib imports in place of `FormalConjecturesUtil`. The project excludes the upstream attributes and the open exact-value question. It revises documentation and adds two upper-bound statements in the Challenge. The corresponding Solution supplies proofs. Both files replace the original nonzero proof by an explicit term to keep the two exported definitions aligned.
