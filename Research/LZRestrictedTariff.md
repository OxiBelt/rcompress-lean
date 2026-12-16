# Restrict offers before encoding a path

[RestrictedTariff](../RCompress/Algorithms/Waves/RestrictedTariff.lean) takes a token predicate and an arbitrary reverse tariff.
The initial state and the finishing rule stay fixed. On a disallowed
edge the list of offers becomes empty for all suffix states. Induction
on the path gives equality of the encoding relation including prior
state, tags and accumulated bits. Existentially hiding the encoding
gives the statement for prices. Schedules are unaffected because they
still refer to the original tokens. Consequently a single solver can
work over the original graph with fewer offers.

[JGuardStudy](../JGuardStudy.lean) uses two possible previous states, path-dependent charges and
a finishing state restriction. It checks the encoding lists *before*
closing the state. Length five and allowance one leave 1,024 of 32,768
encodings. This measures a synthetic branching factor. It makes no
assumption about a DEFLATE or Zstandard bit distribution.
Reproduce [JGuard](Data/JGuard.csv) with `lake exe JGuardStudy | cmp - Research/Data/JGuard.csv`.

Use this rule only for a predicate on the token in a fixed context.
A restriction depending on the incoming coding state needs the full
transition relation. Testing inside the offer generator still leaves
a traversal of suffix labels to remove.
