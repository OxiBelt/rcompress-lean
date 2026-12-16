# Group every row of the joint parser

## One implication is enough

Labels can dominate each other only if their encoding
states agree. Therefore any deterministic function of
that state gives a compatible comparison key. Decoder
room, task count and code bits still participate in the
original comparison. Adding one of these unordered
coordinates to the key would require a separate proof.

[GroupedStep](../RCompress/Algorithms/Waves/GroupedStep.lean) replaces row selection with the [adaptive
selector](WavePreferenceSelect.md) and proves equality
of the full table at every depth by induction. It
leaves edge generation, coding choices and the final
price comparison untouched.

[HRowStudy](../HRowStudy.lean) tests a small deterministic weighted transducer
at seven lengths, three moduli and three cutoffs. All
63 configurations agree even on ordering within rows.
The 20-byte instance retains 1,166 labels across 21
rows and peaks at 101 labels. Reproduce [HRow](Data/HRow.csv) with
`lake exe HRowStudy | cmp - Research/Data/HRow.csv`. This artificial transducer tests substitution
independently of the Zstandard pricing equations.
