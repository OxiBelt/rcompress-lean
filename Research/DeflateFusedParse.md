# Fixed DEFLATE with a joint replay objective

## Wire prices enter the parser

Use one final fixed block under [RFC 1951 §§3.2.3–3.2.6](https://www.rfc-editor.org/rfc/rfc1951.html#section-3.2.6).
The fixed token price includes literal or length code bits,
distance code bits and applicable extra fields. Add three
block header bits and the seven-bit end-of-block symbol.
The earlier [fixed encoder](../RCompress/Formats/Deflate/Shortest.lean)
proves this agrees with `fixedBits`. The model uses code 285
for length 258 and the existing distance and length tables.

[FusedParse](../RCompress/Formats/Deflate/FusedParse.lean) instantiates the [joint workload](DirectPackedSearch.md).
The filter methods are the original graph, [per-token
dominance](DirectMatchFilter.md) and [interval coverage](DirectSpanFilter.md).
The distance extra-field width orders the distance-dependent
part of every equal-length match charge. `consistent` proves
this before enabling the interval implementation.

## Exact scope

At positive width `answer` gives the graph contract,
`equivalent` preserves observable price sets and `projection`
binds every witness to fixed bits and true cross-token issue
count. The full constructor retains as many hash predecessors
as the smaller of the allowed history and 32,768. `global`
then compares against the full independent expansion relation
with the same history budget. The bound still applies to the
maximal rewritten operands, not only the original distances.
The optimum is conditional on the selected fixed block model,
one direct width and the independent within-copy rewrites.
It does not include tree training or block splitting.

## Replay and controls

[FParseStudy](../FParseStudy.lean) exercises literals on both sides of the fixed-tree
width change, presets, repetitions and [the missed parse](DirectMatchWitness.md).
All 294 complete cases agree with 7,692 enumerated admissible
paths. The workloads have 417 separate surviving prices.
Across the three methods five selected witnesses differ from
the original, with no disagreement on price or bytes.
Reproduce [FParse](Data/FParse.csv) with `lake exe FParseStudy | cmp - Research/Data/FParse.csv`.
