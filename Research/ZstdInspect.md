# Exact Zstandard output size on unvalidated input

## What gets verified

[InspectStream](../RCompress/Formats/Zstd/InspectStream.lean)
proves, for every input, policy and output limit,

```lean
Inspect.size p k xs = (Zstd.decode p k xs).map List.length
```

The equivalence covers every rejection. The theorem
`Inspect.size_iff` gives a second formulation against the
declarative byte-stream relation. This addresses the treeless
counterexample to [literal erasure](ZstdProjection.md).

1. Parse the series including skippable frames. Require nonempty
   input. Thread a cumulative budget and a running count.
2. For an ordinary frame with the checksum bit *clear*, enforce
   the policy, resolve the actual dictionary, read and validate
   each literal pool with its previous Huffman book, then read the
   sequence section with its previous tables. Apply the exact
   [sequence inversion](ZstdNeed.md) without replaying matches.
   A successful block updates all three tracks, the output count
   and both resource floors. Validate raw payload lengths and
   RLE payload shape without replicating block output.
3. Reject oversize regenerated blocks, inaccessible references,
   failed tracks, a mismatched declared size and exhausted credit.
   For checksummed frames use the verified ring evaluator including
   XXH64. The count-only result has no authority to bypass a digest.

[InspectPart](../RCompress/Formats/Zstd/InspectPart.lean) and
[InspectChain](../RCompress/Formats/Zstd/InspectChain.lean)
prove necessity and construct byte outputs for sufficiency.
They also show that erasing the tree from any successful analysis
reproduces the trusted semantic summary. This one-way refinement
does not bootstrap trust in a positive erased result.
[InspectFrame](../RCompress/Formats/Zstd/InspectFrame.lean)
composes dictionary resolution, the two paths and declared sizes.
See [RFC 8878 §§3–6](https://www.rfc-editor.org/rfc/rfc8878#section-3)
and the [policy notes](ZstdDecoder.md).

## Resource model and handoff

The prototype parses all frames first. On a frame without a
checksum it stores no match output or ring and does not construct
the entire frame output. It still builds literal lists of up to
131,072 bytes per compressed block, sequence lists and entropy
workspaces. Keep the actual parsed dictionary state. Even when
clipped content would suffice later, omitting the initial entropy
tables is unsound. A port could stop on a cumulative overrun at
each block. The executable checks the frame credit after the
geometry pass. Avoid inferring early failure or constant space
for the whole input. Checked frames retain the full replay cost.

[InspectLimit](../RCompress/Cost/InspectLimit.lean) bounds every
success by the minimum of credit and
`131072 × floor(max(0,compressed−6)/4)`. The extremal family
attains this for each wire length of at least eight when there is
enough credit. Otherwise it is rejected. For chains of full RLE
blocks accounting for size requires one summary update per four
body bytes. Regenerating their complete output would write 131,072
bytes per block. This compares logical updates and writes, without
assigning CPU cycle equivalence.

## Vectors

`lake exe ZInspectStudy` checks
[10,080 prefix queries and ten sharp sizes](Data/ZInspect.csv)
against ring replay or the proved extremal formula. The prefix
grid includes both rules, two window policies and twelve budgets.
There are 148 successful prefix queries. A bad next frame can
still have a valid shorter prefix. The 4,102-byte witness returns
134,217,728 with sufficient credit and fails one byte short,
without constructing that large output.

Using the [block projection corpus](ZstdProjection.md), run
`LC_ALL=C .lake/build/bin/ZInspectStudy .research-cache/corpus/*.bin`
under a C-locale shell. The [rows](Data/ZInspectCorpus.csv)
compare full-credit and short-credit decisions on 55 originals
and check both geometry summaries. All 44 reference originals
carry a checksum. The eleven Lean files omit it. Each block
body was also tested inside a separate checksum-free, unknown-size
8 MiB frame with ring replay as the length oracle. Those synthetic
vectors exercise semantic inspection for all workloads. They are
not instructions to remove checksums from user data.
