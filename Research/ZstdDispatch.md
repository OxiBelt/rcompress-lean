# Pick the validating pass by checksum obligation

## Exact dispatcher

[MoveChoice](../RCompress/Formats/Zstd/MoveChoice.lean)
proves `Retarget.Dispatch.checked = Retarget.checked` as
functions. This covers every byte input, dictionary policy,
source credit and target goal. A successful plan retains the
same body and the same complete set of [header
choices](ZstdHeaderMenu.md). It does not change the input's
checksum or infer validity from the size field.

| Source | Work required by this plan |
| --- | --- |
| With checksum | [Fused rolling replay](ZstdCapture.md), need inversion and XXH64 |
| Without checksum | [Width-only literal validation](ZstdWidth.md), entropy and repeat transitions, counts and maxima |

After resolving a checksum-free source dictionary, avoid
materializing the literal pool, RLE runs and match expansions.
Validate the sequence section, history access and exact
declared content size. [WidthExtent](../RCompress/Formats/Zstd/WidthExtent.lean)
folds the outer block extent into that same traversal. A
separate backward walk over the block list is unnecessary.
The flag is available in the header, so the choice needs
no speculation. Both branches still parse and retain input.
On one branch the history and current output are live. On
the other the compressed-domain work and size counters can
remain substantial. There is no uniform constant-space claim
for the implementation.

## Unbounded family with fixed window

[DispatchLimit](../RCompress/Cost/DispatchLimit.lean) reuses
the [extremal block family](../RCompress/Cost/ZstdExtremal.lean).
A single checksum-free frame with m positive full RLE blocks
occupies 6+4m bytes. The dispatcher returns a plan exactly at
credit at least 131072m. The required window is always
131072, for every target rule. A low target cap may make
that plan infeasible to emit. The exact output and window
formulas hold for arbitrary natural m≥1 in this model.

With the [HTTP window profile](https://www.rfc-editor.org/rfc/rfc9659#section-3)
a single segment ceases to be possible after 64 blocks.
The ordinary descriptor remains feasible. Keep output
accounting wide and independent of the window field. This
distinction holds even if application policy separately
limits the permitted output or rejected work.

## Reproduction

`lake exe ZDispatchStudy` checks eight [run
counts](Data/ZDispatch.csv), exact-credit and short-credit
calls and syntax rejects. At 2,048 runs an 8,198-byte input
represents 268,435,456 bytes of output. Only the size and
window requirements are computed. No external decoder
receives that large fixture.

Run `.lake/build/bin/ZDispatchStudy .research-cache/corpus/*.bin`
for [55 workload comparisons](Data/ZDispatchCorpus.csv).
Each original frame and its checksum-free test variant must
agree with the full replay plan and reject a short credit.
Each checksummed original also has a deliberately incorrect
digest variant that must fail. Across the original external
frames the hash takes 11,243,136 input bytes. The corresponding
checksum-free variants use the width reader and require no
hash input. These are separate test vectors. The dispatcher
never removes a checksum to obtain a cheaper route.
