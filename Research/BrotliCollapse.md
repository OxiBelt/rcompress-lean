# Decode a singleton auxiliary alphabet without constructing a table

The [header tradeoff experiment](BrotliFactors.md) charged all width
commands equally. A 32-bit description with 1,024 direct ten-bit
widths looked expensive. Each width takes zero **payload bits** when
the auxiliary alphabet is a singleton. The decoder can exploit the
Kraft equation before attempting to read any commands.

## Complete classification

After the auxiliary fields in [RFC 7932 §3.5](https://www.rfc-editor.org/rfc/rfc7932.html#section-3.5),
let s be the only symbol. [SingleShape](../RCompress/Spec/SingleShape.lean)
and [SingleDigits](../RCompress/Spec/SingleDigits.lean) show the
following exhaustive alternatives on success.

| s | Main alphabet | Payload | Required test |
|---|---|---|---|
| 1 through 15 | Exactly 2^s copies of width s | Empty | 2^s ≤ alphabet limit |
| 16 | Exactly 256 copies of width eight | Fixed eight bits | Limit ≥ 256 and the full payload matches |
| 0, 17 or out of range | Impossible | None accepted | Reject |

Every command expands to the same width. Zero cannot fill the Kraft
sum. A positive width d contributes 2^(15−d), so the required list
has length 2^d. The initial anchor is eight. With only tag 16 the
digits must form **one** continuous chain. The proof recovers its
full digit list from the state transitions and uses uniqueness of
the biased radix-four expansion. The next eight bits must equal
`putFields 2 (digits 4 256)`. Comparing only the final count or
reading independent repeat lengths is insufficient.

## Replacing both decoding stages

[FlatTable](../RCompress/Algorithms/FlatTable.lean) proves equality
of the canonical trie alphabet and a fixed high-bit-first reader.
Every value below 2^d has its d-bit numeral as codeword. Inactive
symbols retain the empty word. Equality of the support and all words
implies equality of shapes and parsers, including residual bits.
[SingleReader](../RCompress/Formats/Brotli/SingleReader.lean) proves
both directions for every limit and every input. The proof covers
errors and arbitrary suffixes. It does not assume that data came
from this repository's encoder.

[FastPrefix](../RCompress/Formats/Brotli/FastPrefix.lean) supplies
a proved Lean compiler simplification theorem. The declarative
grammar remains available, as does an explicit baseline cursor
compiled before the rule. The regular auxiliary branch calls the
original continuation. In this build the compiler output for Switch
and Maps contained the replacement at all six call sites, covering
block type and count codes, context maps, and the three data books.

[CollapseWork](../RCompress/Cost/CollapseWork.lean) proves the original
successful script length. Direct singletons execute 2^d commands.
Tag 16 executes four, with eight payload bits. For limits through
1,128, at most 1,024 main widths can be materialized, and the new
path tests at most eight payload bits. [CollapsePeak](../RCompress/Experiments/CollapsePeak.lean)
proves that 1,024 is sharp for the prefix grammar. A 32-bit spelling
is accepted with a 1,128-symbol limit and rejected at 1,023 with
any following data. This statement is local to the prefix grammar.
There can be additional restrictions on a distance book, including
the maximum distance of an unused but active symbol.

## Consequences for scheduling

Retain the field parser, including its single-symbol detection and
validation. Dispatch once on auxiliary kind, with no speculative
payload consumption. In the special case compute d, check size,
check the tag payload if present and return a fixed field reader.
Keep d and the bit cursor. The work model eliminates the command
loop, expanded-width storage and construction of an alphabet trie.
It retains the auxiliary fields, a constant-size comparison for
tag 16, the cost of actual data reads and any later distance checks.
A direct field parser still reads d bits per data symbol. The Lean
list representation can allocate small temporary prefixes.
This change removes the apparent 1,024-command penalty in the
width expansion stage. Any throughput claim requires independent
implementation measurements.

## Qualification

[CollapseStudy](../CollapseStudy.lean) compares the explicit scalar
and optimized readers. The sweep varies all 18 symbols, all legal
skips for each symbol, all five positive auxiliary widths and ten
alphabet limits. Both readers agreed on 2,450 cases, of which 930
were accepted. They rejected all 8,905 proper truncations. For
tag 16 the test enumerates all bit strings of lengths zero through
eight at each legal skip, 1,533 trials, accepting exactly the single
payload per skip. The positive cases check output numerals, symbol
consumption and remainder identity.

```bash
set -euo pipefail
lake build CollapseStudy Vectors
lake exe CollapseStudy --oracle
lake exe CollapseStudy --vectors .lake/singleton-vectors
for f in .lake/singleton-vectors/*.br
do
  brotli -dc "$f" | cmp - "${f%.br}.bin"
done
```

Lean and Brotli CLI 1.2.0 recovered every byte from 45 literal
streams, covering widths 1 through 8 and the tag-16 case at all
five positive field depths. Use the [corpus protocol](Corpus.md)
to generate 44 whole-file fixtures at qualities 0, 4, 6 and 11.
Both paths below recovered every source.

```bash
for f in .research-cache/corpus/*.bin.*.br
do
  src=${f%.*.br}
  .lake/build/bin/Vectors unbr 1100000 < "$f" | cmp - "$src"
  .lake/build/bin/Vectors unbr-chunks 1100000 4096 < "$f" | cmp - "$src"
done
```
