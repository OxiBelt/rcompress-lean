# Reusing terminal padding to open the next block

An aligned splice can retain the entire right operand.
On the left, the final flag has to be cleared. Can the
unused high bits of the left operand’s final byte be
retained as the first bits of a silent filler? This is
a separate constraint on the spelling of the join.
A raw stream can have any ignored bit pattern there.

Work in the complete profile, with the conventions of the
[raw stream](Deflate.md) and the [alignment study](Alignment.md).
Let p be the unpadded bit count of the left operand and h
its ignored bits in increasing wire order. The length d
of h equals padding(p), from zero to seven. A compatible
sequence has no output, stays within the specified block
budget, ends byte aligned and starts with exactly h. Each
of its block flags is nonfinal because the right operand
follows. For d = 0 the empty sequence suffices.

## Classify by the first silent block

[PadPrefix](../RCompress/Formats/Deflate/PadPrefix.lean)
proves that the following first-bit tests suffice even
when the observed prefix is shorter than three bits.

- **Stored** requires agreement with 0,0,0 up to the
  first three positions. Place any remaining bits of h
  in the ignored gap, followed by zeros as needed.
  This block is already aligned. There is no reason
  to add another block.
- **Fixed** requires agreement with the entire observed
  part of 0,1,0 followed by seven zero end bits. A silent
  fixed block has exactly this body. Pay ten bits, debit
  one block, and solve the earlier unrestricted alignment
  problem with the residual budget.
- **Dynamic** requires agreement with 0,0,1 over the
  observed opening. Use at most four remaining bits of h
  to set the low HLIT bits. The [constrained filler](DynamicFillers.md)
  then gives the smallest aligned end attainable by
  any sequence starting with a dynamic block.

Select the smallest feasible bit price in this order.
The first bit must be zero and reserved type 11 cannot
open a valid block. In particular, a requirement to
preserve arbitrary ignored bits can be infeasible at
every budget. [PadMenu](../RCompress/Algorithms/PadMenu.lean)
tests at most three options and prices them without
constructing each full dynamic tree.
[PadAccept](../RCompress/Algorithms/PadAccept.lean)
proves validity, budget and prefix agreement.
[PadCover](../RCompress/Algorithms/PadCover.lean)
starts from an arbitrary legal filler sequence, separates
the first block and builds an eligible option at no
higher price. [PadMinimum](../RCompress/Algorithms/PadMinimum.lean)
therefore proves exact feasibility and minimum length.
This covers any number of empty blocks and all permissible
ways of encoding their trees. The selected method depends
only on p mod 8, h and the block cap truncated at three.

## How often does it work?

There are 1+2+4+…+128 = 255 possible pairs of phase
and padding. [PadCensus](../RCompress/Cost/PadCensus.lean)
proves enumeration without duplicates and counts exactly
how many distinct pairs pass.

| Maximum added blocks | Accepted pairs |
|---:|---:|
| 0 | 1 |
| 1 | 66 |
| 2 or more | 71 |

The third block can still reduce length. At the saturated
budget the selected methods over all passing pairs were
one direct, 33 stored, six starting fixed and 31 dynamic.
These are counts on a finite test space. They give no
estimate of the frequency of arbitrary padding in service.

A constrained optimum takes at most 95 bits. The maximum
is attained at phase one with a dynamic opening and
four remaining one bits. At phase six with two unused
zeros the constraint forces at least 42 bits, compared
with the ten-bit fixed aligner when reuse is optional.
This case would be lost by pruning the stored option
using only the three [earlier objectives](JoinSchedule.md).

## Composition and handoff

[PadSeam](../RCompress/Cost/PadSeam.lean)
proves the opened prefix includes all the original
ignored bits in place and costs at most eleven bytes
beyond the original left input. The extra length is the
filler price less d, divided by eight. That difference
is a nonnegative multiple of eight.
[Pad.link](../RCompress/Formats/Deflate/PadWire.lean)
checks both raw fields and cumulative output before
returning the opened prefix followed by the untouched
right bytes. The exact input characterization requires
an eligible left attachment as well as a valid right
operand from empty history. Retain the same dictionary
and window on the left. If preserving its old padding
is optional, use the unconstrained aligner as a fallback.
The prototype still reserializes the opened prefix.
The proof of bit identity enables a much smaller edit.

[KeepStudy](../KeepStudy.lean) enumerated actual fixed
sequences, fixed then stored, every possible first stored
gap and all 128 prescribed dynamic blocks. The oracle
prices their emitted bits and compares prefixes directly.
The [results](Data/KeepChecks.txt) cover all 255 pairs
at budgets zero through four and 192950 candidate checks.
Every successful small join matched exact inflation, the
first input with its sole block flag cleared and the
unchanged second payload. GNU gzip 1.14 verified all
71 saturated test outputs and all eleven
[corpus results](Data/KeepCorpus.csv).

The corpus used adjacent level-six payloads in the
earlier ordering. Every ignored bit was zero. All
eleven joins changed one original left byte and
preserved the entire right suffix. Across them,
insisting on padding reuse added 15 bytes relative
to unrestricted aligned joining. Some applications
may prefer a second edit to the first input in exchange
for fewer inserted bytes. There is no hardware timing
claim.

Prepare the [corpus](Corpus.md) and execute from the
project root.

```bash
set -eo pipefail
lake build KeepStudy
lake exe KeepStudy .lake/keep | cmp - Research/Data/KeepChecks.txt
for f in .lake/keep/*.gz
do
  gzip -dc < "$f" | cmp - "${f%.gz}.bin"
done
export LC_ALL=C
.lake/build/bin/KeepStudy .research-cache/keep-fixtures | cmp - Research/Data/KeepChecks.txt
.lake/build/bin/KeepStudy .research-cache/keep-corpus .research-cache/corpus/*.bin | cmp - Research/Data/KeepCorpus.csv
for f in .research-cache/keep-{fixtures,corpus}/*.gz
do
  gzip -dc < "$f" | cmp - "${f%.gz}.bin"
done
```
