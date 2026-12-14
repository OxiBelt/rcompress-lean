# Pricing an extra source edit

Consider a boundary before which all insertion choices
must end byte aligned. Impose a **positive block cap**
at this boundary. Fix the classified raw input and the
[edit-count comparison](ByteEdit.md). Ask two questions
together. How many original bytes must change? How
much shorter can the aligned result become if a second
edit is allowed?

## Turning local plans into marginal benefits

[Earn](../RCompress/Algorithms/Earn.lean)
prices the smallest unrestricted and padding-compatible
fillers. Use the following two numbers for this boundary.

- Required changes D is one if old padding can be kept.
  Otherwise it is two.
- If compatible padding is available, the benefit G is
  the difference of the two minimum bit lengths divided
  by eight. Otherwise it is zero.

Both candidate lengths end aligned. The subtraction is
nonnegative and divisible by eight.
[EarnOffer](../RCompress/Algorithms/EarnOffer.lean)
proves the arithmetic and constructs each permitted
choice. On an equal-length tie keep the one-edit form.
For G > 0 taking the smaller representation necessarily
costs two changes. Otherwise it would contradict the
minimum cost with one edit. [EarnExact](../RCompress/Cost/EarnExact.lean)
proves the actual change count, not just a budget
inequality. [EarnCover](../RCompress/Cost/EarnCover.lean)
shows that every legal filler can be matched or improved
both in output bytes and source changes by one of the
two choices. This reduces a potentially unbounded
local decision to at most one optional unit-cost edit.

## Classification

Only six positive benefits occur. Here is the
[complete census](Data/EarnTable.csv) over the 255 phase
and ignored-bit pairs. Blocked means one edit is
infeasible. The counter for zero covers feasible
single-edit ties.

| Block budget | Blocked | 9 | 8 | 7 | 4 | 2 | 1 | 0 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| 1 | 189 | 0 | 0 | 31 | 1 | 0 | 0 | 34 |
| 2 | 184 | 2 | 0 | 29 | 1 | 3 | 3 | 33 |
| 3 and higher | 184 | 2 | 8 | 21 | 1 | 3 | 10 | 26 |

The unpadded bit length gives the phase p. Obtain the
ignored bits as the integer v whose lowest bit is the
first unused bit. For an aligned input use zero. Otherwise
divide the terminal byte by 2^p and discard the remainder.
[EarnIndex](../RCompress/Algorithms/EarnIndex.lean)
proves this projection from the byte array equals the
bit-list specification.

Index one of eight 32-bit words by p. Classify v by

| Column | Condition |
|---:|---|
| 0 | v mod 8 = 0 |
| 1 | v = 2 |
| 2 | v mod 8 = 4 |
| 3 | all remaining values |

Read three bits at shift
`min(27, 9×column + 3×(min(cap,3)−1))`. The fourth
column is implicitly zero. An initial exact-integer
formula could shift by 33 in that column. Saturating
the shift at 27 uses three reserved zero bits and
keeps every extraction inside one 32-bit word. Report zero means blocked.
Reports 1 through 7 mean a single edit is possible
with the gains 9, 8, 7, 4, 2, 1, 0 respectively.
[EarnCode](../RCompress/Algorithms/EarnCode.lean)
proves equivalence on every positive cap and length
consistent with the padding. The lookup is for costing.
Preserve the actual ignored bits for emission.

## Information needed

The [witnesses](../RCompress/Cost/EarnObserve.lean)
give all eight joint answers at cap three. Any standalone
summary from which one can reconstruct both D and G
therefore needs at least eight distinct codes. Three bits
are sufficient and necessary when no other information
about the source or phase is supplied at readout.

At phase one, seven ignored bits are available.
For v = 2 every single-bit flip changes the joint
answer. Any set of observed bit positions sufficient
to certify the answer at this input must include all
seven. This concerns individual bit probes. The array
implementation can load them together in one byte.

## Validation and use

[EarnStudy](../EarnStudy.lean) builds actual fixed-block
sources for every phase and ignored-bit combination.
It compares the table, feasibility and savings to both
edit descriptors at block caps 1, 2, 3, 4 and 1000,
a total of 1275 cost reports. On the [33 corpus
fields](Data/EarnCorpus.csv), the potential gains with
a three-block cap had the following distribution.

| GNU gzip level | Zero | One | Two | Four | Sum of possible savings |
|---:|---:|---:|---:|---:|---:|
| 1 | 8 | 1 | 1 | 1 | 7 |
| 6 | 6 | 1 | 1 | 3 | 15 |
| 9 | 7 | 1 | 1 | 2 | 11 |

All corpus tail bits were zero. Preserve the full
alphabet of benefits for arbitrary valid input. These
numbers describe using each field as a left operand.
Do not charge the final field of a series unless it
also needs to be opened.

After preparing the [raw corpus](Corpus.md), run

```bash
set -eo pipefail
export LC_ALL=C
lake build EarnStudy
lake exe EarnStudy | cmp - Research/Data/EarnTable.csv
.lake/build/bin/EarnStudy .research-cache/corpus/*.bin | cmp - Research/Data/EarnCorpus.csv
```

The format-specific lookup costs one optional source
byte read and one logical table access given an existing
mark. Validation, marker acquisition and actual patch
writing remain separate. The 32-byte figure counts the
eight words only, without runtime representation or code.
No timing or hardware result follows.
