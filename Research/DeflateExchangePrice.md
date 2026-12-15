# Exact one-step selection with a fixed metadata code

The [two-site correction](DeflatePairCorrection.md)
prices a positive-width exchange in the concatenated
width stream. A legal tree operation has an additional
restriction. The two positions must be in the same
literal/length or distance alphabet.

## Body and header

[XTreeModel](../RCompress/Formats/Deflate/XTreeModel.lean)
swaps unequal positive depths u and v at i < j. The
permutation preserves the Kraft counts, alphabet size,
symbol support and availability of the end symbol.
The extra-bit charges stay fixed. If f denotes actual
event frequencies, the body delta is

    (f(i) − f(j)) × (v − u).

Include the end marker exactly once in the literal
frequencies. The distance histogram counts the emitted
distance symbols. A move on the distance side is
translated into the combined width index space before
looking up neighboring runs.

[ExchangePrice](../RCompress/Formats/Deflate/ExchangePrice.lean)
prepares the two views of one combined width list and
the frequency arrays. At fixed metadata prices, the
objective sums the positive-run energy and body size.
The omitted header terms are constant under these
exchanges. The forecast adds the coupled local change
to the signed frequency change. The proof connects this
to complete fixed-price objective differences on
sendable books and valid expansion paths.

## Search and implementation

The exhaustive oracle examines every allowed pair on
each side, accepts a strictly negative change and keeps
the source otherwise. It is optimal over the original
or one legal exchange at the fixed prices. A general
coverage theorem allows replacing this list by any
candidate set retaining a no-worse representative of
each move. Reoptimizing metadata after a successful
move preserves at least its predicted bit saving.
Byte rounding can hide a bit saving. Global optimality
over multiple moves or changed parses is not claimed.

Materialize the run and frequency arrays once for each
search, then reuse them for every move. The oracle has
quadratic pair count before eligibility filtering, with
a fixed number of descriptor accesses per pair. Its
purpose is to check smaller proposals. If the source
was already optimal for the body, a payload increase can
be justified only by a sufficiently large header reduction.

## Evidence

[XTreeStudy](../XTreeStudy.lean) checks 694 within-tree
edits including 23 payload ties. Each edited body must
round-trip the same tokens with the trailing bits intact.
[XPriceStudy](../XPriceStudy.lean) recomputes the entire
header and body for 5,666 pairs. Only the four perturbed
inputs had strict improvements, totaling 235 improving
pairs. On the nine original trained examples none
improved. Preserve this negative control when comparing
a faster search algorithm.

Replay [the edits](Data/XTree.csv) and
[the oracle](Data/XPrice.csv) with

```bash
set -eo pipefail
lake exe XTreeStudy | cmp - Research/Data/XTree.csv
lake exe XPriceStudy | cmp - Research/Data/XPrice.csv
```
