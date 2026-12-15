# An exact two-position change under a fixed DEFLATE tariff

An encoder can improve a complete bitstream by exchanging
two code lengths. The cost has two parts, body and transmitted
header. This note handles the header's width runs, with
the metadata prices held fixed. It deliberately separates
pricing an edit from proving a particular tree edit legal.

## Reduce to positive runs

[XRunModel](../RCompress/Formats/Deflate/XRunModel.lean)
defines energy as the sum of charges for positive-width
runs, using the [closed-form price](DeflateSevenProbes.md).
A compatible edit requires no new active width and leaves
the zero runs unchanged. Holding the metadata assignment
fixed makes its other terms common to both inputs.
The fixed-price change predicts the new charge for that
assignment. Reoptimizing the metadata can improve it, so
the prediction also supplies an upper bound under the
specified legality and availability conditions.

[XLocalModel](../RCompress/Formats/Deflate/XLocalModel.lean)
derives one substitution from local run merges and splits.
An index lookup supplies the old run extents and the
adjacent runs of the new value. Subtract the old affected
fees and add the new ones using signed arithmetic.

## Correct the second move

For i < j and distinct positive values u and v, first
change u at i to v. To change the v at j back to u, its
right context is unchanged. Let g = j−i−1. The old v run
on the left of j grows across i precisely if it had length
g. In that case add the changed symbol and any contiguous
v run preceding i. The left extent of u is truncated to
at most g. [ExchangePairs](../RCompress/Formats/Deflate/ExchangePairs.lean)
proves these adjustments recover the single-move charge
on the actual intermediate word. The two signed changes
then telescope. For two nonzero symbols the swap preserves
the original zero groups even when the runs overlap.

The checked counterexample uses [2,1,2,2,2,2,2] at positions
one and two, indexed from zero. Price width one at seven,
width two at five, symbol 16 at one. The two edits priced
independently predict a saving of five bits. The true swap
costs five additional bits.

## Scope and replay

[XRunStudy](../XRunStudy.lean) compares fixed and reoptimized
charges. [XLocalStudy](../XLocalStudy.lean) checks 19,201
single changes. [XPairStudy](../XPairStudy.lean) compares
the corrected signed result to full rescoring in 13,642
pair trials. Naive addition disagreed in 2,834 cases,
including 43 strict sign reversals. The stress test
crosses the literal/distance boundary in the width list.
Such a pricing query is not itself a license to exchange
symbols between the two trees.

Build the run descriptors once, then issue a bounded
number of neighbor probes and arithmetic charges per
pair. The bound excludes the scan over pairs, the cost
of building the index, metadata training and actual bit
emission. A port must preserve the order of updates and
use enough signed range for both intermediate deltas.

Reproduce the [run](Data/XRun.csv), [local](Data/XLocal.csv)
and [pair](Data/XPair.csv) comparisons with

```bash
set -eo pipefail
lake exe XRunStudy | cmp - Research/Data/XRun.csv
lake exe XLocalStudy | cmp - Research/Data/XLocal.csv
lake exe XPairStudy | cmp - Research/Data/XPair.csv
```
