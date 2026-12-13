# Optimal length-limited codes with packed merge decisions

The starting point is [Larmore and Hirschberg's package-merge
algorithm](https://ics.uci.edu/~dhirschb/pubs/LenLimHuff.pdf).
This independent Lean development studies a reconstruction based on
counts at each denomination, a packed stream of merge choices and
a linear scan of the resulting code-length runs. The proofs also cover
zero weights and arbitrary input order.

The public entry point is `RCompress.PrefixCode.PM.fast weights B`.
Use at least two active symbols, a positive maximum width B, and at
most 2ᴮ active symbols. All supplied symbols here require codes, even
if their observed weight is zero. Omitted symbols and format-specific
singleton codes require an outer policy. The result contains positive
widths in input symbol order. It minimizes weighted code length and,
among ties, total code length. Code description cost and match choices
are outside this objective.

## Specification and reduction

For n active symbols, a candidate is a list of n natural lengths lᵢ
at most B. Define its area and cost by

```text
area = Σ 2^(B − lᵢ)       price = Σ wᵢ lᵢ.
```

The independent constraint is area ≤ 2ᴮ. When n ≥ 2 it excludes
zero-length symbols automatically, since one would occupy all available
space. [Complete](../RCompress/Prefix/Complete.lean) bridges this
convention and the canonical reader's convention, where zero means an
absent symbol. A complete result occupies exactly 2ᴮ slots in both
models. [exists_iff](../RCompress/Prefix/Train.lean) proves the alphabet
capacity criterion for n ≥ 2.

Sort weights into nondecreasing order. Give each symbol one coin at
each denomination 1,2,4,…,2^(B−1), all with its own weight as price.
A length l selects the l largest denominations. Their total face
value is 2ᴮ − 2^(B−l). Kraft feasibility therefore corresponds to
a total of **at least** (n−1)2ᴮ. At a denomination one can minimize
the price for a fixed count by taking the cheapest prefix.

The reduction needs both directions.

* [LengthOptimum](../RCompress/Prefix/LengthOptimum.lean) builds
  selection counts from arbitrary feasible lengths. Replacing each
  row by its cheapest prefix can only reduce cost. This step does not
  assume competing lengths were sorted.
* [Lengths](../RCompress/Prefix/Lengths.lean) converts counts back to
  lengths. In sorted order the length at index i is the number of row
  counts strictly greater than i. Moving each symbol's selections to
  the highest denominations can only increase face value. The resulting
  area fits and weighted cost is unchanged. No nesting assumption is
  needed for this part.

## Solving the count problem

At each nonfinal level pair adjacent prices and drop an unpaired
last item. Merge these package prices with a fresh copy of the alphabet.
Record one source bit for each entry, breaking equal prices in favor
of the package. At the final level select 2(n−1) entries. Walk back
through the merge bits. If i of the first k selected entries came
from packages, select 2i at the preceding level and k−i from this
level's fresh alphabet.

Why can we drop odd leftovers? Each demand before the last level is
even in that level's units. If a comparison takes an odd count in the
lowest row, removing one still leaves enough value to meet that
demand, and all prices are nonnegative. The recursion permits excess
value in a competing choice. The constructed solution meets the
target exactly. This also gives existence by comparing with choosing
all coins when n ≤ 2ᴮ.

* [PackageMerge](../RCompress/Prefix/PackageMerge.lean) proves sorted
  output, optimal prefix splits and exact reconstruction from the mask.
* [Packages](../RCompress/Prefix/Packages.lean) proves order and charging
  of adjacent pairs, including the odd case.
* [Coin](../RCompress/Prefix/Coin.lean) proves optimality by recursively
  collapsing an arbitrary admissible comparison and lifting the answer.
* [SymbolOrder](../RCompress/Prefix/SymbolOrder.lean) proves transport
  of costs, area and lengths through sorting and restoring indices.

### Why weighted cost alone is insufficient

Zero weights create an important exception. With two zero weights and
B = 2, the raw price-optimal construction gives [2,1], leaving one
unused slot. [PackageTie.gap](../RCompress/Prefix/PackageTie.lean)
checks this example. In a full-tree profile that answer is unsuitable.
Replace wᵢ by (nB + 1)wᵢ + 1. This preserves weighted optimality
because the sum of lengths is between zero and nB. It then minimizes
that sum among weighted optima. The answer becomes [1,1].

All adjusted prices are positive. [Saturation](../RCompress/Prefix/Saturation.lean)
proves there is no remaining slack. For maximum actual length h, the
area and capacity are multiples of 2^(B−h). Any positive slack is
therefore enough to shorten a longest code by one. This would strictly
reduce adjusted price, contradicting optimality.

## Reconstruction refinements

**One scan.** The coin solution hits its target exactly and the lengths
fill the tree exactly. Equality is therefore required in every
per-symbol face-value bound. [Nested](../RCompress/Prefix/Nested.lean)
proves each column's ones form a suffix and the selection counts are
nondecreasing. Read them from smallest denomination to largest. If the
next count is k and the previous was j, emit k−j symbols at the current
width and reduce the width by one. [WidthScan](../RCompress/Prefix/WidthScan.lean)
proves equality with the full column calculation. Counting one event
per consumed level and per output symbol gives n + B, compared with nB
incidence tests for the conceptual matrix.

**Packed ranks.** [PackedRank](../RCompress/Prefix/PackedRank.lean)
packs source bits in little-endian octets. A prefix rank counts the ones
in full bytes and a final partial byte. Alignment zeros never alter an
answer. `recover` proves exact equality with the recursive solver.
Rank reads are bounded by the mask length and by max(1,ceil(k/8)).
The saved trace contains no package pointers or weights. Keep both
active price rows and the original sorted prices available while
merging.

**Omit the top merge.** A nondecreasing admissible profile with n ≥ 2
must end in n. Capping every count at n−1 would leave a total below
(n−1)2ᴮ. The last selection of 2(n−1) must therefore contain n
original items and n−2 packages. Begin one row earlier at 2(n−2)
and append n to the reconstructed counts. For B = 1 the whole answer
is already fixed. [OmitTop.fast_eq](../RCompress/Prefix/OmitTop.lean)
proves exact equality of the returned widths, including ties.
Use `trained` and `train_min` after rewriting by `fast_eq`.

## Work and memory

The reference uses stable sorting and list operations. With unit-cost
arithmetic, merge work is linear per row. From m₀ = n the next length
is mᵢ₊₁ = n + floor(mᵢ/2), strictly less than 2n. The packed version
saves B−2 masks when B ≥ 2. All rank queries together can read at most
the saved mask bytes. Reconstruction uses the linear run scan. The
overall bound including both sorts is O(n log n + nB). The saved
bits still have O(nB) growth. The linear-space reconstruction in the
original paper is a different space and recomputation tradeoff.

[PackageMerge cost proofs](../RCompress/Cost/PackageMerge.lean) include
the exact ceiling-rounded byte recurrence independent of the weights.
For n = 286 and B = 15 the full packed trace needs 972 bytes, the
shortened one 900. For 30 symbols at B = 15 the shortened trace
needs 100 bytes and for 19 at B = 7 it needs 24. These numbers exclude
sorting, the active rows, array and list metadata, symbol indices,
the returned codebook and any allocator overhead. The 900-byte bound
holds across all smaller DEFLATE literal/length alphabets as well.
With at most 286 entries, depth 15 and total weight at most 2³², each
adjusted row sum and hence each package price fits in 48 unsigned bits.
Other alphabets or deeper trees need their own bound.

## Evidence

[LengthVectors](../RCompress/Oracle/LengthVectors.lean) enumerates the
independent feasible positive length vectors. It proves that the
optimized weighted cost agrees with this exhaustive oracle.
`BookStudy --oracle` checks 4,530 histogram and depth combinations,
1,059,824 feasible comparisons, and both objectives. The domain is
2–5 symbols with weights 0–3 or six symbols with weights 0–2, and
depths 1–4. Infeasible capacities have empty reference sets. Among the
feasible inputs the unadjusted optimizer left holes on 426 and returned
a different sum of lengths on 1,316. A kernel-checked skewed case with
five unit weights and one weight of 100 costs 214 bits at depth three
versus 117 at depth four.

[Books.csv](Data/Books.csv) records uniform, one-spike, sparse,
decaying and irregular weights at seven format-relevant sizes.
For the 286-symbol uniform case the shortened masks require 453 rank
reads, compared with 852 on the sparse case, even though their storage
is identical. The matrix and scan columns are the two reconstruction
event counts. There is no native throughput inference. When future
work compares complete blocks it must also account for the distribution
of widths in symbol order and the cost of transmitting the tree.

```bash
set -euo pipefail
lake build
lake test
lake exe BookStudy --oracle
.lake/build/bin/BookStudy --sizes | cmp - Research/Data/Books.csv
```
