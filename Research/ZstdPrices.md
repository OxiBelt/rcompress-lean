# A sharp additive price for Zstandard

The original graph solver can price DEFLATE tokens exactly with a
stateless sum. That approach cannot directly price Zstandard sequences.
A new match can terminate a pending literal run, affect three reverse
FSE state machines, alter the recent-offset history and change padding.
Here we derive a price that is provably close to one independent wire
oracle and can still use nearest-distance intervals.

## Scope of comparison

Fix an input block partition and the [grouping profile](ZstdGroups.md).
A source chooses any valid LZ parse from empty history in each block.
The explicit reference encodes distances as d + 3, uses predefined
sequence tables, picks between raw and RLE literals, and compares the
compressed trial against the best plain representation. It includes
all headers, end markers, padding and the specified choice of final
FSE predecessors. `Estimate.oracle` minimizes the actual serialized trial
over the full parse enumeration. `oracle_frame` proves this yields the
minimum within that family after block selection and framing.

The new encoder may also optimize the offset aliases of its chosen parse.
The approximation compares it against the **explicit** oracle. The
denominator does not include general repeat-coded parses, dictionary or
cross-block matches, Huffman literals, custom tables, or a search over
partitions. A large advantage from repeat codes is entirely possible.

## Derivation

For one sequence let l denote its literal count, n its match length and
v = d + 3 its explicit offset. Use f = floor(log₂ v), M the match-length
extra bit count, E the literal-length extra count, and c the match code.
The predefined OF update U(f) is 4 at codes 6 through 8 and 5 elsewhere.
Let A(c) be 4 for code 1, 5 for codes 2 through 8 and 6 otherwise.

Charge 200 per literal and the following numerator per copy.

```text
99 + 23 · (A(c) + M + f + U(f))
```

The integer numerator avoids rounding in the path solver.
[ZstdPrice](../RCompress/Cost/ZstdPrice.lean) checks the following
properties against every relevant predefined cell and literal band.

* The LL update w lies in [4,6] and 23(w + E) ≤ 99 + 16l.
* The ML update z lies in [4,A(c)] and A(c) ≤ z + 1.
* f + U(f) ≥ 7 for a positive explicit distance.

For a nonfinal row let B = 8l + E + M + f + w + z + U(f). Let P be
the price of its literals plus the copy. Then 23B ≤ P ≤ 25B. For the
left inequality, the 16l above is precisely the difference between
200l and 23 · 8l. For the right inequality, the worst possible one-bit
ML overcharge is absorbed by z + f + U(f) ≥ 11 and w ≥ 4.

**Sharpness.** For the same request (l,v,n) = (1,4,5), two legal
successor triples (LL,OF,ML) = (0,0,0) and (32,0,32) cost 23 and
25 bits. Any state-independent whole-row numerator p with aB ≤ p ≤ bB
on all local transitions must satisfy 25a ≤ 23b. [whole_sharp](../RCompress/Cost/ZstdOptimum.lean)
proves the bound and its attainment. `sharp` also proves it for prices
on individual byte literals and copies. The coefficients can be
recovered from the constraints. A single trailing byte permits at
most 25 · 8 = 200. The zero-leading-literal version at successor zero
permits at most 25 · 15 = 375 for the copy. Adding the two saturates
the 25-bit row's lower constraint 23 · 25. Subtracting the match and
offset part of this copy gives 375 − 23 · (5 + 7) = 99.
This is optimality of **local inequalities** for all successor triples.
It does not claim that the worst-case frame ratio is attained.

## Lifting the certificate to bytes

The last sequence omits its entropy update. The three initial states
cost exactly 17 bits. Charge those bits to the last row in place of
its update. The price on that row has at least 99 + 23 · (4 + 4)
units excluding literal bytes and extra fields. The possible deficit
is 23 · 17 − 283 = 108. Trailing literal bytes need no extra count.
[Chain accounting](../RCompress/Cost/ZstdChain.lean) gives
23T ≤ P + 108 and P ≤ 25T, where T includes literal bytes at raw rate,
initial states, extra bits and all emitted updates.

For a compressed trial of D bytes, including literal header, count,
mode byte, marker and alignment, 184D ≤ P + 1580. The upper allowance is
108 + 23 · 64. The zero-sequence case has a separate, simpler proof.
Conversely, for a trial that strictly beats the plain alternatives,
P + 625 ≤ 200D. Such a trial has at least one sequence and a raw
literal pool. Every output byte originates in that pool by
`copy_origin` and `origin`. An RLE pool would make the entire block
uniform, allowing a plain one-byte RLE payload. A winning trial
therefore pays at least one literal header byte, one count byte,
one mode byte and one marker bit above T. This gives 625 = 25 · 25.

Let F and O count complete new and oracle frame bytes. Let K be the
number of blocks. [The block inequality](../RCompress/Cost/ZstdBlock.lean)
and [frame induction](../RCompress/Cost/ZstdGuarantee.lean) establish

```text
23 · F + 12 ≤ 25 · O + 113 · K
```

At block level subtract 625 from 1580 and divide by 8, rounding down
to 119. Including the three common header bytes reduces the constant
to 113. The six common frame header bytes account for the 12. The
bound allows independent incoming repeat histories. `portfolio_approx`
keeps the guarantee when also trying a second semantically valid
encoder before block selection. The two models may change future
states differently. Local selection alone does not imply a global
minimum against an arbitrary repeat-coded competitor.

## Implementation and space

[ZstdGraph](../RCompress/Algorithms/ZstdGraph.lean) separates the distance
and length terms. Distance cost is nondecreasing. At entry into the
four-bit OF range the one-bit width drop exactly offsets the increase
in f. Thus only the nearest source for each length is needed. Use
the [interval solver](Shortest.md). Cache length fees below 131 and
use 237 + 23 · floor(log₂(n − 3)) above that point. `fast_length`
proves this formula from the match bands. [ZstdNarrow](../RCompress/Cost/ZstdNarrow.lean)
proves that a suffix price is at most 200 times remaining bytes and
each valid candidate including its suffix fits in 25 unsigned bits
for a 128 KiB block. Widen before scaling for the comparison proofs.

The unrestricted implementation uses maximum length 131,072 and
depth 131,071. The proof holds with any number of buckets, including a
single chain. This is a correctness baseline. With depth D and length
cap U, the bound per block of N bytes is O(S + N(1 + DU + U)) under
unit-cost indexed access and arithmetic. The logical state includes
S heads, N links, N shared chain nodes and N + 1 suffix nodes, in
addition to the surrounding encoder. On long runs even pricing each
length only once per position can be quadratic in the block length.

Capping the search changes the graph. `graph_bound` then compares only
with a source whose tokens remain in that graph. Given its minimum
numerator P, a certified lower bound on the **explicit** block size is
3 + min(plain payload, ceiling((P + 625)/200)). The same-graph
precondition is essential. A repeat-coded choice may beat this number.
Do not prune repeat alternatives using this lower bound.

## Experiments

[All 165 observations](Data/ZstdPrices.csv) compare five plans and
three block widths per Canterbury member. The greedy candidates allow
the whole block length. The dynamic programs use maximum length 258,
depth 16 and S = min(65536, block width). The `portfolio` compares
repeat-optimized proposals from these two searches. The `graph_floor`
column is the sum of the explicit lower bounds in the limited dynamic
program's graph plus six. It is attached to each row for comparison.
It does not constrain other graphs.

The six minimized coordinates are frame bytes, parser work, repeat
pricing work, direct waves at width 16, input granularity and logical
reservation. Each index charges S + 6N to build. Add visits and
comparisons. Dynamic programming also charges one literal per
position plus the actual copy prices. Repeat work uses the
[masked slot model](ForcedOffsets.md). Cells follow the
[group study](ZstdGroups.md), with the extra N + 1 suffix nodes for
dynamic programming. The portfolio reserves and charges both trials.
Its local savings compare offers from the same incoming state. The
measurement code shares immutable input metadata and meters searches
separately. All size totals were cross-checked against independent
runs of the respective frame encoders.

At 128 KiB, the priced greedy, priced dynamic and portfolio frames total
1,022,977, 944,223 and 944,021 bytes respectively. On alice29.txt the
first two use 78,905 and 71,021 bytes. Parser work rises from 1,873,693
to 7,085,616 and modeled decoder rounds rise from 29,961 to 32,705.
On kennedy.xls the portfolio buys 202 bytes at a further cost in search
and reservation. Only five of the 33 portfolio entries survive the
within-file frontier filter. These are measured Lean outputs and
abstract charges. They are insufficient to predict CPU throughput.

All 99 new bounded-search streams passed the Lean and Zstandard CLI
decoders. The unrestricted search with 4 KiB blocks passed the same
checks on all 11 full members and their 2,048-byte prefixes. Combined
unrestricted, repeat-optimized size on full members was 1,161,200 bytes.

[Binary oracle sweep](Data/PriceOracle.csv) covers all 131,071 words
through length 16, enumerating 20,404,941 parses. The unrestricted
price minimum is checked against every path. The selected parse
minimizes the serialized compressed trial on 128,057 words. With plain
fallback, only 268 words miss the explicit wire optimum. All misses
cost one byte. There are 14 at length 15 and 254 at length 16. The
posterior lower bound alone certifies 43,707 selected blocks. These
are Lean experiments across a finite domain, separate from the
universal inequality.

### Negative results

[Two kernel-checked witnesses](../RCompress/Experiments/PriceLoss.lean)
show different limitations. A structured 18-byte input has a lower
score of 2,594 versus 2,619 for greedy but uses 21 block bytes against greedy's 20. A binary 15-byte input has two legal equal-price parses at 1,992
units. Changing the last two lengths from (3,4) to (4,3) reduces the
serialized payload from 15 to 14. An exact solution should account
for the missing final update and the entropy state at the next row.

## Reproduce

Prepare the [corpus](Corpus.md) and earlier [frame comparison](ZstdGroups.md)
files. The exhaustive run through 16 has substantially more work than
the small CI cases. `PriceStudy` prints one row per length.

```bash
set -euo pipefail
lake build
lake test
lake exe PriceStudy --search
lake exe PriceStudy --inspect 000011110001100
.lake/build/bin/PriceStudy 16 > .research-cache/optimum16.csv
cmp .research-cache/optimum16.csv Research/Data/PriceOracle.csv
.lake/build/bin/ZstdStudy .research-cache/corpus/*.bin > .research-cache/zstudy.csv
cmp .research-cache/zstudy.csv Research/Data/ZstdPrices.csv
v="$PWD/.lake/build/bin/Vectors"
cd .research-cache/corpus
tail -n +2 ../zstudy.csv | while IFS=, read -r f n b mode bytes rest; do
  wire="$f.estimate-$mode-$b-16.zst"
  timeout 120 "$v" zstd-code "$mode" "$b" 16 < "$f" > "$wire"
  test "$(wc -c < "$wire")" -eq "$bytes"
  "$v" unzstd 1100000 < "$wire" | cmp - "$f"
  zstd -qdc < "$wire" | cmp - "$f"
done
for f in *.bin *.head; do
  wire="$f.estimate-dp-all-4096-131071.zst"
  timeout 180 "$v" zstd-code dp-all 4096 131071 < "$f" > "$wire"
  "$v" unzstd 1100000 < "$wire" | cmp - "$f"
  zstd -qdc < "$wire" | cmp - "$f"
done
```
