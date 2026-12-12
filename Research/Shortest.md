# Handoff · Exact suffix pricing over indexed LZ matches

The [indexed matcher](IndexedMatches.md) builds sound edges even
under hash collisions. The depth parameter limits which sources
are proposed. This study replaces greedy length choice by a shortest
path and then reduces candidate pricing exactly.

## Certificate and construction

Fix a byte array A, inclusive of any preset history. For a live
position i choose a byte literal or a legal copy e. With t(e) its
emitted length and p(e) a nonnegative additive price, set

```text
V[N] = 0
V[i] = min { p(e) + V[i + t(e)] : e allowed at i }.
```

All token lengths are positive and stay within the input, so descending
positions are a topological order. A `LZ.Bellman.Certificate` specifies
one local witness per row and a lower bound against every alternative.
It has no reference to how the minimum is computed. `Certificate.lower`
sums the inequalities down any candidate path. `price` proves equality
for the path obtained by following the chosen edges. Hence `optimal`
does not need to enumerate complete parses.

Initialize N+1 entries and keep the terminal entry at zero. Build
from N−1 down to zero. At each row read suffix prices, release that
read view, then store the chosen token and score. `Certificate.extend`
relies only on the already verified suffix. `certified` proves the
completed table and its exact size. Follow the winning edges starting
at the preset history length. The reference builds rows in the
dictionary prefix too, even though traceback skips them. Future
implementations can end the backwards pass at the requested start.

`Solver.optimal` is a local obligation for **every** suffix-price
function. `exhaustive` expands the bounded index's full edge menu
and selects a minimum. `agree` proves agreement in objective value
for any two such solvers. There may be different optimal tokens.

## Disjoint length intervals

Assume the price is nondecreasing in distance for a fixed length.
Scan earlier positions nearest first and initialize a running maximum
to max(1,minimum length)−1. A source of match length L above the
current maximum M contributes only lengths M+1 through L. Then set
M to L. A source reaching only M cannot improve any price because a
nearer distance already covers each of its legal lengths. Suffixes
depend on emitted length, not source identity.

`Span.trim_sound` and `trim_cover` prove soundness and coverage up to
dominance. `Graph.rising_eq` fuses match discovery with the reduction.
It applies the [strict-improvement test](IndexedMatches.md#test-the-first-byte-past-the-incumbent)
at M, stops at the match cap and drops the expired suffix of a
descending chain. `one_per_length` bounds the total number of copy
lengths priced at that position by max(0,U−max(1,minLength)+1).
Here U is the match cap after accounting for end-of-input. The
DEFLATE maximum is 256. There is also one literal option.

For a price which separates into distance and length terms, compute
the former once per interval. Scan suffix costs and form a token only
on strict improvement. `scan_eq` and `fold_eq` establish exact
refinement of the expanded candidate fold. `local_of_options`
reintroduces the dominated alternatives in the certificate.
`Bellman.intervals` packages the complete row proof.

## DEFLATE specialization

Fixed lengths have a 259-entry price array. Fixed distances cost
5 + max(0, floor(log₂(d−1))−1) bits, with the zero case handled as in
the [bounded writer](BoundedWriter.md). `Shortest.separate` proves
agreement with the original formula. The block price includes ten
additional bits for the header and end code. Final wire size uses
ceiling division by eight.

* `best_bits` proves optimality over the chosen index depth.
  `beats_greedy` and `no_worse` compare against greedy on that graph.
* `more_depth` and `monotone_depth` prove nonincreasing minimum bits
  and bytes as depth grows at fixed hash layout. The
  [greedy regression](IndexedMatches.md#a-nonmonotonic-greedy-result)
  is impossible for this objective.
* `optimum_eq` equates the result with the independently enumerated
  all-path oracle at depth at least 32,768. `optimal_bytes` compares
  against **every** word of the single fixed-block grammar, including
  alternate unused bits.
* `fast_roundtrip` connects the packed form to the complete inflater.
  This is an optimality claim for one fixed block. Multiple block
  types, dynamic trees, changing entropy models, repeat-offset state
  and simultaneous latency objectives require additional state or a
  separate dominance argument.

## Cost and limits

There are N+1 suffix records and N hash-chain links plus the bucket
heads. A path has at most N tokens. The exhaustive solver may visit
D sources and materialize up to DU copied edges per position at
depth D. The interval solver prices at most U distinct lengths and
need not materialize their individual edges. Its discovery scan
can still make up to D comparisons of whole prefixes per position.
The greedy path's amortized comparison theorem does not transfer
to an algorithm which visits every position. A highly repetitive
bucket remains a serious stress case.

`unit_bound` checks that any valid fixed token costs at most nine
bits per output byte, handling a three-byte copy separately.
`candidate_bound` extends this to every candidate score at every
certified suffix. `narrow` proves that up to 477,218,588 remaining
bytes suffice for a 32-bit unsigned **payload** score. Check the
header and rounding additions separately. The proof does not
license the same bound for other prices.

## Evidence

`lake test` checks 2,047 binary inputs against the original oracle.
At 17 slots and full depth there were 142 bit improvements and
52 byte improvements over greedy. It also compares both solvers on
a single-bucket index at five depths, and tests presets and the
11-byte regression. Each 2,048-byte Canterbury prefix passed both
row solvers at 65,536 slots and depth 16 with equal lengths.

[Paired full-file results](Data/Parses.csv) keep each input separate.
The 44 rows use four depths. For alice29.txt at depth 16, wire size
falls from 71,096 to 64,956 bytes but modeled 16-lane rounds rise
from 29,876 to 32,270. On kennedy.xls those same coordinates fall
from 326,615 to 262,223 and from 163,778 to 163,010. A bit minimum
is not necessarily a decoder-work minimum. No native speedup is inferred.

Follow the [corpus protocol](Corpus.md), then run from the repository
root to reproduce the paired reports.

```bash
lake build
.lake/build/bin/ParseStudy .research-cache/corpus/*.bin > .research-cache/parses.csv
cmp .research-cache/parses.csv Research/Data/Parses.csv
```

For interoperability, prepare the [gzip wrappers](BoundedWriter.md)
for the same original bytes. Replace only the body and retain the
verified header and trailer. Run in the corpus directory.

```bash
set -euo pipefail
v=../../.lake/build/bin/Vectors
for f in *.head; do
  for cmd in dp-reference dp-fixed; do
    "$v" "$cmd" 16 < "$f" > "$f.$cmd.raw"
    "$v" inflate 2048 < "$f.$cmd.raw" | cmp - "$f"
  done
  test "$(wc -c < "$f.dp-reference.raw")" = "$(wc -c < "$f.dp-fixed.raw")"
done
for d in 16 32768; do
  for f in *.bin; do
    if timeout 120 "$v" dp-fixed "$d" < "$f" > "$f.dp$d.raw"; then
      "$v" inflate 1100000 < "$f.dp$d.raw" | cmp - "$f"
      { head -c 10 "$f.index.gz"; cat "$f.dp$d.raw"; tail -c 8 "$f.index.gz"; } |
        gzip -dc | cmp - "$f"
    else
      echo "$f depth $d failed or reached the cap"
    fi
  done
done
```

All 11 depth-16 files and ten full-depth files passed both decoders.
The initial full-depth ptt5 attempt reached the 120-second limit.
That is a qualification failure for this search implementation.
A full-depth optimization must preserve the entire legal graph up to
the stated dominance, not silently reduce the depth.

### Longer retry

At the [adaptive-index milestone](AdaptiveIndex.md) a full-depth
ptt5 retry with a 600-second cap produced 61,245 bytes and passed both
decoders. The original 120-second failure remains part of the record.
Both new full-depth solvers then produced the same stream within the
original cap. These are completion checks under a resource limit.
