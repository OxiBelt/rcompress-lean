# Handoff · Earliest legal output cuts

Given an ordinary Brotli stream and a requested prefix of its
uncompressed data, how early can the first compressed chunk end?
The first chunk declares the requested output count. The next uses
[keep decoder](https://www.rfc-editor.org/rfc/rfc9841.html#section-8.2)
for the remaining output. The objective is the minimum number of
**payload octets** needed before that prefix is available. The
[container semantics](ContainerExecution.md) specify output
backpressure and continue across partial instructions.

## Why a threshold exists

`Brotli.Resume.Cursor.Offered.extends` proves monotonicity of the
offered **bytes**, including a raw block or an insertion that is still
incomplete. If a step commits, the earlier observation is a prefix
of the committed history. If no step commits, all previously parsed
literal prefixes remain valid when more bytes arrive. The proof
accounts for alignment. `available_mono` follows. This argument does
not assume the whole message is valid. Validity is separately required
to claim the final output.

## Checkpoint search

For positive targets, the possible answers on n payload bytes are
1 through n and a sentinel n+1. The empty target has answer zero.
Keep a cursor and a view of the candidate interval. On the empty
interval return sentinel 1. Otherwise let m = ⌈n/2⌉ and trial-feed
the first m bytes.

* On a hit, keep the old cursor and search just the first m−1 bytes.
  If that search misses, its sentinel is already m.
* On a miss, retain the new cursor, discard those m bytes from the
  search view and add m to the recursive answer on the remaining
  n−m bytes.

There is no preliminary whole-input feasibility probe.
`Cuts.Machine.search_exact` identifies every successful prefix by an
inequality against the result. `linear_eq` proves equality with an
independent ascending first-success search. The machine abstraction
requires only concatenation equivalence and persistence of the
observation. It can be used with other resumable decoders satisfying
these properties.

For the actual stream, `cut_iff` includes cut zero. `cut_exists`
uses whole-word validity and sufficient credit. `Channel.split`
constructs two legal deliveries and proves exact agreement on their
two outputs. `Container.Two.exact_threshold` proves that successful
extraction of the intended resource is equivalent to a cut at or after
the computed index. `required` uses the exact-credit replay theorem,
so overprovisioning the extractor cannot make a premature cut work.
`Two.roundtrip` proves the synthesized writer for all valid ordinary
streams with representable sizes under the stated conservative bounds.

## Complexity and trade-offs

Each child has at most floor(n/2) candidates. `probes` proves that
n < 2ᵏ suffices for at most k tests. A deterministic yes/no tree that
must distinguish every possible threshold requires at least n+1 leaf
answers. `Tree.lower` and `optimal` prove the minimax bound. It is
specific to a Boolean observation interface and an unknown threshold.
A format-specific predictor with more information can do better on
a restricted workload.

The delivery bound is stronger than the test bound alone. If child
cost is at most its length, the hit branch costs at most m+(m−1)
and the miss branch m+(n−m). Both are at most n. `traffic` charges
all deliveries, including bytes tried again after a hit. An unavailable
positive target uses exactly n bytes by `missing`. `restart_lower`
shows the checkpoint charge is no greater than refeeding every query
from the start. On a large input with a very early threshold a
one-byte scan can still deliver less data. No policy is a universal
winner for setup, latency, memory and total bytes.

The count excludes traversing a list to locate a midpoint, reparsing
buffered productions, retained history, the cost of preserving or
copying a prior cursor, and validating the input. A practical encoder
should search a byte span with explicit start and length. Retain
the current checkpoint and a trial copy, and commit the latter only
on a miss. An implementation using mutable tables needs rollback
or immutable sharing. The threshold is an offline planning result.
Its proof does not claim a reduction in CPU latency.

## Reproduction

`lake test` enumerates every possible positive threshold and the
missing sentinel for lengths 0–128. All 8,385 cases matched the linear
oracle and attained the predicted worst depth for each input size.
The sum of delivered bytes was 705,121 against 2,380,128 with restart.
The following are separate real-grammar workloads. Every admissible
target through the whole uncompressed length was checked. Each emitted
container round-tripped. Moving any nonzero selected cut back by one
octet was rejected, including with surplus credit.

| Workload | Targets | Probes | Checkpoint bytes | Restart bytes |
|---|---:|---:|---:|---:|
| Stored ascending bytes | 73 | 456 | 5,346 | 17,620 |
| Five literal bits | 6 | 18 | 53 | 158 |
| Mixed hello example | 19 | 85 | 283 | 1,090 |
| Tiled byte run | 199 | 792 | 1,782 | 5,742 |

Use the 44 complete [Brotli corpus vectors](Corpus.md#brotli).
The CLI checks the given whole length before invoking the writer.
All round-tripped with the first chunk targeting half the output.

```bash
set -euo pipefail
v=../../.lake/build/bin/Vectors
for f in *.bin.{0,4,6,11}.br; do
  src=${f%.*.*}
  n=$(wc -c < "$src")
  timeout 120 "$v" box-cut "$((n/2))" "$n" < "$f" |
    timeout 120 "$v" unbox "$n" | cmp - "$src"
done
```
