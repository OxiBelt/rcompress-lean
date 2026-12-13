# Earlier cuts first with one saved prefix state

The [direct schedule](ChecksumHazards.md) writes cuts from
largest to smallest within a copy. Its first write can destroy
the prefix at the start of the copy source. Deferring all
writes prevents this interference, at the cost of retaining
the new results until commit. The following schedule avoids
the temporary **checksum** array by changing the order and
holding one input across the token.

## Schedule

For a token beginning after B bytes, compute its required
cuts as in the [backward compiler](ChecksumDemand.md).
Reverse the descending list before execution. For a copy at
distance d, save C(B−d) in a temporary. For a literal save
C(B). Visit the requested cuts in increasing order. Serve
reads at the saved address directly. Serve other addresses
from the ring and commit each answer immediately.

`descending` proves the order of the set extraction and
`ascending` the reversed order. `Bank.consume` reads the shared
source once for a nonempty group. No literal or copy refers
to another token in that group. Each job still uses the
original copy distance and requested interior count.

## Why the residual is safe

Assume maximum match length L and window W satisfy 2L ≤ W+1.
Let the earlier write be at B+i. A later query needs the
prefix state at B+j with 0 < i < j ≤ L. The precomputed
source-start state is safe even if its cell has been reused.
The remaining inputs are at B and, for a nonzero residual,
at B−d+(j mod d).

* B is separated from the write by i ≤ W.
* If j < d, separation from the residual is d+i−j < d ≤ W.
* If d ≤ j, separation is at most d+i ≤ 2L−1 ≤ W.

All these inputs precede the write. A ring with W+1 cells
therefore keeps them distinct from it. The proof
`safeEarlier` uses the token's actual distance and length
bounds. `Bank.untouched` lifts it to an intermediate store.
`Bank.forward` preserves both future inputs and computed
states throughout an increasing sequence. `Bank.prepared`
discharges the shared group contract and `forward_eq` proves
equality to the [validated interpreter](ChecksumExecution.md),
including failure. When the length condition is false, the
executable chooses deferred commits. The condition is
sufficient. Its negation is not a proof of interference.

For DEFLATE, 516 ≤ 32769. The ascending executor uses
32769 ring states and one saved checksum state. Compare the
33027-cell immediate descending ring and the 32769-cell
staged ring plus up to 258 temporary results. These are
logical data counts. The verified compiler also stores token
metadata, positions and group lists. Reversing lists in the
prototype adds linear work and temporary metadata. A port can
emit the jobs in the required order while building each group.

## Read count

For a final checksum every token produces a nonempty group.
`active` derives this from the mandatory token endpoint.
Each job has one reference to the saved address in its list
of distinct inputs. Charge one ring read for that address per
group and one for every other input per job.
`accounting`, `visits` and `saved` establish the exact identity

    ascending reads + number of jobs
      = baseline reads + number of tokens.

Each extra cut of an existing token saves one ring read.
The formula excludes initialization, final extraction,
coefficient tables and accesses to the saved scalar.
It does not predict instruction count. In particular an
implementation that already reuses the common source has a
different baseline.

## Evidence

The [Canterbury rows](Data/AscendCorpus.csv) use the same
11 files and greedy parses as the [original demand profiles](ChecksumDemand.md).
The combined checksum pass uses recovery width 2. All
three widths were separately replayed for address accounting.
The largest observed group has 95 positions.

| Recovery width | Jobs | Direct reads | Ascending reads | Saved reads |
|---:|---:|---:|---:|---:|
| 0 | 1203507 | 3344354 | 2593637 | 750717 |
| 2 | 1203506 | 3344252 | 2593536 | 750716 |
| 4 | 1202982 | 3342138 | 2591946 | 750192 |

The [synthetic cases](Data/AscendSynthetic.csv) include a
516-token sequence of distance 259 and length 258.
All 99975 jobs still execute. Its input count drops from
299925 to 200466. At distance 258 and the same length each
token has just one job and neither schedule saves reads.
The small-window grid includes 511 ascending cases and
849 fallback cases. Ten full windows cover short periods,
the shifted period and distances near the wrap boundary.
The stress runner compares both methods with an expanding
array and the individual checksum folds.

```bash
set -euo pipefail
lake build AscendStudy
lake exe AscendStudy --stress | grep '511 ascending cases, 849 fallback cases, 10 full windows'
lake exe AscendStudy | cmp - Research/Data/AscendSynthetic.csv
.lake/build/bin/AscendStudy .research-cache/corpus/*.bin | cmp - Research/Data/AscendCorpus.csv
```

## Handoff

Retain the saved checksum by value, never as a pointer to a
reusable cell. Preserve token order, reverse the cuts **only
within a token**, and do the range check before entering this
path. For a fresh query stream, include the price of the
backward pass and metadata. For a reused script, cache its
order together with its window, cap and token sequence.
Compare the resulting memory access pattern to ordinary
regeneration and a running checksum before selecting it for
a native workload.
