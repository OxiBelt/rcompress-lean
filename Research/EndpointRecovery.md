# Reconstructing checksum states from two endpoints

The [probe lower bound](PrefixProbes.md) concerns a particular
distance and length. Shorter periods permit a different plan.
Suppose the copy starts after h ++ x with d = |x|. For an
interior remainder 0 < r < d, read p = C(h), s = C(h ++ x).
Can these two states determine y = C(h ++ x.take r)?
Here C is the running state, before CRC complement.

**Results.** For reflected CRC-32 the largest width guaranteeing
recovery for every such query is 4. For Adler-32 it is 2.
This reduces three prefix reads to two. If r = 0, the residual
state already equals p for every distance. No recovery work
is required in that case.

## Reflected CRC

The low bit lost in a reflected polynomial step is observable
as the high bit of the result. Remove the corresponding
feedback, shift the remainder left and restore that low bit.
`feedback`, `back`, `forwards` and `rewind` certify both directions.
Let T be the forward shift by eight bit steps and U the inverse.

For d ≤ 4, assemble the period as a little-endian word X.
No part lies above bit 31. Consuming x from p gives
s = T^d(p XOR X) by `packedEq`. Thus

    X = p XOR U^d(s)
    y = T^r(p XOR low(8r, X)).

`lowAssembled` proves that taking the low bits selects the
requested prefix. `recover` proves the update. This is a
local computation on the state, with no output buffer.

### Serial byte tables

For a word x, U(x) is the XOR of x shifted left eight and
the inverse image of its top byte placed in bits 24…31.
`discard` isolates that byte by pushing all the lower bytes
forward. `reverse_eq` proves a 256-entry inverse lookup
implements U. Apply d inverse and r ordinary byte updates
to the appropriate words. This costs d+r = 3…7 dependent
lookups on eligible copies, in addition to the final
[coefficient application](CRCCopy.md). It uses one new
1024-byte table when the forward byte table already exists.
The lower-space bit-step formula remains available.

### Independent byte lanes

Set S(r,v) = T^r(low(8r,v)). Using linearity and the
separation of low and high bits gives

    y = (p shifted right by 8r) XOR S(r, U^d(s)).

Expand U one byte at a time. For i from 0 through d−1,
read byte 3−(d−1−i) of s, numbering from the low end.
For that byte z look up

    S(r, U^(i+1)(z shifted left by 24)).

XOR the d results and the shifted p. The remaining term
from the expansion is S(r, s shifted left by 8d), which
vanishes because r ≤ d. `Project.project`, `decomposition`,
`drops` and `separated` establish these steps.
The lookup inputs depend only on s and the public indices.
`four` gives the balanced two-level reduction at d = 4.
`Project.applies` proves the table-backed form implements
the same interface. All d probes can issue independently
in the abstract schedule. The Lean evaluator does not
assume parallel execution by the host.

This bank has 3 residual lengths, 4 lanes and 256 entries
per lane, or 12288 logical bytes. It can replace the serial
inverse table. Compute the proper extraction index at the
actual d. Using the four-byte offsets without accounting
for a shorter d can select the wrong bytes.

## Adler-32

The only interior case at width two is d = 2, r = 1.
Starting at p, the second component accumulates the
first component after each of the two bytes. Thus

    y.A = (s.B − p.B − s.A) mod 65521
    y.B = (p.B + y.A) mod 65521.

`Adler.inner_eq` proves this directly. The executable uses
guarded differences of reduced values. It needs no lookup
table. As with CRC, processing the full copy still requires
the [copy update](AdlerCopy.md).

## Limits and the common interface

`LZ.Restore.Valid` requires correct interior recovery for
every period through the claimed width. `crcWidth` uses
the five zero bytes and 01 96 30 07 77. These have equal
final CRC states and unequal states after the first byte.
`adlerWidth` uses 0 2 0 and 1 0 1. Thus no function of the
two endpoint states and the indices can extend the uniform
promise to the next width. The tests do not rule out
a special rule for an individual longer period or a
different pair of positions.

`Query.needs` removes duplicate reads at r = 0 and omits
the residual address for eligible periods. `Query.evaluate`
executes the matching policy. `Preserves.fewer` proves
equality to the intended prefix state for literals and
arbitrary positive cuts of a valid copy. `Step.ordered`
rules out duplicate addresses, and `Step.address` bounds
them by the prior history window. The plain `noRestore`
profile skips only duplicate addresses. Every candidate
shares that optimization.

## A frontier for each workload

Assume all earlier prefix states are available. Model one
optional recovery as saving one state probe at its own
positive work cost. Add these costs across tokens. For
a given k, the minimum total cost of saving k probes is the
sum of the k smallest eligible costs, including multiplicity.
`Probes.minimum` proves the lower bound for any selection,
using a permutation of the costs and induction on sublists.
`feasible` maps an optimal prefix of the sorted costs back
to the original order. `efficient` proves that every such
point is nondominated. Positivity makes the cost increase
strictly. For a working implementation accumulate weights
in a bounded histogram and take low-cost bins first. The
sorting routine supplies the specification.

The CSV files encode the entire curves in segments. Start
at baseline_reads with zero recovery cost. For serial CRC
append crc3 steps of cost 3, then crc4 steps of cost 4,
and so on through crc7. For independent CRC use parallel2
through parallel4. For Adler append adler1 steps at unit
cost, one arithmetic recovery each. Every step lowers prefix
reads by one. Table setup, retained bytes and dependency depth
are different across schedules. Keep them as separate axes.
The independent selection proof assumes no sharing of
computation between queries. If choosing a position creates
further queries, re-evaluate the dependencies.

## Measurements

The [Canterbury rows](Data/EndpointCorpus.csv) use the
[public corpus protocol](Corpus.md) and a Lean greedy parse
with 65536 slots and depth 16. Both implementations of CRC
use the packed coefficient schedule with bidirectional cap 4.
Every token's result agreed with bytewise prefix tables.

| Quantity | Across 11 files |
|---|---:|
| Bytes | 2810784 |
| Tokens | 452790 |
| Copies | 322877 |
| Copies with r = 0 | 2335 |
| Baseline state probes | 1096209 |
| CRC probes after every eligible recovery | 1095824 |
| Adler probes after every eligible recovery | 1096151 |
| Serial CRC recovery lookups | 2439 |
| Independent CRC recovery lookups | 1416 |

The small observed saving, 385 CRC reads and 58 Adler reads,
is a negative result for broad use on this parse family.
Among the CRC cases, 290 occur in kennedy.xls alone.
The [synthetic four-byte period](Data/EndpointSynthetic.csv)
instead drops from 52 to 36 reads in 20 tokens. Neither
outcome predicts machine throughput. A dense archive of
all prefix states would itself need additional memory.
These comparisons deliberately isolate the recovery choice.

The separate oracle checked 396288 interior or complete cuts
by growing a byte buffer, 65536 byte inversions and 19531
cost lists against exhaustive subset minimization. From the
repository root after preparing the corpus, run

```bash
set -euo pipefail
lake build EndpointStudy
lake exe EndpointStudy --oracle | grep '396288 interior cuts, 65536 byte inverses, 19531 selection problems'
lake exe EndpointStudy | cmp - Research/Data/EndpointSynthetic.csv
.lake/build/bin/EndpointStudy .research-cache/corpus/*.bin | cmp - Research/Data/EndpointCorpus.csv
```

## Handoff

Test for a zero remainder first. Keep the direct read as an
option, especially when history state is already close to the
consumer. On the short path use the verified width and bind
the table layout to the actual residual. The 256-entry inverse
and the 3072-entry lane bank have different indexing rules.
Account for preparing them. A compact implementation can
generate the lane values at setup using the scalar inverse.
A processor evaluating only selected prefix states should
price a read by its transitive cost, which this local model
does not capture.
