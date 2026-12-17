# Split-source replay with a circular history

## Contract

The [reference semantics](Replay.md) relate each token to the entire
logical history. This study separates the bytes retained from earlier
calls from the output owned by the current call. It covers token
packets. Compressed input framing is a separate layer.

[Ring](../RCompress/Core/Ring.lean) stores W byte slots, a bounded next
write position and occupancy. With cursor c, distance d maps to c−d
when d ≤ c and c+W−d otherwise. There is no running total in the ring.
Each write puts the newest byte at distance one and moves each surviving
older byte from distance d to d+1. If the capacity is zero no copy is
admissible. Initialization accepts an arbitrary preset, retaining only
its final W bytes.

[Commit](../RCompress/Core/RingCommit.lean) writes a short packet
through the circular cursor. A packet of length at least W replaces
the whole array with its last W bytes and resets the cursor to zero.
The two resulting physical layouts may differ. Their chronological
histories equal the suffix of the same logical byte stream. This
optimization assumes the caller retains the whole current packet
until commit.

## One source switch per copy

Let m be the number of output bytes already in the packet. For a
legal copy of length n at distance d, byte i of the copy reads the
old ring exactly when m+i < d. Consequently

```text
r = min(n, max(0, d−m))
ring reads = r
local output reads = n−r
```

Perform r reads at distances d−m through d−m−r+1 in the unchanged
ring. Then perform a normal overlapping distance-d copy from the
growing output. Once the output is long enough the ring is never
needed again for this token. No per-byte ring/output choice is
required. Bounds and distance availability are checked before
entering either loop. The [address proof](../RCompress/Core/Tape.lean)
and [split equivalence](../RCompress/Algorithms/TapeCopy.lean) relate
both loops to scalar replay.

[Three engines](../RCompress/Algorithms/TapeEngine.lean) satisfy the
same contract. The serial implementation chooses a source per byte.
The split implementation moves that choice to the copy boundary.
For the abstract SIMD implementation, lane i instead reads distance
d−(i mod d) from the virtual history as it stood before the copy.
Vector width zero selects scalar-sized waves. The existing periodic
copy theorem proves equivalence even when d is less than the width.
This version may repeatedly read the same ring bytes. The two-loop
read counts do not apply to the periodic gather.

## Packet semantics

[TapeStream](../RCompress/Pipeline/TapeStream.lean) preserves the
output, residual credit, invalid-token and output-limit results of
the original list-history evaluator. Output credit takes precedence
on simultaneous failure. A successful call leaves the ring unchanged
until release. [Packets](../RCompress/Pipeline/Packets.lean) proves
that every sequence of packets, including empty packets and switches
among engines, has the same observable result as the corresponding
flat token stream. A caller that already published earlier chunks
must treat them as provisional if a later error matters.

The [batch planner](../RCompress/Pipeline/BatchReplay.lean) greedily
packs complete tokens up to a byte cap. It preserves their sequence
at any cap. For a cap of at least max(1,maximum match length), each
packet is nonempty and produces at most the cap. Below this threshold
an oversized single token is not split. Use 258 or more for DEFLATE.
The single-call retained state has W logical byte entries plus bounded
cursor and occupancy and a residual credit counter. The current
packet requires its own output storage. The test helper that
aggregates every emitted packet and the list of input tokens are
outside the retained-state bound.

## Modeled traffic

For a packet of M bytes, commit writes min(W,M) history bytes. A
ring read and a local output read are different coordinates. They
both cost a source access. Combining two neighboring packets can
only decrease or preserve ring reads and history writes, by
[monotonicity and subadditivity](../RCompress/Cost/TapeTraffic.lean).
[PacketBill](../RCompress/Cost/PacketBill.lean) verifies the linear
meter against the recursive definitions. The unrestricted whole
packet minimizes the unweighted ring traffic, at the expense of
delaying release and keeping the entire output live. Two increasing
greedy caps need not generate nested boundaries, so the merge theorem
alone does not imply monotonicity of that particular series.

The [Canterbury experiment](Data/Ring.csv) fixes a depth-16 trained
DEFLATE path with one strict step per file. All copy lengths sum to
2,616,017 bytes. The table sums event counts over the eleven files.

| Output cap | Packets | Ring reads | Local reads | Ring writes | Copies using both sources |
|---:|---:|---:|---:|---:|---:|
| 258 | 11,448 | 1,573,828 | 1,042,189 | 2,810,784 | 2,179 |
| 1,024 | 2,816 | 1,231,863 | 1,384,154 | 2,810,784 | 771 |
| 4,096 | 695 | 871,001 | 1,745,016 | 2,810,784 | 236 |
| 16,384 | 178 | 451,473 | 2,164,544 | 2,810,784 | 71 |
| 32,768 | 92 | 257,866 | 2,358,151 | 2,810,784 | 35 |
| 65,536 | 49 | 123,231 | 2,492,786 | 1,496,872 | 17 |
| 131,072 | 28 | 54,678 | 2,561,339 | 818,388 | 12 |

Moving reads between buffers need not improve throughput. For the
[repeated-halves input](Data/RingSynthetic.csv), caps 1,024 through
32,768 all still need 32,766 ring reads. A 65,536-byte cap eliminates
these and halves the writes. The artificial input is two identical
32 KiB halves. The benefit on a file with a different distance
distribution can be much smaller.

Every member has a frontier in peak packet bytes, bytes before first
release, ring reads, ring writes and number of packets. Local reads
are complementary to ring reads on the fixed path and are reported
separately. The first packet size measures output accumulation,
not elapsed time or compressed-input delay. Crossings count copies
that use both loops. Charges exclude ring initialization, management
of the caller's buffers, wrapper checksums, allocation and cache
behavior.

## Reproduction and handoff

Use [the public corpus protocol](Corpus.md) and run

```bash
set -euo pipefail
export LC_ALL=C
lake build
lake test
lake exe ReplayStudy | cmp - Research/Data/RingSynthetic.csv
lake exe ReplayStudy .research-cache/corpus/*.bin | cmp - Research/Data/Ring.csv
```

[ReplayStudy](../ReplayStudy.lean) checks the split engine at 258,
4,096, 65,536 and a whole-input cap. At 4,096 it also checks the
serial and 16-lane versions. All returned bytes, final credit and
chronological history were checked. [Tests](../Checks/Rings.lean)
compare 31,104 mixed-engine packet splits with the reference, and
exercise window zero, ring replacement, preset wraparound, maximum
distance and out-of-budget requests.

For a future implementation, keep the old ring logically immutable
until packet release. If the caller reuses output storage, commit
before releasing ownership. The switch equation depends on the
current packet's actual produced byte count, including earlier tokens.
Avoid unsigned underflow in d−m. Check distance validity against the
logical history and configured window before either subcopy. If a
copy can be interrupted, carry the residual distance and length
through that interruption. It is unsafe to restart it against the
pre-interruption history.

## Array ownership during a point update

[Ring.put](../RCompress/Core/Ring.lean) computes the array size,
successor cursor and next occupancy before updating the cell.
`Ring.put_equation` proves equality by reduction with the original
simultaneous structure expression for every state and input, including
zero capacity. The updated array and both scalar fields are unchanged.

This order matters for the executable Lean prototype. In the generated
output on the pinned Linux toolchain the original function retained
the old array across its element update because a later expression
still requested its size. This can turn an otherwise unshared update
into a copy. In the reordered version the last size read is before
the update and the extra reference on that path disappears. Inspect
the local build after a clean compilation.

```sh
lake build RCompress.Core.Ring
grep -A 105 'Ring_put(lean_object\* v_' .lake/build/ir/RCompress/Core/Ring.c
```

The file in this diagnostic is a disposable compiler product. No
generated implementation is tracked. Inspect the location of the last
array size access and any retained array reference across the update.
Generated names, optimizer decisions and runtime ownership are specific
to the build. Independently shared inputs can still require copying.
The proof gives semantic equality. It does not promise allocation
behavior, physical write counts or throughput on another implementation.
