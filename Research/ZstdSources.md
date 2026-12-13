# Three sources for rolling Zstandard replay

## Scope

This refines sequence and block execution, with a separate dictionary,
a growing ring and the current output array. The decoder in
[RingDecode](../RCompress/Formats/Zstd/RingDecode.lean) still parses
the complete frame series before replay. Its theorem `decode_eq` is
equality to the original [Zstandard decoder](ZstdDecoder.md) for every
input, policy and output limit, covering rejection as well as success.
See [RFC 8878 §3.1.1.4](https://www.rfc-editor.org/rfc/rfc8878#section-3.1.1.4)
and [dictionary format](https://www.rfc-editor.org/rfc/rfc8878#section-5).

## Exact history at a fixed written position

Let `W` be the declared window and `n` the output position in the
frame. Keep the last `min(n,R)` bytes. In the inclusive interpretation
`R = W`. In the RFC-text interpretation `R = W` while a nonempty
dictionary is accessible through position `W`, and
`R = max(0,W-1)` otherwise. Position is an independent counter.
This removes the earlier need to remember a position beyond the
window using an extra byte.

[ZstdReach](../RCompress/Cost/ZstdReach.lean) proves suffix
sufficiency through arbitrary literal and match continuation.
[ZstdDistinguish](../RCompress/Cost/ZstdDistinguish.lean) proves
necessity. Equal-length histories are indistinguishable by every
sequence continuation exactly when their retained suffixes agree.
One three-byte match exposes a differing byte. At position `W`
under the RFC reading, direct distance `W` is invalid. Distance
`W+1` with dictionary data starts in the dictionary and exposes
the oldest output byte second. The theorem concerns the sequence
relation at fixed position and supplied dictionary. Wire offsets,
the remaining content length, frame limits or a known future parse
can restrict the available tests.

The implementation uses the initial ceiling throughout a frame.
For a nonempty dictionary and RFC mode this keeps at most one extra
byte after dictionary access expires. Rebuilding the ring to release
that one byte was not justified by this cost model.

## Copy schedule

At match entry let `old` be the frame bytes produced before this
block and `current` the output already in this block, including
the new literals. For distance `d` and length `k` set

```text
x = min(k, max(0, d-old-current))
z = min(k, max(0, d-current))
```

Read the first `x` bytes from the dictionary, the next `z-x` from
the ring and the remaining `k-z` from current output. The last
interval can overlap itself. There are at most two source switches.
Test distance, dictionary reach, literal availability and budget
before materialization. Do not reevaluate dictionary eligibility
inside an already admitted match.

[TapeFront](../RCompress/Algorithms/TapeFront.lean) proves that an
immutable dictionary slice and the rolling/local split equal
scalar replay. This includes a distance larger than ring capacity
when current output extends the accessible range.
[SplitReplay](../RCompress/Algorithms/SplitReplay.lean) threads
the repeat state with an invariant on actual accessible bytes.
[RingPart](../RCompress/Formats/Zstd/RingPart.lean) proves exact
equivalence for raw, RLE and compressed blocks. The frame driver
commits only between blocks. The final block's bytes never need a
new history write.

## Storage, bulk updates and work

[GrowingRing](../RCompress/Core/GrowingRing.lean) starts from an empty
array. Its length after each commit is exactly the smaller of the
ceiling and committed output length. Initial writes stay in source
order. On first overshoot gather the required suffix. If the new block
alone fills the window, discard the old ring. At capacity split a
cyclic update at the wrap point.
[RingPlace](../RCompress/Core/RingPlace.lean) and
[RingBulk](../RCompress/Core/RingBulk.lean) prove that at most two
contiguous destination updates reproduce the bytewise ring's
contents, cursor and occupancy.

[GrowthCost](../RCompress/Cost/GrowthCost.lean) prices a logical
in-place append or interval replacement by the bytes written.
If the block sizes committed are `n_i` and the ceiling is `w`,
the total is between `sum min(w,n_i)` and that sum plus
`max(0,w-2)`. The first overshoot is the only excess and chunks
`[w-1,2]` attain the upper bound for `w >= 2`. Directory objects,
reference counts, backing capacity, conversion of dictionary lists to
arrays, runtime copies and transient temporaries are excluded. The
decoder retains the supplied dictionary separately. Its at-block
history bound excludes both compressed and decompressed block storage.

## Evidence

The [source study](Data/ZstdSources.csv) uses four external levels
and the block-local Lean encoder with 4,096-byte cuts. For each
compressed block, the old prefix metric counts the dictionary plus
up to `W+1` preceding bytes put in the original indexed output
workspace. The ring metric counts the writes above. Neither counts
ordinary output writes. They compare two specific kinds of traffic.
They do not predict processor throughput.

* On `kennedy.xls` level 3 the prefix metric is 3,670,016 bytes
  versus 917,504 ring writes. Match reads used 258,052 old bytes
  and 687,028 current bytes.
* The 252-block Lean fixture for the same file builds 30,867,675
  prefix bytes versus 1,155,071 ring writes. All matches happen
  to be local. This suggests a future opportunity for a decoder with
  lookahead or a certified local-only input profile.
* The [dictionary vectors](Data/ZstdSourceDict.csv) read 178 and
  2,302 bytes from the formatted and raw dictionary respectively.
  Each frame has a single block and no ring commits.

Checks include 18,504 source trials, 612 three-way crossings, 1,791
retained-byte probes and 53,280 complete bulk-versus-bytewise ring
states. External inputs covered eleven files at levels 1, 3, 9 and 19.
Lean-generated inputs were checked under both window profiles. Both
raw and formatted external dictionary fixtures matched. The behavioral
oracle includes error cases, while the profile distinctions remain.

## Reproduction

Prepare the full [Canterbury inputs](Corpus.md), the
[reference dictionaries](ZstdDecoder.md) and the
[grouped frames](ZstdGroups.md). The driver reads each file as data.

```sh
lake build SourceStudy Vectors
cd .research-cache/corpus
tool=../../.lake/build/bin/SourceStudy
v=../../.lake/build/bin/Vectors
for f in *.bin
do
  "$v" zstd-code priced 4096 16 < "$f" > "$f.group-priced-4096-16.zst"
  for level in 1 3 9 19
  do
    "$v" unzstd-ring 1100000 < "$f.$level.zst" | cmp - "$f"
  done
  for rule in unzstd-ring unzstd-ring-inclusive
  do
    "$v" "$rule" 1100000 < "$f.group-priced-4096-16.zst" | cmp - "$f"
  done
done
"$v" unzstd-ring-dict formatted fixture.dict 2048 < alice.dict.zst | cmp - alice29.txt.head
"$v" unzstd-ring-dict raw grammar.lsp.head 3721 < grammar.raw.zst | cmp - grammar.lsp.bin
"$tool" *.bin | cmp - ../../Research/Data/ZstdSources.csv
"$tool" --dict | cmp - ../../Research/Data/ZstdSourceDict.csv
```
