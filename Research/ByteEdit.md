# A byte edit certificate for aligned DEFLATE joins

Given immutable raw inputs A and B, seek a single DEFLATE
stream that opens A, inserts silent blocks, and appends B
as a byte-aligned suffix. Count changed source bytes by
comparing each original offset in A with the byte at that
offset in the new prefix. Count added blocks and total
bytes separately. Inputs must satisfy the [complete
profile](Deflate.md), and only A may use preset history.

## The two positions that matter

Let i be the address of the final BFINAL bit of A,
and p its unpadded bit count. The flag **must** be
cleared. The final block has at least ten bits, so

    floor(i/8) < floor(p/8).

This follows from the seven-bit fixed end code, the
stored opening length and the [dynamic floor](DynamicMinimum.md).
In particular the flag cannot share the final partial
byte. [FlagCut](../RCompress/Formats/Deflate/FlagCut.lean)
proves the split and the bit address on any valid
multi-block field, with arbitrary ignored padding.

Clear the known set bit by subtracting 2^(i mod 8) in
byte floor(i/8). The proof uses the little-endian
bit polynomial. [FlagByte](../RCompress/Core/FlagByte.lean)
shows the subtrahend fits, there is no borrow into a
neighboring bit, and the entire unpacked list agrees.
[BitPrefix](../RCompress/Core/BitPrefix.lean) proves
the byte index changes and all others stay fixed.

Every aligned candidate preserves those bytes through
the open-ended prefix, up to its last partial byte.
If the new filler starts with the original ignored bits,
that last byte can also be retained. Otherwise that byte
must differ. [FlagRanges](../RCompress/Cost/FlagRanges.lean),
[FlagLower](../RCompress/Cost/FlagLower.lean) and
[FlagEdits](../RCompress/Cost/FlagEdits.lean)
establish the exact set and its cardinality. This covers
the case of zero padding. There is no second changed
byte then. One edit is feasible at a fixed block cap
exactly when the [padding selector](PaddingReuse.md)
succeeds.

## Selection and reconstruction

- Zero allowed changes is infeasible.
- With one allowed, use the constrained selector. It
  considers all legal silent sequences under the block cap.
- With two or more allowed, minimize the aligned length
  irrespective of the previous unused bits. Retain the
  last byte when compatible.

[PatchPolicy](../RCompress/Algorithms/PatchPolicy.lean)
proves that this covers the shortest output at every
pair of edit and block caps. The optimum can have
ties. Vary the caps to compare the two edit budgets,
including the cost in additional blocks.

[PatchRun](../RCompress/Algorithms/PatchRun.lean)
provides two stages. `Patch.scan 0` records i and p.
After validation, `Patch.issue` uses the source array
and these two numbers to choose and construct the
descriptor. The partial-octet view is empty for byte
alignment, otherwise read byte floor(p/8) once. Use
the ignored high bits for selection. Fetch the flag
byte once on success. The dynamic option uses
the [two bounded fields](DynamicFillers.md).
[FlagTail](../RCompress/Algorithms/FlagTail.lean)
relates the indexed view to both live and ignored bits.

The [descriptor](../RCompress/Algorithms/FlagWrite.lean)
has fields slot, byte, stop and tail. Emit these segments
in order, using zero-based half-open ranges.

| Segment | Operation |
|---|---|
| A[0,slot) | Retain |
| byte | Replacement for A[slot] |
| A[slot+1,stop) | Retain |
| tail | New packed suffix |
| B | Retain the whole field |

The output may be gathered into one buffer or kept as
slices and owned literals. Stop is the length of A
or one less. The tail may include a replacement for
the last partial byte, so its length is not always
the added byte count. [PatchPrice](../RCompress/Cost/PatchPrice.lean)
bounds this literal tail by eleven bytes at edit budget
one and six when both changes are permitted. The
replacement flag byte is separate. The two maxima
occur in the tests.

[Patch.request](../RCompress/Formats/Deflate/PatchLink.lean)
checks the raw syntax, the independent history conditions
and the cumulative output cap. Its `success` and
`available` theorems cover feasibility, exact changed
byte count, optimal length and the concatenation of the
original plaintexts. The materialized result is
`Patch.join`. Compare the page ranges with the simpler
reference `Edit.apply` before implementing scatter/gather.

The small patch cost starts *after* input parsing and
validation. The list prototype still tokenizes both
streams, scans their descriptors and constructs an array
for the left side. The proof does not authorize applying
old marks to modified storage. Keep validated inputs
alive and unchanged through the last slice consumer.
Enforce checked additions and conversions for lengths,
bit offsets and block counts. Byte changes, actual
bytes copied, allocations and cache traffic are distinct
costs.

## Results

The [small oracle](Data/PatchChecks.txt) checks all 3072
set bits in three repeated octets across every byte value.
Then it crosses all eight flag positions, all 255 final
phase and padding pairs, block caps 0…3 and edit caps
0…2. Of 24480 trials, 1672 one-edit requests and 6128
two-edit requests succeeded. The patch and corresponding
full reserialization agreed on every result, including
refusal. All successful joins decoded exactly.

The [boundary fixtures](Data/PatchTests.csv) include a
65536-byte stored input and the four tail-bit choices
following a dynamic tag set to ones where available.
The [adjacent corpus pairs](Data/PatchCorpus.csv) reuse
the earlier level-six operands. GNU gzip 1.14 decoded
all 18 boundary and 22 corpus outputs.

| Corpus edit cap | Changed original bytes | Tail bytes | Bytes available as unchanged slices | Result bytes |
|---:|---:|---:|---:|---:|
| 1 | 11 | 49 | 1466917 | 1466977 |
| 2 | 16 | 39 | 1466912 | 1466962 |

The alternative saves 15 transmitted bytes at the expense
of five more source changes. Each row counts the same
eleven additional one-byte flag literals outside the tail.
No claim about an execution-time improvement follows.

The first corpus harness compared linked lists by looking
up each position from the head. This caused quadratic
validation work unrelated to the patch generator. The
final harness uses arrays. `indexed_eq` proves exact
equality of all reported indices. The original and
indexed runs also gave identical CSVs and compressed
corpus bytes.

Prepare the [raw fields](Corpus.md) and run from the
project root in Bash.

```bash
set -eo pipefail
lake build PatchStudy
lake exe PatchStudy --oracle | cmp - Research/Data/PatchChecks.txt
lake exe PatchStudy .lake/edits | cmp - Research/Data/PatchTests.csv
for f in .lake/edits/*.gz
do
  gzip -dc < "$f" | cmp - "${f%-*}.bin"
done
export LC_ALL=C
.lake/build/bin/PatchStudy .research-cache/edits-fixtures | cmp - Research/Data/PatchTests.csv
.lake/build/bin/PatchStudy .research-cache/edits-corpus .research-cache/corpus/*.bin | cmp - Research/Data/PatchCorpus.csv
for f in .research-cache/edits-{fixtures,corpus}/*.gz
do
  gzip -dc < "$f" | cmp - "${f%-*}.bin"
done
```
