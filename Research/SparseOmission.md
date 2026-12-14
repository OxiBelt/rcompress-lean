# Sharing selection through the DEFLATE parse

This study connects the [identifier formulas](AdlerOmissions.md)
to [actual dictionary rebinding](ZlibRebind.md). The zlib
stream is unchanged from the earlier sender. The value list
is a separate field understood by this experiment. In
particular, the sender does not introduce a new zlib flag.

## Policy and proof

From the raw parse derive the same sorted, distinct backward
indices on both sides. The candidate family consists of

* no omission
* any one indicated byte
* any two adjacent indicated bytes
* three indicated bytes at positions j, j+i, j+256 for an
  odd i between 1 and 255.

`findWide` considers starting indices in their shared order.
For each with its far endpoint present it scans the 128
odd offsets in increasing order, so an eligible adjacent
middle position comes first. Failing that, search for an
adjacent pair. Otherwise take the first available index
or the empty pattern. The chosen layout depends only on
the parse. Its address list is never sent.

`fits` and `maximal` prove the chosen layout uses indicated
positions and omits the maximum number allowed by this
family. This claim does not cover wider triples or pairs
at arbitrary distances. A three-byte saving meets the
fixed-width upper bound for recovery using only the
dictionary identifier and remaining values, with parse
and positions known. For m positions and r omissions
`omits` proves the new value list has m−r bytes.

At the sender, take the already rebound standard stream and
the matching dictionary with all unused positions zero.
Emit only values outside the pattern. The receiver uses
`peel` to recover the raw parse and identifier, then
recreates the position set. Allocate the minimum contiguous
history and scatter the supplied values. `restoresMask`
proves this partial dictionary is exactly the original
surrogate with the chosen positions set to zero.
`Source.rebuild` proves the identifier-based restoration
recovers the entire intended dictionary. With no active
dictionary the empty choice is sufficient.

`thinRoundtrip` proves that calling ordinary zlib decoding
with this dictionary gives the original message for every
sufficient quota and fails to return it below the quota.
`exactAdmission` checks the sender's full acceptance domain.
The complete zlib bytes are identical to those in the first
rebinding method. The incoming dictionary has already been
validated before selecting any values to omit.

## Selection costs and a rejected implementation

Let m be the number of touched positions. Constructing
membership trees costs O(m log(m+2)) in the balanced-tree
model. There are at most m far-end probes and 128m
middle probes. The pair fallback needs at most m more.
The kept list filters a pattern of length at most three.
The receiver also prices the masked checksum, dictionary
construction and ordinary decoding.

The first executable expression called the selector inside
a predicate applied to every key. The pattern was constant
for the whole list. This formulation can repeat the entire
tree construction and search. The small layout and vector
checks passed, but an interpreted Lean corpus run reached
its 420-second qualification limit without completing the
report. `keep` now binds the selected positions before the
filter. All checks and all 11 file comparisons completed
with that form. This is a reproducibility observation.
No claim about a native optimizer or CPU timing follows.

## Evidence

The subset oracle enumerates all 2048 subsets of 11 positions.
A nested search over triples, pairs and singletons agreed
with the selector. It chose zero omissions on 1 subset,
one on 235, two on 478 and three on 1334. Every case
reconstructed the masked and unmasked values exactly.

All [nine fixtures](Data/ThinVectors.csv) and [11 reference
workloads](Data/ThinCorpus.csv) passed ordinary external
decoding with their recovered dictionaries. Positions in
the CSV are diagnostic only. Each corpus file had an
eligible triple, so the sum fell from 43291 separate values
to 43258. The zlib stream bytes remain 352696. This small
improvement is unlikely to justify much extra processing
on its own. For one- and two-value examples the side
message is empty.

First follow the [zlib rebinding protocol](ZlibRebind.md)
to produce the cached reference inputs. Then run

```bash
set -euo pipefail
lake build ThinStudy
lake exe ThinStudy --oracle | grep -F '2048 layouts, #[1, 235, 478, 1334] by number of omissions'
lake exe ThinStudy .lake/thin | cmp - Research/Data/ThinVectors.csv
.lake/build/bin/ThinStudy .research-cache/thin-fast-samples | cmp - Research/Data/ThinVectors.csv
.lake/build/bin/ThinStudy .research-cache/thin-fast .research-cache/zlib-bind/*.zz | cmp - Research/Data/ThinCorpus.csv
set -euo pipefail
for f in .research-cache/thin-{fast-samples,fast}/*.zz
do
  key=${f%.zz}
  if test -s "$key.dict"
  then
    python3 -c 'import sys,zlib; d=zlib.decompressobj(zdict=open(sys.argv[1],"rb").read()); sys.stdout.buffer.write(d.decompress(sys.stdin.buffer.read())); assert d.eof and not d.unused_data' "$key.dict" < "$f" | cmp - "$key.bin"
  else
    pigz -dc < "$f" | cmp - "$key.bin"
  fi
  echo "$key"
done
```

## Handoff

Preserve selection order, byte numbering, validation of the
original preset, exact side length and bounded allocation
before restoration. Cache the pattern and extracted address
set throughout the operation. A compact port can fuse
repeated passes over these data. Never assume the Adler
identifier uniquely determines an arbitrary preset. The
proof uses the exact saved positions and all remaining
values. An identifier used to recover values does not also
give an independent check of those values. Compare the
few bytes saved with the cost of processing and binding
the two messages.
