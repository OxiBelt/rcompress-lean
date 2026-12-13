# Streaming wrapper fields and a compact gzip checkpoint

Payload-only decoders do not need to return a gzip file name, comment
or the contents of unknown extra subfields. They must consume exactly
the correct bytes, check any header CRC and preserve the payload
suffix. This study keeps the original [metadata grammar](Wrappers.md)
as the independent reference.

## Byte transitions

[ByteScan](../RCompress/Core/ByteScan.lean) models a gate as waiting,
accepted or rejected. Each waiting transition consumes exactly one
byte. A stopped scanner returns unused bytes intact. Scanning a
concatenation equals scanning the first span and continuing on its
remaining bytes followed by the second span. A waiting scanner has
exhausted its span. The number of calls to the transition function
is input length minus suffix length, including the first rejection.
This bounds transitions, independent of their internal work.

[FixedScan](../RCompress/Core/FixedScan.lean) stores only an
incomplete fixed field. [FoldScan](../RCompress/Core/FoldScan.lean)
uses a bounded countdown for exactly sized data and a fold through
the first zero for terminated strings. These readers are tail
recursive and preserve all bytes following the field. They never
retain the complete string or extra field.

[ScanBind](../RCompress/Core/ScanBind.lean) passes an accepted result
to a dependent scanner without consuming a further byte. This also
handles optional fields of length zero. The right state carries
the left result to recover its continuation. [Relay](../RCompress/Core/Relay.lean)
requires that the continuation only use the previous value for
initialization. Its later byte step must take all needed information
from its own state. This gives a direct sum of state spaces instead
of a sum with a product. The proof equates the complete read functions
including failure and the exact success suffix.

## gzip

[SkipFields](../RCompress/Formats/Gzip/SkipFields.lean) and
[SkipHeader](../RCompress/Formats/Gzip/SkipHeader.lean) implement
the nested scanner. Check the first ten bytes and retain just flags
and an optional CRC. The extra field consumes the two-byte little-endian
XLEN and exactly that many following bytes. The zero terminating
each enabled string is part of the CRC input. Without FHCRC the
accumulator is absent. Compare its final low 16 bits with the
little-endian trailer when present.

[SmallBase](../RCompress/Formats/Gzip/SmallBase.lean) checks the
magic, method and flags after four bytes. The remaining six bytes
can be folded directly, since every possible timestamp and pair
of XFL and OS bytes can be represented. [SkipRelay](../RCompress/Formats/Gzip/SkipRelay.lean)
preserves only a single current flag and CRC record in each subsequent
phase. The [compact scanner](../RCompress/Formats/Gzip/CompactHeader.lean)
returns exactly the same successful suffix as the nested scanner
and the metadata-preserving reader. It can reject an invalid prefix
earlier. The equivalence is for acceptance and unconsumed bytes on
success. It is not an equality of first rejection positions.

The largest incomplete fixed field in the compact scanner is three
bytes. A long string consumes no more pending storage than a short
one. For interpretation of the Apollo identifiers see
[verified erratum 7517](https://www.rfc-editor.org/rfc/inline-errata/rfc1952.html).
This scanner skips unknown subfields according to XLEN. Callers
that require metadata should retain the earlier reader.

## Checkpoint representation

[Numbering](../RCompress/Core/Numbering.lean) supplies a dense
enumeration with two inverse laws. A pair uses the first cardinality
as its radix. A disjoint union offsets the right ranks by the left
cardinality. An optional field reserves one number for absence.
An incomplete n-byte field has 1 + 256 + … + 256^(n−1) possible
values by [ShelfNumber](../RCompress/Core/ShelfNumber.lean).
A pigeonhole argument gives a lower bound on any injective
representation of the same state type.

| gzip layout | Declared pending states | Minimum fixed width |
|---|---:|---:|
| Nested | 87,112,286,053,454,394,840,210,873,757,116,030,649,602 | 137 bits |
| Relay | 72,630,439,629,752,833 | 57 bits |

The [cardinality and width proofs](../RCompress/Formats/Gzip/HeaderNumber.lean)
include every value of each state type. Some flag, CRC and field
combinations may be unreachable. These are representation minima,
not a proof of minimal behavior among all gzip scanners. The width
counts only a waiting checkpoint. Success, failure and the caller's
input and output buffers are excluded.

[HeaderCheckpoint](../RCompress/Formats/Gzip/HeaderCheckpoint.lean)
encodes the compact pending state as a 57-bit vector and recovers
it without loss. Every unused numeric rank is rejected. A checkpoint
is a research representation, separate from the RFC data. A future
implementation could retain unpacked fields while active and save
the numeric value only on suspension. Include the arithmetic and
branch cost of this conversion in any future evaluation. No native
storage or throughput is claimed.

## zlib control

[ZlibOpen](../RCompress/Formats/ZlibOpen.lean) reads CMF and FLG,
checks the mod-31 equation, obtains a bounded window exponent and
conditionally requires the complete four-byte dictionary identifier.
A supplied dictionary only becomes history under FDICT. The
identifier is computed before truncation. The nested pending state
space admits a 29-bit fixed-width encoding. A direct comparison
of the expected identifier bytes is an opportunity for a different
state representation.

## Evidence and reproduction

[HeaderScanStudy](../HeaderScanStudy.lean) uses the two families
of [optional header vectors](../RCompress/Experiments/OptionalHeaders.lean)
over all 32 low-bit flag combinations. The large family includes a
65,535-byte extra field and 65,537 nonzero bytes each for the name
and comment when enabled. Each experiment offers 64 trailing bytes,
saves the state after every incomplete chunk and checks the exact
remainder of the last chunk. Both declared widths are attained by
observed ranks. The [512 records](Data/HeaderScans.csv) retain
per-header frontiers over calls, final-chunk read-ahead and fixed
checkpoint capacity. The two layouts use equal numbers of calls
on these valid inputs. The compact value dominates the nested
one at each identical chunk size in this model. A lower capacity
can come at additional rank conversion or transition work, which
is not included. The CRC column counts logically covered bytes.

For the 196,625-byte header with all low flags enabled, one-byte
calls have no read-ahead. Sixteen-byte chunks require 12,290 calls
and include 15 bytes in the final suffix. A 4,096-byte chunk limit
requires 49 calls and includes all 64 bytes of the test suffix.
The [tests](../Checks/Scans.lean) compare 880 splits, 6,016 single-bit
changes and long-field boundaries. GNU gzip and pigz each accepted
all 64 generated members, and the scanner recovered the expected
payload and trailer in every case.

```bash
set -euo pipefail
lake build
lake test
lake exe HeaderScanStudy | cmp - Research/Data/HeaderScans.csv
mkdir -p .research-cache/optional
cd .research-cache/optional
v=../../.lake/build/bin/Vectors
printf 'optional header exercise\n' > input
"$v" gzip < input | tail -c +11 > suffix
for flag in {0..31}; do
  for size in short large; do
    f="$flag.$size.gz"
    "$v" gzip-fields "$flag" "$size" < input > "$f"
    "$v" gzip-skip < "$f" | cmp - suffix
    gzip -dc < "$f" | cmp - input
    pigz -dc < "$f" | cmp - input
  done
done
sha256sum 31.large.gz
```

The final digest is
`92a685d5bdbab7dd1e70cfa6f440be01c1c0bea92cb275be79772e383235cc81`.
