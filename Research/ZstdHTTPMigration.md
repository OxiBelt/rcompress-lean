# When can header-only migration satisfy the HTTP window cap?

## Exact gate

Take a validated standard frame and the [retargeting
plan](ZstdRetarget.md) for one boundary rule or both. Preserve
the original content-size disclosure, numeric dictionary ID,
checksum flag, block bytes and trailer. Forbid new single-segment
requirements. A compliant window exists **iff the projected floor
is at most 8,388,608**. This is the window restriction of
[RFC 9659 §3](https://www.rfc-editor.org/rfc/rfc9659#section-3).
It is independent of an application limit on output bytes.

[HeaderRange](../RCompress/Formats/Zstd/HeaderRange.lean)
recovers the ID and count ranges from the source header and
the successful output. [HttpPass](../RCompress/Formats/Zstd/HttpPass.lean)
uses descriptor 104 as an upper witness for the least grid
point. When the floor fits, `Plan.migrate` substitutes the
canonical header of that form. It preserves disclosure even
for an original single-segment frame. This might increase
the header length or advertised window of an already small
frame. Consult the full frontier if retaining a segment is
permitted. A floor above the cap excludes *every* header
choice, even if the caller allows different size disclosure.

Set the source policy before reading the input. The target
entry here is for checked migration from a permitted source.
A receiver with a strict HTTP input policy should still apply
its own gate before reading the body. Do not bypass a receiver's
limits based on a later inspection.

## Two complete witnesses

The [source generator and checked results](../RCompress/Experiments/HttpBoundary.lean)
use 64 nonfinal run-length blocks emitting 131,072 zeros each.
At exactly 8 MiB, issue one final length-three command with
zero literals. The nine-byte compressed payload is

```text
00 01 00 xx 00 00 20 01 01
```

The third byte selects predefined tables. With xx=03 the match
starts at the first frame byte. With xx=04 it starts one byte
before the frame, using the last byte of the eight-byte raw
dictionary `abcdefgh` and continuing into the frame. These
uses are distinct under
[RFC 8878 §3.1.1.4](https://www.rfc-editor.org/rfc/rfc8878#section-3.1.1.4)
and [§5](https://www.rfc-editor.org/rfc/rfc8878#section-5).
The sources use descriptor 105 and each occupies 274 bytes.
The migrated versions use 104. Only that one byte changes.

| Match | RFC-text floor | Inclusive floor | Both | At 8 MiB in CLI 1.5.7 |
| --- | ---: | ---: | ---: | --- |
| Direct | 8,388,609 | 8,388,608 | 8,388,609 | Decodes |
| From dictionary | 8,388,608 | 8,388,609 | 8,388,609 | Rejected |

[HttpMigration](../RCompress/Experiments/HttpMigration.lean)
lifts the kernel reductions to a stream result for both source
frames, including exact output counts and impossibility when
the requested rules do not fit. No universal compatibility
claim follows for either one-rule replacement.

## Reproduction and limits

Run `lake exe ZHttpStudy .lake/http-boundary` and compare the
[six decisions](Data/ZHttp.csv). A zero target size in the
table means that no frame was produced. Independently check
the streaming reader using the two accepted interpretations.

```bash
set -eo pipefail
d=.lake/http-boundary
.lake/build/bin/Pipe zstd-inclusive 11 8388611 \
  < "$d/direct.zst" | cmp - "$d/direct.bin"
.lake/build/bin/Pipe zstd 11 8388611 raw "$d/dictionary.dict" \
  < "$d/dictionary.zst" | cmp - "$d/dictionary.bin"
```

The opposite modes produce the typed distance error. Both
Lean streaming profiles and Zstandard CLI 1.5.7 decoded both
originals with sufficient window allowance. The CLI decoded
the direct replacement. It rejected the dictionary replacement
with a data corruption error. That disagreement with RFC-text
acceptance is a retained negative result, consistent with
the inclusive interpretation on these inputs. To reproduce
it use the following final command, expecting a nonzero exit
for this CLI version.

```bash
zstd --memory=16MB -qdc -D "$d/dictionary.dict" \
  < "$d/dictionary.zst" > /dev/null
```

Keep the receiver profile explicit. For targets of unknown
interpretation use both floors. Where no header is feasible,
an alternative would have to change the commands, the block
partition or the framing, crossing this theorem's boundary.
