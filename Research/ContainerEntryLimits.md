# Exact size of a usable central-directory entry

Each entry in [RFC 9841 §8.4.10](https://www.rfc-editor.org/rfc/rfc9841.html#section-8.4.10)
includes an offset, a copy length and a copied chunk
header. An *opaque* copy length alone can fit in 63
bits. A copy that actually decodes as a full content
header occupies far less space.

## Derivation

[ReferenceWidth](../RCompress/Cost/ReferenceWidth.lean)
bounds each source by 33 bytes. A pointer has at most
nine varint bytes. A type-3 hash has a type octet and
a 32-byte value. One flags byte makes 34 per reference.
At most sixteen references are present, with up to one
serialized dictionary and fifteen raw prefixes. Including
one reference count byte gives 545. The largest codec
description adds the codec byte and a nine-byte declared
size to those 545.

[ContentWidth](../RCompress/Cost/ContentWidth.lean)
adds one chunk type byte and at most 34 kind-specific
bytes, for example the resource flags and hash. Thus
the raw header after the leading length uses between
two and 590 bytes. [EntryWidth](../RCompress/Cost/EntryWidth.lean)
adds the original chunk-length varint and the two
directory varints. It proves these inclusive bounds.

| Part | Minimum | Maximum |
|---|---:|---:|
| Header after length | 2 | 590 |
| Copied header | 3 | 599 |
| Complete directory entry | 5 | 617 |

These ranges cover nonminimal varints. They require
successful interpretation of the copy as a content
header with a nonnegative payload extent.

## Witnesses and use

[EntryMaximum](../RCompress/Experiments/EntryMaximum.lean)
attains both extremes. The large example uses sixteen
hash references, a nine-byte declared size, a resource
hash and nine-byte varints for all three remaining fields.
The small example uses raw metadata and one-byte varints.
These are structural examples only. They do not establish
dictionary resolution, payload decodability, or a complete
archive containing the largest header.

Run `lake exe CEntryStudy`. The [1,305 tests](Data/CEntry.csv)
use both header patterns, varying the length and pointer
widths within range. Check every decoded row and a
truncation. Appending a byte to the largest copied header,
with adjusted copy length, gives a 618-byte word accepted
by the opaque entry grammar but refused by header recovery.
Thus the 617-byte bound can support a guard on interpreted
entries. Applying it as a restriction of the outer grammar
would silently change that reference interface.
