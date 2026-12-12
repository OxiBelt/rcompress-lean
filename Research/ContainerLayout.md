# Handoff · Resource layout, directory synthesis and exact sizing

Use the [wire grammar](ContainerWire.md) first. `Container.inspect`
validates framing and layout. Codec execution, dictionary resolution,
metadata correspondence and resource checksums are later obligations.
The layout model follows [RFC 9841 §8.4](https://www.rfc-editor.org/rfc/rfc9841.html#section-8.4).

## Resource grammar

Erase padding from adjacency checks. Project the data events and
require the following regular language, including the hidden resources
used as dictionaries.

```text
( whole | first middle* last )*
```

`Parts` describes the projection inductively. `Parts.balance` proves
that each start has a corresponding end on a complete sequence.
Independently, `Borders` requires every leading metadata record to
immediately precede a resource start, and every trailing metadata record
to immediately follow a resource end. Non-resource records such as
global metadata do not close a partial resource. They still interrupt
the required adjacencies. Repeated leading or trailing metadata
adjacent to one resource fails those rules automatically.

`scan` checks both requirements in one traversal using the previous
event, a partial-resource flag and a count of starts. `scan_iff`
proves equivalence with the two relations and exact count.
`Closing.compact` additionally requires exactly one resource and
no metadata, directory or footer. `Closing.extended` requires at least
one resource, at most one directory and exactly one final footer.
The default gives §§8.1 and 8.4.11 precedence on bit two. The
`ordering` convention reverses the bit. The default requires the
footer to be physically last to support reverse reads. A separate
`paddingAfterFooter` interpretation permits trailing padding under
the “anywhere” clause. A nonzero declared size always counts every
byte, including such padding. These choices are explicit because
[§8.4.12](https://www.rfc-editor.org/rfc/rfc9841.html#section-8.4.12)
conflicts with other parts of the text.

## Exact directory

Under the ordered directory interpretation, one entry per content
chunk appears in file order, including every metadata type. No padding,
directory or footer entry appears. A repeat series requires a directory
and its pointer identifies the first repeat. With none, the pointer is
zero. This applies the ordering rule for copies in §8.4.9 and the
all-types rule in §8.4.10. No directory permutation equivalence is
assumed.

`entry_corresponds` recovers the actual input split and length word
for every expected entry. `all_listed` proves coverage.
`unique_offset` excludes ambiguous chunk starts. `directory_iff`
connects the executable check to the directory cases. An empty
directory pointer in the footer is legal only if there is no directory.
A zero file-size field means unknown size. `inspect_iff` composes
these checks with parsing and ordering.

A useful negative case has a short raw data chunk at offset five
with copied header bytes `84 00 02 00 00`. Normalizing the first two
bytes to `04` preserves their integer but invalidates the directory.
The test accepts the original copy and rejects the normalized one.

## Size including itself

The extended writer emits a complete central directory and a
nonzero exact size. For the footer let v(x) be the least positive k
with x < 128ᵏ. The size and directory pointer fields have reversed
byte order. Even at nine bytes each, the type plus both fields needs
only 19 bytes. Thus the outer length needs one byte. Define

```text
B = number of bytes before footer + 2 + v(directory offset)
k = v(B)
S = B+k                     if B+k < 128ᵏ
S = B+k+1                   otherwise
```

`SelfSize.fixed` proves S = B + v(S). The upper estimate uses
k + 1 ≤ 128ᵏ, so one correction is enough. A fixed point need not
be unique. For B = 126, both 127 and 128 work. For B = 127, adding
only the initial width gives 128, which is too small. `least` proves
minimality even against any larger-than-necessary field allocation.
`lower_bound` includes redundant outer length and pointer spellings.
`exact_total` connects the formula to the actual footer bytes.
Reject a known size at or above 2⁶³. Unknown-size zero is a separate
permitted choice.

## One-chunk exact padding

The padding target T also includes its own length field. To encode
exactly T bytes, seek a width k satisfying

```text
1 ≤ k ≤ min(9,T)        and        T−k < 128ᵏ.
```

For 1 ≤ T ≤ 2⁶³ + 8 there is always a solution. Start with
w = v(T−1). Select w−1 when positive and feasible, otherwise w.
The key inequality is that any feasible k satisfies w ≤ k+1
(`Pad.at_most`). This reduces nine candidate widths to one comparison
after computing w. The selected width is minimal. Write the lower
groups with continuation flags and terminate in the chosen group,
even if that requires a high zero. Append T−k zero bytes. The first
zero, if present, doubles as the type. For T = 1, only the one-byte
zero length is needed. `Pad.written` proves exact physical size
and grammatical validity. `minimal` proves the width lower bound.

T = 129 disproves the rule of always choosing a shortest integer
spelling. The word `ff 00` followed by 127 zeros works. A one-byte
field can reach 128 total bytes. The smallest two-byte minimal
integer, 128, already produces 130 total bytes. `Pad.gap` checks the
example and rules out every minimal-field alternative. These results
use the redundant groups admitted in [§4](https://www.rfc-editor.org/rfc/rfc9841.html#section-4).
They do not imply every implementation will accept nonminimal groups.

## Writer, costs and experiments

`Builder.Ready` requires valid writable pieces, valid initial ordering,
at least one resource, no preexisting footer or directory, and sizes
within the wire limits. `Builder.roundtrip` proves that appending
the computed records yields exactly the intended inspected frame.
`Store.compact_valid` and `Store.complete_valid` specialize the
construction to a raw resource of n bytes under n+3 < 2⁶³ and
n+54 < 2⁶³ respectively. The second condition is a sufficient
conservative bound. It is not a restriction on decoder acceptance.

Counters and group selection cost a bounded amount of work for
63-bit fields. The directory model visits all chunks and their
header spellings. The extracted tables and lists use linear storage.
A future implementation can carry chunk positions, retained header
bytes and directory offsets online. Avoid recomputing the payload
list just to measure it. No hardware rates have been measured.

Run `lake test`. The independent enumeration considers widths 1–9
over 4,496 samples around radix boundaries and through 4,095,
with duplicates at overlapping endpoints. Nine sampled cases
had two footer roots and nine needed extended padding fields.
Large samples verify the field and arithmetic without allocating
the padding. There are additional malformed, adjacency, directory
and convention tests in `Checks/Framing.lean`.

```bash
printf abc | lake exe Vectors box-store | od -An -tx1 -v
printf abc | lake exe Vectors box-indexed | od -An -tx1 -v
```

The compact frame occupies 12 bytes. The extended form occupies
25 bytes, with directory at 12, size 25 and pointer 12. Their first
five octets differ only in bit two of the flags.
