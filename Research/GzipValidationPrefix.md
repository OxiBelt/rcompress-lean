# A lower bound with the exterior supplied for free

The [template lower bound](GzipValidationWorst.md)
selects a particular starting layout. To remove that
restriction, isolate the work strictly inside the
farthest possible payload of an arbitrary record.

For a record at i with low length byte l, let
d = l + 256 × 255. Call a position internal when
i+4 < position < i+4+d. Excluding the first
payload byte and both endpoints will keep the
charges for neighboring records disjoint.

## Give the reader more information

[ValidationPrefix](../RCompress/Formats/Gzip/ValidationPrefix.lean) counts requests to this interval, with
multiplicity. A forcing set that omits the high
byte must still include the [765 distinct internal
positions](GzipValidationLandings.md). Now give
the reader every other exterior byte of the
region for free. The lower bound still applies.
In particular any prior observations containing
at most 764 internal requests and omitting the high
byte agree with some same-size rejection. This
remains true while fixing the entire exterior
except the high byte.

The proof deliberately allows repeats and arbitrary
ordering. It splits a trace just before its 765th
internal request. A deterministic reader given the
same answers up to that point must issue the same
next request. The answer to that question can
change, but its cost is already committed. This
is a statement about a byte decision tree. It
does not grant a physical implementation free
memory access.

## Experiments

[GPrefixStudy](../GPrefixStudy.lean) enumerates lists through length seven on
five indices spanning both boundaries. The
263,672 cuts at internal requests compare the
filter count with direct indexed positions.
Six region lengths and three orderings each show
a rejecting alternative even after 764 internal
requests, repeated head reads and the supplied
exterior. The general existence theorem does
not depend on these examples.

Replay [GPrefix](Data/GPrefix.csv) with `lake exe GPrefixStudy | cmp - Research/Data/GPrefix.csv`.
