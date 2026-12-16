# Apply the offset effect of a literal run once

## One update for the entire run

A literal traversed in reverse can only affect the
first unfinished command, and only when no known
distance intervenes. Set its positive-literal flag.
[DeferredLiteral](../RCompress/Formats/Zstd/Reverse/DeferredLiteral.lean) shows that taking this step twice is the same
as taking it once. For any list of pending entries,
the total after a run of n literals is exactly the old
total evaluated with n additional inherited literals.

This is a property of offset pricing. Earlier length
states still need the exact count, and output copies,
literal bytes and any checksums still require their
ordinary accounting.

## Conditional work saving

[ULiteralStudy](../ULiteralStudy.lean) holds three entries and varies starting history
and inherited literal count. For a known nonempty run,
a per-byte implementation would visit three times the
run length in entry slots. A fused implementation here
visits three. These are derived visit counts for the
offset stage, excluding run discovery and all other
work. Reproduce [ULiteral](Data/ULiteral.csv) with `lake exe ULiteralStudy | cmp - Research/Data/ULiteral.csv`. Reverse graph search
still visits intermediate positions when they have
other possible outgoing edges.
