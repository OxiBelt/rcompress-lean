# Bounded chunk delivery at any packet cut

[RFC 9841 §8.2](https://www.rfc-editor.org/rfc/rfc9841.html#section-8.2)
counts a chunk body separately from its length
field. A zero body is a padding chunk and has no
type byte. [ChunkFeed](../RCompress/Formats/Container/ChunkFeed.lean) combines the [pending register](ContainerVarintStep.md)
with a body accumulator, switching stages as soon
as the length is known.

Check the declared length against the caller's cap
before accepting body input. For a nonzero length,
retain the original field and accumulate supplied
body bytes in reverse order. Parse the body at
the declared boundary. A pending prefix has
consumed no more input than that body permits.
The exact-byte grammar includes the captured field,
which may have a nonminimal spelling.

## Bounds

For format ceiling M = 2^63−1 and cap C, the
scanner uses at most min(input bytes, 9+min(C,M))
calls. A waiting state retains at most the bytes
seen and has consumed strictly fewer than the
second bound. The retained count charges actual
byte lists. It excludes the fixed register, list
overhead, control fields and the cost of the
final body parser. A port must avoid reserving
memory solely from an untrusted declaration.

The cap limits this representation of a single
encoded chunk. It says nothing about total decoded
archive size or delayed directory comparisons.

## Evidence

[OBodyStudy](../OBodyStudy.lean) checks ordinary chunks, truncations,
invalid bodies and oversized declarations with
six caps. Of 126 rows, 55 complete, 11 wait and
60 reject. A nine-byte maximum declaration followed
by three bytes rejects in nine calls at every
smaller tested cap and preserves those three
bytes. At the format maximum the reader waits.
All 2,610 partitions agree with the one-shot
behavior. Replay [OBody](Data/OBody.csv) with `lake exe OBodyStudy | cmp - Research/Data/OBody.csv`.
