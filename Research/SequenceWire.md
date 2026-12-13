# Handoff · Interleaved Zstandard sequence coding and exact repricing

## Wire grammar

This layer covers [RFC 8878 §3.1.1.3.2](https://www.rfc-editor.org/rfc/rfc8878.html)
at an exact sequence-section boundary. The namespace is `RCompress.Zstd.Seq`.

- `amount_iff` handles one-, two- and three-byte counts. Byte zero
  terminates the section without changing the previous tables. The
  positive medium representation can be nonminimal. A two-byte zero is
  excluded because it is not the zero-byte production.
- `column_iff` and `tables_iff` check reserved bits and select predefined,
  RLE, transmitted or repeated tables independently for each column.
  A repeated table needs previous state. Defaults support offset codes
  through 28. The original transmitted limit of 31 is now optional at
  column level. See [the general alphabet proof](OffsetSpan.md).
- `Initial` specifies LL, OF, ML order. `Values` specifies OF, ML, LL
  extra fields. `Moves` specifies LL, ML, OF updates. `Chain` omits the
  last update. The decoder reads the reversed logical list with exact
  final consumption. `payload_exact` and `section_exact` characterize
  acceptance in both directions.
- `encodeChain` runs backwards by solving predecessor problems from
  the suffix. For the final token it uses the predecessor whose interval
  covers zero, then discards the final update. For any size-correct
  tables, a successful encoding satisfies `payload_roundtrip`.
  `default_roundtrip` proves existence for all nonempty lists of
  representable sequence values. `standard_spec` covers the canonical
  header and predefined modes. Literal availability, output limits and
  repeat validity are checked by [sequence execution](RepeatStates.md).

The encoder uses the transparent linear predecessor search. Replacing it
with a cached [reverse index](FSE.md) is justified for certified layouts.
The number of state transitions is linear in sequence count, with three
updates per nonfinal sequence. The reference search inspects up to one
table per predecessor. The implementation builds lists, reads from the
end of a complete bitstream and holds the decoded sequences. Bounded
table lookups alone do not bound the storage of the surrounding pipeline.

## From extra bits to a byte guarantee

A repeat optimization based only on extra bits neglects OF state costs.
The predefined OF table has a useful special property. Every occurrence
of codes 6, 7 and 8 has a four-bit update. All other codes have a
five-bit update. `widths` checks this against the independent table.
Charge each nonfinal offset value v its floor log₂ plus this update
cost. Charge the final value only its floor log₂. Initial state bit widths
are fixed. Under the encoder's deterministic final tie rule the other
two FSE paths are unchanged whenever the two length streams agree.
`chain_compare` proves the exact cancellation.

The five-history recurrence now uses the special last price.
`weighted_bound` preserves the slot bound. `bestValues_exact` is an
exact minimum per required endpoint. `rewrite_min` compares all
assignments under the same termination rule, sequence lengths, actual
distances, predefined tables and final repeat state. `rewrite_wire`
proves that for a valid nonempty execution without a dictionary and a
window at most 2²⁹−4, the new encoding exists, decodes to the new
sequences, reproduces the original output and final repeats, and
occupies no more bytes after the marker and padding. Counts, modes,
literal data and table descriptions are unchanged. This does not
optimize match selection, arbitrary transmitted OF distributions,
the final tie rule or entropy mode selection.

## Complete-frame witness

The seed is the eight ASCII bytes abcdefgh. The four literal counts
are 8,0,0,0 and each match length is 12. The original offset values are
10,11,1,10 and the result is 10,11,3,2. Both execute distances 7,8,7,7
and finish at (7,7,8). In `Experiments.OffsetWire`, `chosen`,
`same_result` and `frame_gain` prove the optimizer decision, equal
56-byte sequence result, and 30 versus 29 serialized frame bytes.
`rounded_tie` changes all four lengths to four and proves both frames
occupy 29 bytes. There is no byte gain in that case.

For the 12-byte match case, an external interoperability check with
Zstandard CLI 1.5.7 recovered the identical 56-byte source from both
frames. The complete container check here is experimental. The sequence
and byte-count results above are theorems.

```bash
set -euo pipefail
lake build Vectors
mkdir -p .research-cache/vectors
cd .research-cache/vectors
for name in old new source; do
  ../../.lake/build/bin/Vectors "repeat-$name" < /dev/null > "repeat-$name"
done
wc -c repeat-old repeat-new repeat-source
zstd -qdc < repeat-old | cmp - repeat-source
zstd -qdc < repeat-new | cmp - repeat-source
```

## Targeted experiment

Run `lake exe Discovery`. For each d, vary the common length from 3
through 258, using d+1 initial literals, followed by no additional
literals, and initial values d+3, d+4, 1, d+3. The table compares complete
predefined **sequence sections**. Every observed strict saving was one
byte. The remainder tied. Results are specific to this family.

| Distance d | Cases | Wins | Ties |
|---|---:|---:|---:|
| 5–8 | 1024 | 257 | 767 |
| 9–16 | 2048 | 952 | 1096 |
| 17–32 | 4096 | 2325 | 1771 |
| 33–64 | 8192 | 2312 | 5880 |

Future implementations can optimize during a block's reverse entropy
pass or as a bounded prepass. Keep traceback costs visible. If the
table mode changes, check symbol availability and re-establish the
price identity. In particular, unequal update widths for the same
symbol can require carrying additional FSE state.
