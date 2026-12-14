# Handoff · Brotli commands and maps

## Semantics

The namespace is `RCompress.Brotli`. The grammar follows
[RFC 7932 §§4–7](https://www.rfc-editor.org/rfc/rfc7932.html).
The large-window branch implements the additional symbol restrictions
of [RFC 9841 §6](https://www.rfc-editor.org/rfc/rfc9841.html).

- `inserts_ok`, `copies_ok` and `blocks_ok` certify the contiguous
  extra-bit bands. `index_inverse` proves the inverse of every valid
  square coordinate in the 704-symbol combined alphabet.
  `command_roundtrip` includes the concatenated extra fields and
  arbitrary unread bits. Tags below 128 reuse distance zero implicitly,
  so no distance category is consumed.
- `Recent` stores most recent first, initially 4,11,15,16. A negative
  offset crossing zero is rejected. The cache is preserved on symbol
  zero and static dictionary references. Other ordinary references
  shift in the resolved distance.
- `Distances.inverse_extra` recovers the requested positive distance
  by separating the low postfix residue from the high quotient.
  Add four to the quotient, take its leading power to determine the
  band, then separate the selector bit and remainder.
  `inverse_read` verifies low-first encoding when the resulting symbol
  is legal. This explicit inverse leaves selection of possible shorter
  cache aliases to the parser. `bit_limit` proves the 24/62-bit caps.
- Under a large window, validate a symbol against the distance at
  its *maximum* extra bits even when the actual payload uses a smaller
  value. `distanceBook_sound` combines the alphabet bound with this
  additional check. The check scans the dynamic alphabet and is charged
  once per book. Ordinary mode skips this extra scan.

## Block switching

Each of the literal, command and distance categories has an independent
current type, previous type and count. A turn consumes one count only
in the category actually requested. A switch fetches the new type and
positive count before charging this symbol. `next_bound` verifies type
selection, including wraparound. A one-type category emits neither a
switch nor a count. The final block count need not be exhausted. Table
coverage is tracked separately from remaining counts.
The [adjacency correction](BrotliSwitchRule.md) requires the new
type to differ from the current one, and proves when it is safe
to test the explicit type code before reading the count.

## Fused context-map decoding

Tree identifiers must cover the entire interval of declared trees.
The compact reader keeps pairs of index and multiplicity. `map_length`
and `runs_refine` relate its output to the fully expanded reference.
`MTF.roundtrip` verifies rank encoding, and `MTF.bounded` preserves the
output count and range. Moving index zero to the front changes no
ordering. `MTF.zero_run` and `MTF.fused` justify directly emitting a
run from its current head without promoting every element.

This strategy still materializes the final map. It saves the expanded
intermediate index list only when inverse MTF is requested. An input
with no zero runs can incur a pair allocation per value, so the compact
representation is not automatically a space improvement. Measure both
the number of runs and final entries. The literal and distance maps have
64 and 4 entries per category type respectively, at most 16,384 and
1,024 with the standard count bound. `small_emit` and `small_bounds`
establish the 1 through 256 integer representation.

## Checks

`lake test` checks all 704 command codes at both endpoints of the
associated bands, every small integer, initial cache mapping, zero
distance rejection and all legal explicit distance endpoints over
4 postfix settings, 16 direct settings and both window profiles.
It checks context-map overrun and compares fused and scalar MTF on
a mixed compact example. Command execution and dictionary selection
are separate refinements from these code-level properties.
