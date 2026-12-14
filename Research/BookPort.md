# Transporting Brotli distance books across modes

## Problem and result

Changing the large-window flag changes the distance alphabet
even for a stream with no long copies. This experiment fixes the
parameters, active symbols and codewords. It preserves identifier
order and the exact complex-code spelling. Those conditions are
stronger than matching the decoded bytes.

Let `p` be NPOSTFIX and `q` the four transmitted bits of NDIRECT
before scaling. The alphabet sizes are

- `A = 16 + (q+48) × 2^p` for ordinary mode
- `B = 16 + (q+124) × 2^p` for large windows

See [RFC 7932 §§3.4–3.5](https://www.rfc-editor.org/rfc/rfc7932#section-3.4),
[§4](https://www.rfc-editor.org/rfc/rfc7932#section-4)
and [RFC 9841 §6](https://www.rfc-editor.org/rfc/rfc9841#section-6).
[ModeRange](../RCompress/Cost/ModeRange.lean) checks every
parameter pair in the kernel. All ordinary codes fit even the
31-bit large-window implementation profile. For a common
symbol the two distance readers are equal for all recent-distance
states. Upgrading is always possible at the book layer.
Downgrading a valid book requires every active identifier below
`A`. A singleton counts, even though it consumes no body bits.

## Algorithm

1. Read the two mode bits of the book. Keep the source bit
   width for simple identifiers. Validate and compile the
   simple book at the smaller of the two alphabet sizes.
   Serialize exactly the same identifiers at the target width.
2. For complex mode, parse using the smaller limit and retain
   the consumed spelling verbatim. The last positive width
   closes the Kraft space. The [limited reader](../RCompress/Formats/Brotli/BoundComplex.lean)
   already proves that a missing live symbol is the only extra
   reason to fail.
3. Retain the compiled book for the body. Changing the length
   vector by trailing zeros preserves the exact alphabet,
   including its compiled parsing function. See
   [Rebook](../RCompress/Formats/Brotli/Rebook.lean) and
   [BookFields](../RCompress/Formats/Brotli/BookFields.lean).

[BookBridge.intersection](../RCompress/Formats/Brotli/BookBridge.lean)
proves both directions against the ordinary prefix grammar
with a support constraint, including the precise remaining
input. `exchange` proves the reverse pass reconstructs the source
for *any* target continuation. The result is an involution
on the common domain, even when encodings are noncanonical
in field order. The algorithm constructs only one book per
parse. [BitCapture](../RCompress/Core/BitCapture.lean)
uses list lengths to recover the prefix, so this prototype can
traverse the unconsumed tail repeatedly. A port can record start
and end offsets in a retained input buffer. That representation
costs two positions per borrowed span.

## Bit price and counterexamples

For ordinary to large the exact increase is
`simple identifiers × Δ`. Complex books have zero identifiers
in this accounting. The width difference Δ is two on the
following rows and one elsewhere.

| p | q with Δ = 2 |
| --- | --- |
| 0 | 0 |
| 1 | 0 through 8 |
| 2 | 1 through 12 |
| 3 | 3 through 14 |

The reverse change subtracts the same number.
[BookPair](../RCompress/Experiments/BookPair.lean)
proves an eight-bit upper bound per transported book and
attains it with a skewed list beginning at identifier 63.
It also verifies a legal large book on symbols 0 and 64
that reads symbol zero but cannot be transferred to the
ordinary 64-symbol alphabet. Preserving the single command
actually encountered might allow a different assignment.
That is a different search space.

## Reproduction

Run `lake exe BPortStudy` and compare [the grid](Data/BPort.csv).
For each direction at each parameter point there are fifteen
simple presentations, ten flat complex books and a duplicate
identifier. The oracle uses the full source parser followed
by exhaustive active-symbol inspection. Test each full wire
with a five-bit suffix, then cut it one bit short without a
suffix. For every acceptance check all symbols on both sides,
the unchanged suffix and the inverse edit.

| Direction | Accepted | Rejected | Valid source over target | Old bits | New bits |
| --- | ---: | ---: | ---: | ---: | ---: |
| Ordinary to large | 1,406 | 258 | 0 | 35,380 | 39,496 |
| Large to ordinary | 1,150 | 514 | 352 | 30,492 | 27,650 |

These are complete-input counts. All 3,328 truncated probes
failed. Each direction included 446 unchanged complex books.
Only those 446 retained the test boundary when the original
wire was parsed at the new limit without editing. The totals
cover accepted book headers only. Meta-block alignment and
WBITS must be priced separately. There is no CPU throughput
claim.
