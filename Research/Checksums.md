# Handoff · Wrapper checksum scheduling

## Adler-32

The scalar recurrence in `RCompress.Adler` follows
[RFC 1950 §2.2](https://www.rfc-editor.org/rfc/rfc1950.html).
Use modulus 65,521, first sum A initialized to one, second sum B to
zero. Each new byte adds to A, and the updated A adds to B.
`defer` proves that reducing both sums only at the end of a slice
agrees with the scalar modular fold. `parallel` proves how to combine
two partials. Start the right partial at zero and add its length times
the left A to the second sum. This uses mathematical multiplication.
Reduce the cross term safely in any bounded-word implementation.

For n bytes, unmodulated sums have the sharp bounds

- A′ ≤ A + 255n
- 2B′ ≤ 2B + 2nA + 255n(n+1)

`raw_bound` and `exact_ff` supply the upper bound and the saturating
all-255 input. `safe_iff` characterizes safety for every input of that
length. The accumulators are monotone within a slice. For arbitrary
reduced starting states, 5,552 bytes are safe for unsigned 32-bit sums.
At (65520,65520), 5,553 bytes can overflow. The standard starting state
permits 5,803 bytes, and 5,804 is unsafe even from zero. These statements
concern arbitrary reduced pairs. They do not require every such pair to
be reachable from a particular prior message.

### Adaptive candidate and rejection criterion

Bracket the exact maximum between 5,552 and 5,808, then perform eight
binary decisions using the two bounds. `maximal` proves the result for
each reduced input state. `grouped_eq` proves both executors correct.
The bound calculation itself needs wider arithmetic than the target
accumulator. The proof uses unbounded naturals.

`fixed_count` gives F = ⌈length/5552⌉ reduction pairs. For adaptive
count A, `adaptive_le` and `long_limit` prove A ≤ F and
5552(F−A) ≤ 251A + 5551. If a pair of reductions costs C and a
decision costs D, then C ≤ 8D suffices to rule out any adaptive
gain (`fixed_dominates`). This generous model excludes the cost of
evaluating the quadratic bounds. On 128 KiB constant-byte experiments
the fixed policy used 24 pairs in every case. The adaptive policy used
23 for zero and 24 for each of 1, 42, 127 and 255. Use fixed batching
as the baseline. Retain the sharper bound for hosts or fused kernels
with independent supporting evidence.

## CRC-32

`RCompress.CRC.tick` defines the reflected polynomial step for
[RFC 1952](https://www.rfc-editor.org/rfc/rfc1952.html). The internal
state starts at all ones and the final result is complemented.
`tick_xor` and `ticks_xor` establish linearity. `separate` factors
the low k bits through a table of 2ᵏ entries and shifts the unaffected
high bits. `table_eq` proves the result for all widths, while only
small widths are practical to materialize.

`delta` transports a difference in initial state independently of
the message. `combine` gives the concatenation rule. The direct
expression for advancing a delta is linear in suffix length. It is
a correctness oracle, not an efficient matrix-power implementation.

`unroll` isolates a byte's contribution across the remaining input.
Applying it four times gives `four_eq` and `digest4_eq`. Four
addresses depend on four different bytes of the incoming state and
four input bytes. The four lookups are independent, followed by a
balanced XOR reduction. The tail uses the verified single-byte table.
The four logical tables hold 1,024 32-bit entries versus 256 for the
single-byte update. This trades space for dependency depth and does
not reduce the count of table lookups. Include table creation or reuse,
cache pressure and block size when choosing an implementation.

## Reproduction

`lake test` checks both algorithms, every split of a 513-byte message,
and boundary lengths around both Adler batch limits. The following
reference commands produced gzip trailer bytes `26 39 f4 cb 09 00 00 00`
and zlib checksum bytes `09 1e 01 de`.

```sh
printf 123456789 | gzip -nc | tail -c 8 | od -An -tx1
printf 123456789 | pigz -nz -c | tail -c 4 | od -An -tx1
```
