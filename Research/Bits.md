# Handoff · Bit packing, refill and fusion

All names are in `RCompress.Wire`. Lists represent the order of bits
on the wire. A field denotes the evaluation of a polynomial with its low
coefficient first. A prefix numeral denotes the same relation after
reversal. This separates the mixed conventions in
[RFC 1951 §3.1.1](https://www.rfc-editor.org/rfc/rfc1951.html) from any
choice of bit buffer.

## Verified contracts

- `readLow_exact` and `readHigh_exact` characterize success with any
  remaining suffix. Width zero consumes nothing and yields zero. The
  emission lemmas require the value to fit. Out-of-range inputs to
  `low` are truncated, so check bounds before encoding.
- `unpack_pack` recovers the original bits followed by exactly the
  minimum number of zero bits to a byte boundary. `pack_unpack` recovers
  every byte string. `pack_length` gives the exact serialized byte cost.
  Bytes alone do not determine a partial final field's bit length.
- `Reservoir.request_exact` equates arithmetic extraction with list
  evaluation after reconstructing the buffered bits and remaining
  bytes. A request for w bits with k available needs
  ⌈max(0,w−k)/8⌉ new bytes. `minimal_refill` proves minimality.
  `request_bounds` proves the suffix and value size invariants and exact
  bit conservation.
- `join_equiv` proves that two adjacent little-endian fields can be
  extracted as a single field and split with a remainder and quotient.
  Both procedures are atomic on short input. `bytes_invariant` proves
  no input-byte count improvement under minimal refill.

## Implementation decision

A bounded reader may represent up to w+7 live payload bits during refill
if there are initially fewer than eight buffered bits. Use the combined
width in this inequality before fusing fields. On an insufficient chunk,
preserve the state and uncommitted input so they can be retried together.
Committing the first field before seeing the second is a different
streaming contract from the atomic operation verified here.

The executable uses arbitrary-precision naturals. A fixed-word
implementation will need explicit capacity guards for shifts and
addition. It can replace the two input-list traversals for take and drop
by a cursor using the proved consumption counts. Observe the cost of
larger temporaries when evaluating fusion. An indexed or vectorized
decoder still has to respect the exact logical bit boundary.

## Checks

`lake test` checks each octet, both field orders, suffixes and 2,400
buffered input/width cases. The manually specified fixed block for byte
0x41 consists of the three low-first header bits for 3, the eight
high-first bits for 0x71 and the seven-bit zero terminator, then padding.
The result is `73 04 00`. This is also the DEFLATE payload of both
reference outputs below, generated without timestamps.

```sh
printf A | gzip -n -c | od -An -tx1
printf A | pigz -z -n -c | od -An -tx1
```

GNU gzip 1.14 produced `1f 8b 08 00 00 00 00 00 00 03 73 04 00 8b 9e d9 d3 01 00 00 00`.
pigz 2.8 produced `78 5e 73 04 00 00 42 00 42`. These vectors exercise
packing. Full block and container validation are separate obligations.
