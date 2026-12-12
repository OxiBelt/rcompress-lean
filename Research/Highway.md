# Handoff · Container checksum and speculative packet scheduling

## Version and key boundary

[RFC 9841 §§8.2 and 8.4.3–6](https://www.rfc-editor.org/rfc/rfc9841.html#section-8.2)
assign type 3 to a 32-byte HighwayHash identifier or resource checksum.
The [referenced paper](https://arxiv.org/abs/1612.06257) describes a
keyed family. The RFC gives no key or key-derivation rule. The paper's
early finalization discussion does not define all details of the
[frozen 256-bit function](https://github.com/google/highwayhash/tree/f8381f3331d9c56a9792f9b4a35f61c41108c39e).
The explicit interoperability profile here uses that frozen variant,
a caller-supplied four-lane key and little-endian output words in lane
order. No all-zero or test key is inferred for a file. A hash-bearing
operation without a key fails.

The independent Lean equations use the published initialization
constants and byte permutation. See the
[portable algorithm reference](https://github.com/google/highwayhash/blob/f8381f3331d9c56a9792f9b4a35f61c41108c39e/highwayhash/hh_portable.h),
[short-tail definition](https://github.com/google/highwayhash/blob/f8381f3331d9c56a9792f9b4a35f61c41108c39e/highwayhash/load3.h)
and [published known answers](https://github.com/google/highwayhash/blob/f8381f3331d9c56a9792f9b4a35f61c41108c39e/highwayhash/highwayhash_test.cc)
from Google HighwayHash, Apache 2.0. No upstream implementation is
built, linked or executed. There is no proof of equivalence to another
implementation or claim of cryptographic strength. The
[RFC's limitations](https://www.rfc-editor.org/rfc/rfc9841.html#section-9)
apply to the identifier.

## Equations and observations

All word operations in `RCompress.Highway` have fixed widths.
`number_eq`, `load_store`, `store_load` and `packet_bytes` connect
the arithmetic loader and serializer to the independent wire fields.
Each 32-byte packet contributes four 64-bit words. The first two
words and the last two words form separate pairs during input updates.

For registers X,Y,U,V and packet P compute the following in lane order.
Use modular 64-bit addition. M takes the low half of its first word
and the high half of its second, then multiplies them. Z is the
specified byte shuffle on each pair.

```text
T  = Y + P + U
S  = X + V
U' = U xor M(T,X)
V' = V xor M(S,T)
X' = S + Z(T)
Y' = T + Z(X')
```

The last equation must see the updated X. For a nonempty final fragment
mix its length into the register pairs before processing its padded
packet. `padded` proves a 32-byte result for every fragment shorter
than 32. There is no padding packet at an exact boundary. Ten finishing
rounds cross the pair boundary by swapping pairs and rotating word
halves. Sum the corresponding state and multiplication registers.
Fold the low 126 bits of the upper half into the lower half by the
binary relation X¹²⁸ = X² + X. `coefficient` proves the resulting bit
equation including both ends of the 128-bit range. `digest_width`
proves exactly 32 output bytes.

`Packets.Groups` relates complete consecutive packets and a short
suffix to a state independently of the consuming loop. `consume_spec`
and `Groups.result` prove both directions. `Groups.residual` proves
the exact remainder. `feed_append` permits any sequence of input
splits and `digest_iff` relates the implementation to the digest
specification. `Container.matches_iff` and `fetch_iff` check a
supplied digest or a resolved external dictionary. A missing resolver
entry and a mismatching dictionary both fail. For multipart resources
the checksum in the last part covers the entire concatenation.

## Alternative schedule

`independent` factors one four-lane update into two two-lane updates.
`transpose` allows independent folds on complete 16-byte halves
of successive packets. Stop that transformation before finalization,
where data crosses between the two states.

The more speculative schedule in `Pipeline/HighwayAhead.lean` starts
the first pair when the sixteenth byte becomes available. Retain
the committed state and the original fragment. Commit the predicted
lower result only when the full packet arrives. A partial final
packet requires length mixing before either half may be updated.
Discard the pending result and use the original state in that case.
`Checks/Highway.lean` gives a negative example on the first 16
ascending bytes with the public test key. Prematurely committing
the lower half changes the final checksum.

`Ahead.single`, `refinement` and `digest_eq` prove exact agreement
for arbitrary starting streams with short tails, byte inputs and keys.
`buffer` bounds the tail by 31 bytes and characterizes exactly when
one pending half exists. The extra half stores eight 64-bit words,
64 logical bytes in addition to the original 128-byte state.
The byte-list prototype has additional allocation overhead.

## Price assumptions

Count a two-lane input update as one transition. For length n the
baseline spends 2 floor(n/32) transitions. `Ahead.half_steps` proves
floor(n/16) for the speculative schedule. `discarded` proves the excess
is exactly one if the remainder is 16–31, zero otherwise. Both schedules
also pay for a final partial packet when present and ten finishing
rounds. These terms cancel.

For one worker, suppose a half transition takes H time units and
the two halves of each complete packet arrive G units apart. Charge
work after the second arrival for each packet, and charge the entire
discarded transition if any. Do not count overlapping slack twice.
`tradeoff` and `improved` give strict advantage iff

```text
floor(n/32) × min(H,G) > (if n mod 32 ≥ 16 then H else 0).
```

| n | H | G | Wait | Speculate | Interpretation |
|---:|---:|---:|---:|---:|---|
| 16 | 4 | 4 | 0 | 4 | Unused prediction |
| 48 | 4 | 4 | 8 | 8 | Saved work exactly offset |
| 80 | 4 | 4 | 16 | 12 | Less exposed work, more state |
| 96 | 4 | 0 | 24 | 24 | No scheduling benefit |

The original schedule retains a space advantage on every workload.
The result depends on a one-worker model, slack available for every
packet, and no additional setup. Neither the model nor the Lean
experiment measures physical latency.

## Reproduce

`lake test` checks selected published answers, 2,951 input splits,
explicit-key errors and 24,600 combinations of length, work and slack.
For all 65 externally published vectors, read the pinned file directly
as text. Its SHA-256 is
`5a03305b5333ebd08bcf1f6dd006fc30976330fcadf12def8e4acb6b34c27684`.
The key bytes are 0 through 31 and message n has bytes 0 through n−1.

```bash
set -euo pipefail
lake build HashVectors
curl -fsSL https://raw.githubusercontent.com/google/highwayhash/f8381f3331d9c56a9792f9b4a35f61c41108c39e/highwayhash/highwayhash_test.cc \
  | tee >(sha256sum >&2) | .lake/build/bin/HashVectors
```

Both schedules matched every length 0–64. The first handwritten
subset contained one wrong hexadecimal digit in the zero-length
answer. The direct text reader agreed with the actual computation,
and the local test data were corrected and rerun.
