# Repair only the prefix before the first alignment

Changing the width of a field at the start of a bit stream
moves later boundaries. If an aligned region can absorb the
phase change, only a prefix needs to move. This layer is
independent of the validity of the intervening command bits.
The Brotli use case is [RFC 7932 §9](https://www.rfc-editor.org/rfc/rfc7932#section-9)
and [RFC 9841 §6](https://www.rfc-editor.org/rfc/rfc9841#section-6).

## Algebra

Suppose the old header has a bits and the new one has b.
There are n body bits before the first byte alignment or
until the end if there is no earlier alignment. Require
zero fill at the cut. Define E(a,n)=ceil((a+n)/8).

* Repack the new header followed by the original n bits.
* Append the untouched source starting at byte E(a,n).
* The resulting length is E(b,n) plus the old length minus
  E(a,n). The same law applies at the terminal padding.

[FirstPad](../RCompress/Core/FirstPad.lean) and
[PrefixRephase](../RCompress/Core/PrefixRephase.lean)
prove equality to direct replacement of the old fill by the
new fill. [EqualPhase](../RCompress/Core/EqualPhase.lean)
proves a stronger same-width case. Rewrite exactly the bytes
covering the original header, carrying over any body bits
in the last one. Skip all later bytes, even if the next
alignment is distant. The early cut need not coincide with
an existing zero fill in this case.

## Independent output lanes

[PrefixLanes](../RCompress/Algorithms/PrefixLanes.lean)
specifies lane i starting at output bit 8i. Put any overlapping
header bits in the low positions, then take at most the unused
lanes of that byte from the original body. The source bit
address is a+max(0,8i−b). A guarded two-byte little-endian
load, shift and mask suffice. Empty fragments read nothing.
Bytes beyond the last needed body bit are zero filled in the
result. Never load past the source based on a presumed guard
zone. Independent lanes read the immutable original source.

[PrefixWaves](../RCompress/Algorithms/PrefixWaves.lean)
proves agreement for any partition into consecutive batches.
Greedy masked waves use the least number of rounds if each
lane produces one destination byte and the batches have fixed
positive capacity. [RephaseEdit](../RCompress/Core/RephaseEdit.lean)
returns just the replacement bytes and source offset.
Source span and emitted prefix length are exact. The
candidate charges at most two indexed byte probes per output
byte plus header-bit work on the short field. It does not
count forwarding a retained source range as a rewrite.
The prototype's list rendering step can copy the retained
suffix. The theorem does not grant in-place overwrite safety
or prove a native instruction count.

## Test grid

`lake exe BPadStudy` regenerates the [phase results](Data/BPad.csv).
Use every pair of legal window headers within a fixed distance
mode, all eight residual phases after starts 0, 8 and 128,
and both stream ends and a six-byte retained suffix. The
145,632 layouts give 728,160 checked schedules across widths
1, 2, 8, 16 and 32. These arbitrary intervening bits test
the transport operation. They need not be valid Brotli bodies.

All extended headers stayed at two written bytes. Each
ordinary start length gave 420 shorter and 420 longer outputs
among 3,600 layouts. The largest size change was one byte,
although the number of rewritten bytes can be much greater.
At start 128 the ordinary rows required 36,864 bytes of
prefix writes and 5,616 width-16 waves in aggregate.
These are modeled work counts with no hardware timing.
