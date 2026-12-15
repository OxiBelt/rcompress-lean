# Recovering the pending-length checksum state

The earlier [two-observation argument](GzipHeaderCRCState.md)
varied the length of a terminated name. A pending
high byte of XLEN presents a different experiment.
Consecutive choices of that byte change the payload
length by **256** bytes. When there are no optional
strings, a two-byte gap is unavailable.

## A finite inverse certificate

[HeaderPending](../RCompress/Formats/Gzip/HeaderPending.lean) treats the unknown running CRC as a 32-bit
binary vector. Cancel the known message contribution
from each observation. The result is the low half
of the state after the shorter advance and the low
half after another 256 bytes of zero contribution.
Pack these two halves and apply a fixed linear map.
The executable elimination procedure generates
candidate columns. The kernel checks inversion on
the 32 basis vectors. Additivity extends that check
to every register. Reverse the common advance to
recover the original state.

A fixed 32-column inverse and existing CRC jumps
suffice. Work on the supplied messages to remove
their contributions is separate. This construction
is useful for proving state requirements, even if a
deployed reader never needs to perform the inverse.

## Nonmonotone rank

A longer gap does not guarantee more independent
observations. At 768 bytes the distinct states
0x461b0000 and zero agree immediately and after
any common 768-byte message. `insufficient` proves
the collision. In the experiment the corresponding
rank is 30. At 3,584 bytes it drops to 28.

[CWidthStudy](../CWidthStudy.lean) tests the one- and two-byte controls plus
all 256 multiples of 256 from zero through 65,280.
Only 136 of these 258 cases report rank 32. Nine
selected controls compare elimination with direct
enumeration of all 65,536 high halves. Zero in
the direct column on other rows means that the
enumeration was omitted. The program also compares
the computed and certified matrices and exercises
2,048 deterministic messages. Only the stated
inverse and collision theorems are used as universal
facts about the respective gaps.

Replay [CWidth](Data/CWidth.csv) with `lake exe CWidthStudy | cmp - Research/Data/CWidth.csv`.
