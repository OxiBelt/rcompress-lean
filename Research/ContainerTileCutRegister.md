# Direct restoration from a 66-bit checkpoint

The [minimum packet code](ContainerTileCutMinimum.md)
could be restored by decoding all earlier tiles and
feeding them back into the transducer. [TileCutRegister](../RCompress/Formats/Container/TileCutRegister.lean) instead
recovers the live count window, extent, local rank
and phase directly.

## Layout and execution

Zero denotes rejection. The next nine codes store
the number of introduction bytes consumed, offset
by one. Beginning at ten are the full mixed-rank
interval and three shorter intervals in the order
tag, kind and flag. Subtract the block origin to
obtain the mixed index. Values from
55,709,408,628,591,633,562 through 2^66−1 are
unused and reopen as rejection.

Apply the [two-bit predictor](ContainerTilePredict.md)
to the mixed index. Request one count window and
evaluate the next interval boundary. Keep the window
or shift once. The selected starting offset subtracted
from the index is the current rank. Small all-padding
cases have rank zero. Header restoration instead
drops the number of consumed bytes from the fixed
introduction. The convention remains external.

`resume_eq` proves restoration of the full state
after every byte string. `advance` proves an update
on one more packet, and `correct` iterates this over
any list of packets. The result agrees with whole
encoding, including open fragments at finalization.
The proof allows any correct window provider.
`cached` specializes it to the verified anchor array.

## Costs and limitations

At a cut the saved representation is a 66-bit
bit-vector. A standalone byte-aligned representation
would need nine bytes. Intermediate calculations
use natural numbers as well as bit-vector lanes.
A table, the live register and the packet are
separate resources. Paying to pack every byte can
be expensive. A port can retain live state inside
a packet and pack only on suspension.

[TCutRegStudy](../TCutRegStudy.lean) deliberately restarts at every byte of
994 prefixes. Each of 73,556 reopenings is checked
against live state using both a cold provider and
four cached windows. The test also probes the
reserved high range and block transitions.
Replay [TCutReg](Data/TCutReg.csv) with `lake exe TCutRegStudy | cmp - Research/Data/TCutReg.csv`.
