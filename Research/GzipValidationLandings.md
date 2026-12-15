# Counting all forced landing sites

The [initial adaptive lower bound](GzipValidationCharge.md)
charges 255 second identifiers and 254 high length
bytes when a reader omits a high length byte on a
legal region. [ValidationLandings](../RCompress/Formats/Gzip/ValidationLandings.lean) asks what becomes of the 255
low bytes at those possible destinations. Charging
one position independently per destination is unsafe.
Different jumps can have overlapping obligations.

## A missing low byte

Fix the high byte h at a destination with an unread
low byte. Write T for the position immediately after
its descriptor plus 256h. Every position from T
through T+255 must start an acceptable suffix. The
last one cannot be exactly the end, since its predecessor
would leave one byte. Thus all 256 are nonempty.

The record starting at T+253 has its high byte at
T+256. The latter is also the mandatory nonzero
second identifier of the record starting at T+255.
Consequently at least 513 bytes remain from T.
The two last candidate starts have short enough
remaining lengths to require their high bytes.
Together with the second identifiers, this forces
the 258 consecutive sites from T+1 through T+258.

The overall length cap and the 513-byte reserve put
this strip strictly before the farthest original jump.
Drop positions T+253 and T+255, the only possible
overlaps with the previous charged set by their
residues modulo 256. This leaves 256 new positions.

## The other case

If all 255 low bytes were already observed, charge
those positions and one further site near the first
destination. Its high byte can serve. If absent,
the second identifier at its shortest landing supplies
a fresh site instead. The combined 765 positions
are distinct and strictly internal. `improved`
packages this result for the general reader proof.

[GLandStudy](../GLandStudy.lean) builds a chain of 255 records of width 256.
Changing the first high byte selects any suffix of
this chain. Ten low-byte choices test 2,560 valid
jumps. For each nonterminal jump the three descriptor
changes provide 7,650 rejection witnesses in total.
This is a lower-bound study for exact validation,
with no recommendation to issue speculative reads
on unvalidated input.

Replay [GLand](Data/GLand.csv) with `lake exe GLandStudy | cmp - Research/Data/GLand.csv`.
