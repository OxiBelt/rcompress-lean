# Attaining the 63-read validation gap

The [uniform bound](GzipSubfieldValidation.md)
allows a small improvement over the standard
three-probe validator. [ValidationBounds](../RCompress/Formats/Gzip/ValidationBounds.lean) shows why the bound
cannot be reduced by one. Use a region of length
4n consisting of n empty records. Divide the bytes
into four-byte cells indexed from zero.

## Dense certificate

Check the second identifier byte in every cell and
require each low length byte to be zero. Check a
zero high byte when there are at most 16,320 cells
remaining including the current one. Leave the
earlier high bytes unobserved. A possible high
byte h makes the payload size 256h, so the next
record begins 1+64h cells later. At most 16,321
cells can be consumed in one such step. When the
high byte was omitted this always fits. Every new
landing is aligned to a checked cell. Induction
therefore forces a valid parse, even though the
accepted layouts can have different numbers of
records.

The visible set has size 3n−max(0,n−16320).
The matching lower bound is for the specified
empty-record input. At n = 16,383 it leaves
three bytes of XLEN capacity unused and saves
63 reads. The minimum is 49,086. The first
strict saving is at n = 16,321.

## Implementation choice

The decision path tests this sufficient condition
and falls back to ordinary validation on a miss.
`adaptive_eq` proves the same answer as the
ordinary validator. Its probe count need not
match the certificate on other inputs. A different
high byte can make the ordinary reader jump over
a large part of the region. Do not assume the
dense optimization is a universal improvement.
Do not infer which original directory was present
from a successful dense test.

[GBoundsStudy](../GBoundsStudy.lean) varies the layout from zero through
16,383 cells. At the upper end the tested alternate
layouts need between 189 and 48,957 ordinary reads.
The dense test visits the whole cell grid regardless
of those skips. These are byte observations, without
an alignment or traffic prediction.

Replay [GBounds](Data/GBounds.csv) with `lake exe GBoundsStudy | cmp - Research/Data/GBounds.csv`.
