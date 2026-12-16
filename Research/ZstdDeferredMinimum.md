# Prove 56 bits necessary and sufficient

## A lower bound independent of the proposed layout

For D = 131,053 every pattern over one through D has
a [legal in-block witness](ZstdDeferredAlphabet.md).
The [unique enumeration](ZstdDeferredUnique.md) has
72,024,751,116,396,053 entries, strictly more than
2^55. A decoder that recovers the original pending
list forces the encoder to be injective on these
witnesses. [DeferredMinimum](../RCompress/Formats/Zstd/Reverse/DeferredMinimum.lean) converts any fixed-width bit string
to a bounded natural and derives the contradiction
for widths below 56. The [seven-byte layout](ZstdDeferredWidth.md)
and zero extension give the matching upper result.

The statement is about the full list, without side
information about which source or row produced it.
It permits different witnesses to come from different
inputs. A representation of only the price function
or of a smaller workload alphabet has a different
information requirement.

## Why dropping a bit blindly fails

[UFloorStudy](../UFloorStudy.lean) toggles the orientation flag for five target
triples. All pairs collide after truncation to 55
bits. At targets 5, 6, 4 the original pending charges
at the standard start differ, 18 versus 17. The
shifted previous-distance rule makes the order
observable. Two tested pairs have equal costs in that
context. Reproduce [UFloor](Data/UFloor.csv) with `lake exe UFloorStudy | cmp - Research/Data/UFloor.csv`. The finite
examples diagnose truncation. The lower bound covers
all lossless fixed-width encoders of the full list.
