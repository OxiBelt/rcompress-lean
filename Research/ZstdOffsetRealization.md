# A forward grammar for reverse domains

## Run the independent direction

[OffsetRealization](../RCompress/Formats/Zstd/Reverse/OffsetRealization.lean) specifies an inductive relation between a tagged
token list, an incoming repeat triple with a preceding
literal count, and final repeats. Literals carry tag zero.
A copy's tag must give a [forward repeat transition](RepeatStates.md)
that produces exactly the token distance. The literal
counter resets at the boundary.

The ordinary forward resolver determines the complete
outgoing history. Its success is equivalent to this
relation. Induction on the tagged list independently
proves the preimage result for the [backward compiler](ZstdOffsetPreimage.md).
No enumeration of entering histories is required.

## Witness qualification

[YRealizeStudy](../YRealizeStudy.lean) runs every shortest generator over six alphabets
and checks ordinary scalar byte expansion with enough
preceding zero bytes. Every positive requirement admits
a filled incoming model after at least one preceding
literal. All 46,548 forward-versus-backward decisions
agree. At the largest alphabet, just sixteen shortest
witnesses admit the standard initial repeats from count
zero. Reproduce [YRealize](Data/YRealize.csv) with `lake exe YRealizeStudy | cmp - Research/Data/YRealize.csv`.

This is a distinction between symbolic reachability and
whole-block reachability. The generated histories can
represent a boundary inside an established stream.
A complete search must test its actual initial triple.
