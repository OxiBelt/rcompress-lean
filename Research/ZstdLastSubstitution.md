# Install the last bound field

## Choose a last operation

For a first swap with requested first coordinate d,
place (second,third) in the [lower seed](ZstdLowerBuilder.md)
and request d with value one. The last-pair swap similarly
uses the other two coordinates with value two. A
predecessor link requests the third coordinate with
value three. Each version emits exactly one copy for
each fixed field. An all-open identity needs no tokens.

[LastSubstitution](../RCompress/Formats/Zstd/Reverse/LastSubstitution.lean) verifies the resulting record after normalization,
the exact copy and output charges and the preservation
of the distance domain. Prepending a single literal
turns any such output into its identity-tagged version.
If normalization already does this, the additional
literal is unnecessary.

## Controls

[YLastStudy](../YLastStudy.lean) tries 294 choices per operation using a sparse
alphabet through 131,071. The first and second swaps
each reach identity immediately 42 times. None of the
predecessor tags does. The extra-literal column refers
to forcing identity **from that particular choice**.
Another choice of bound coordinate may remove the cost.
Reproduce [YLast](Data/YLast.csv) with `lake exe YLastStudy | cmp - Research/Data/YLast.csv`.
