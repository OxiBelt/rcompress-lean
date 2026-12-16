# Two lower fields without extra literals

## Use the fresh mode directly

To prepare (free,y,z), no successor literal is required.
The [previous builder](ZstdCompleteDomains.md) used one
before every match to force the positive interpretation.

[LowerBuilder](../RCompress/Formats/Zstd/Reverse/LowerBuilder.lean) uses an empty path when both fields are free. To
fix only the second slot, use value one at zero literals.
To fix only the third, use value two. For two bound slots
put the copy requesting z before the copy requesting y,
both with value two. Backward propagation writes y into
the third coordinate and then shifts it to the second.
Each copy has length three. The generator uses only
values present in the bound fields and preserves the
input alphabet.

## Controls

[YLowerStudy](../YLowerStudy.lean) compares both constructions on six alphabets
through 32 possible distances. For the 1,089 pairs of
the largest, the first version uses 4,356 tokens while
the new one uses 2,112 and emits 6,336 nominal bytes.
The fresh requirements agree on every control.
Reproduce [YLower](Data/YLower.csv) with `lake exe YLowerStudy | cmp - Research/Data/YLower.csv`. The positive case can
differ. This builder is for use behind a known copy
that resets the literal count.
