# One command cannot save a byte on short blocks

## Why changing a field can leave the size fixed

With one command, both lengths are at most fifteen.
Their extra widths are zero. A valid explicit offset is
bounded by the available history plus three. The other
values are at most three. Even the loose bound 18
needs at most four extra bits. These and the 17 initial
bits fit in three bytes after termination. The amount
and mode add another two bytes.

[SingleChoice](../RCompress/Formats/Zstd/Reverse/SingleChoice.lean) proves this from forward execution, including
the distance bound in the copy relation. Applying the
same result to the original and reassigned groups gives
equality for a fixed parse. A parse with no commands
is unchanged. The proof permits arbitrary entering
repeat values but assumes empty byte history and no
dictionary. It does not assert a sharp upper limit on
the single-command invariant.

## Shapes

[YSmallStudy](../YSmallStudy.lean) varies leading literal count, match length and
distance through output length fifteen. Trailing bytes
fill the requested length. A leading zero run ensures
copy validity, and trailing ones can change the literal
coding mode. All 564 nonexplicit choices and 1,365
explicit choices preserve the price. Reproduce [YSmall](Data/YSmall.csv)
with `lake exe YSmallStudy | cmp - Research/Data/YSmall.csv`. Keeping an offset tag can still matter for
a later block that uses the updated repeat state.
