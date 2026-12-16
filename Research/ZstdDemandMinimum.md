# Three lower bounds for a required history

## From constraints to physical span

Let t count the positive pattern's [bound slots](ZstdFieldPotential.md).
Let e be one for the [extra-step identity case](ZstdIdentityDebt.md)
and zero otherwise. A record with e=1 cannot be the empty
suffix. After its first token the potential must already
be at least t. The remaining suffix therefore contains at
least t copies. Adding the first token gives t+1 tokens.
Without this extra case at least t tokens are necessary.

Every literal emits one byte and every legal Zstandard
copy emits at least three. Thus the output length is at
least the token count plus twice the copy count. [DemandMinimum](../RCompress/Formats/Zstd/Reverse/DemandMinimum.lean)
proves the three stated lower bounds. The token result
does not require a lower bound on copy length. The source
result explicitly does.

## Small independent enumeration

[YMinimumStudy](../YMinimumStudy.lean) enumerates a literal and the four available
offset candidates for each distance in {1,2,4} through
depth four. At depth two, 81 paths attain minimum token
count but only 63 attain the source bound. An explicit
copy may cost no extra tokens compared with a literal
yet emit two more bytes. Reproduce [YMinimum](Data/YMinimum.csv) with `lake exe YMinimumStudy | cmp - Research/Data/YMinimum.csv`.
The lower bounds alone do not give an optimal generator.
