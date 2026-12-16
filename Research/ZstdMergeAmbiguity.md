# Optimal tags can change bytes while preserving history

## A tied transition

Emit literals 0,1,2,3,4 and copy four bytes at
distance five. The repeat state is (5,1,4). Copy five
more bytes at distance four with no intervening literal.
This allows shifted value two from the third slot or
value three from the first distance minus one. Both
leave (4,5,1) and have the same offset code width.

[MergeAmbiguity](../RCompress/Formats/Zstd/Reverse/MergeAmbiguity.lean) proves a lower bound of 107 scaled units and
four direct issues across the independent parse and
assignment space at width four. Both traces attain
these bounds. Both also reach the minimal physical
price of 22 frame bytes at four issues. Their payloads
differ at byte index eight, with hexadecimal EE and EF.

## Three different equivalence tests

The explicit second offset value seven costs 108
scaled units. It still projects to the same physical
size. [UTiesStudy](../UTiesStudy.lean) records all three byte strings in [UTies](Data/UTies.csv).
The two bit-minimal variants exemplify the
[endpoint theorem](ZstdMergeEndpoint.md). Demanding
identical bytes would require an additional tie policy.

Both Lean window rules and Zstandard 1.5.7 agree
on the decoded content. Reproduce the external check
using these commands.

```sh
set -eu
lake exe UTiesStudy .lake/zstd-price-tie | cmp - Research/Data/UTies.csv
for f in .lake/zstd-price-tie/*.zst
do
  zstd -qdc < "$f" | cmp - "${f%.zst}.bin"
done
```
