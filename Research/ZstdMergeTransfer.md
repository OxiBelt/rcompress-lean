# Nine net bits of credit at a copy merge

## Put the three columns together

In the [projected tariff](ZstdAnchorPayload.md) the
second of two adjacent copies with the same distance
receives value one. Its logarithmic field costs zero.
The first offset value does not change.

| Column | Pair ends section | More commands follow |
| --- | ---: | ---: |
| [Literal lengths](ZstdMergeLiteral.md) | 4 | 3 |
| [Match lengths](ZstdMergeMatch.md) | 1 | 1 |
| Offset | 4 | 5 |
| Minimum net saving | 9 | 9 |

At the end of the section, merging removes the update
fee of value v, which is at least four. With a nonempty
suffix the fee of v is unchanged and the removed update
of value one costs five. Length charges already reserve
the possible increase for the earlier prefix.

[MergeTransfer](../RCompress/Formats/Zstd/Reverse/MergeTransfer.lean) checks equality at lengths 34 and 33, with a
terminal case at literal count zero and offset value
64 and an interior example at literal count one and
value one. These are local transducer witnesses. The
second predicted value may be impossible to transmit
for a particular history.

[UTransferStudy](../UTransferStudy.lean) uses 5,184 combinations per context. All 13
contexts meet the minimum, with an observed range of
nine to 21 bits. These extrema describe the sweep only.
Reproduce [UTransfer](Data/UTransfer.csv) with `lake exe UTransferStudy | cmp - Research/Data/UTransfer.csv`.
