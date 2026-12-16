# A strict loss even after preserving all ties

## A different cause of loss

Use the following byte values in decimal.

    0 2 1 2 0 2 1 2 2 1 2 2 2 2 2

After four literals, consider these competing copy lists
in (distance, length) order.

| Parse | Copies | Explicit payload | Best tagged payload | Minimum issues |
| --- | --- | ---: | ---: | ---: |
| Low issue | (4,4) (7,3) (1,4) | 14 | 14 | 3 |
| Low size | (4,4) (3,4) (1,3) | 14 | 13 | 4 |

The low-size parse uses values 2, 3, 2. Its second
command has no literals and takes the preceding
distance minus one. The last command draws distance
one from the third slot. The explicit price comparison
already discards the parse on issues. Keeping every
equal-price representative cannot repair that choice.

## Exhaustion and scope

[OffsetTradeWitness](../RCompress/Formats/Zstd/Reverse/OffsetTradeWitness.lean) proves that attaining any 13-byte payload requires
an explicit price of at least 14 and a minimum of four
issues. A feasible explicit (14,3) strictly dominates
every such parse. The tagged (13,4) itself is efficient.
The fixed frame adds nine bytes. Plain costs at least
24 bytes including the frame. This also rules out a
plain escape as a remedy.

[YPostGapStudy](../YPostGapStudy.lean) checks 290 assignments over 84 parses. Three
parses survive explicit selection. Two discarded
parses reach 13 bytes. Reproduce [YPostGap](Data/YPostGap.csv) with `lake exe YPostGapStudy | cmp - Research/Data/YPostGap.csv`.
[Frame vectors](ZstdChoiceVectors.md) include this
source as case 6. The counterexample addresses
post-selection repricing. Earlier cost bounds that
allow for repeat discounts are a different policy.
