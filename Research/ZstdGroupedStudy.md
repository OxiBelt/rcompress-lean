# Certify a per-proposal overhead threshold

## An intentionally conservative model

Let n be positive input count, L the [list lower
bound](WaveFrontierOutputCost.md), F the actual full
tests for a chosen grouping and S the full ordinal
inspection budget. Set independent nonnegative weights
a and b on the two tests. Let e cover unmodeled map,
allocation, keying and traversal costs per proposal.
The comparison asks for

    aF + bS + en < aL.

[GroupedStudy](../RCompress/Formats/Zstd/Reverse/GroupedStudy.lean) gives the exact integer threshold for this strict
inequality. With saturated subtraction, compute
floor((aL+n−1−(aF+bS))/n). The threshold is exclusive.
A zero limit proves no advantage by this certificate.
It does not prove the actual list algorithm is cheaper.

## Cases with different outcomes

[HCompareStudy](../HCompareStudy.lean) checks the boundary at two weight ratios. With
equal test weights the 20-byte binary root with mode 4
has 2,997 proposals, 1,376 full comparisons and a
4,373-inspection budget. The strict limit is 2,995,
so e up to 2,994 works in the model. On the eight-byte
periodic case mode 2 has limit zero under equal weights.
Reproduce [HCompare](Data/HCompare.csv) with `lake exe HCompareStudy | cmp - Research/Data/HCompare.csv`.

The tariff weights are parameters. This analysis
does not establish hardware costs or a universal
bucket strategy.
