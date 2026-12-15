# A sharp loss family for slot-price training

The [small grid](PrefixCapacityPass.md) had at most
one bit of error after capacity filling. That result
does not extend across scales. For every depth b ≥ 3,
let m = 2^(b−2) and M = 2m−1. Use this ordered
histogram of b+1 positive entries.

1. Begin with weights 1 and M.
2. For depths 2 through b−1 append their slot counts
   2^(b−d) in order.
3. Append one more weight two.

[BidComb](../RCompress/Experiments/BidComb.lean)
checks the domain and maximum weight. The first
feasible price is p = 4M. At p−1 and p, the final
b−1 entries use precisely their listed depths and
the repeated final depth b−1. Those leaves occupy
2m slots. The weight-one leaf has depth b. Only
the weight-M leaf changes, from depth one to two.
[CombThreshold](../RCompress/Cost/CombThreshold.lean)
proves these identities from the individual thresholds.

## How the loss occurs

At p−1 the book requires 4m+1 slots, exceeding
capacity by one. At p it requires 3m+1, leaving
m−1 free. [CombChoices](../RCompress/Cost/CombChoices.lean)
proves the tie pass cannot restore the heavy leaf.
The [one-pass fill](../RCompress/Cost/CombFill.lean)
therefore consumes all remaining slack on the first
weight-one leaf, moving it from b to two. The rest of
the book stays fixed.

There is a better solution. Start from the overfull
depths. Lengthen the last weight-two leaf by one,
paying two bits and releasing the one missing slot.
To certify optimality use the overfull reference at
the transition price. Every feasible book pays at
least p/2^b extra bits. This quantity is strictly
above one and at most two. Integer costs force the
full two bits.

[CombOptimum](../RCompress/Cost/CombOptimum.lean)
derives the exact difference. The tested algorithm
pays M−b bits more than the optimum. [CombSharp](../RCompress/Cost/CombSharp.lean)
proves that for each positive q the ratio of error
to M exceeds (q−1)/q at b = 2q+6. Thus no uniformly
smaller constant can replace one in the multiplicative
coefficient of the maximum frequency. This statement
is about an additive loss guarantee across depths.
It is not a bound on a ratio of compressed sizes.

## Replay

`lake exe PSharpStudy` checks the actual construction
on [depths 3 through 32](Data/PSharp.csv) and compares
the exhibited optimum with package-merge. At b = 15
the candidate pays 81,916 bits against 65,548, a
loss of 16,368 with M = 16,383. Reversal still loses
16,356. The familiar depth-15 cap therefore allows
large absolute gaps on very short histograms.

These are weighted code prices. The examples above
the DEFLATE cap test a generic prefix algorithm.
Do not enable the shortcut on the strength of the
small grid. An inexpensive response to this failure
is to also inspect changes to the overfull reference.
Its one-slot deficit suggests trying a single leaf
lengthening before paying for full training.
