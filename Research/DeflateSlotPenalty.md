# An unbounded support-change penalty with depth 15

The [slot certificate](PrefixSlotPrice.md) gives a
counterexample to bounding the price of a new symbol
by a constant depending only on the depth cap. The
alphabet uses DEFLATE positions. For now compare
literal/length charges only.

## Weights and reference depths

Fix any positive integer k. Assign literals i from 0
through 13 the reference depth i+1 and frequency
k × 2^(14−i). Assign 284 depth 15 and frequency k.
The total reference mass of these positions is 32,767
slots. The corresponding bit charge is 65,519k.
Add one end marker, 256, at depth 15. Consider one
more event, either a second kind of use of 284 or a
new 285 at depth 15.

[SurplusHistogram](../RCompress/Spec/SurplusHistogram.lean)
proves every reference depth minimizes its individual
augmented charge at λ = 2k. The first fourteen
frequencies equal k times their slot counts. At depth
15 all frequencies are at most 2k, including k+1 in
the merged case.

Both reference prices are 65,519k+30. The merged
case fills exactly 32,768 slots. The other needs
32,769. [OneSlotGap](../RCompress/Cost/OneSlotGap.lean)
therefore gives these lower bounds against **all**
competing data codebooks with the required support,
even those offering unused symbols.

| Extra event | Minimum weighted literal/length cost |
|---|---:|
| Use 284 | 65,519k + 30 |
| Use 285 | 65,521k + 30 |

[ScaledBooks](../RCompress/Experiments/ScaledBooks.lean)
attains both. For 285, increase the width of literal
13 from 14 to 15. It costs exactly 2k extra bits.
Both complete books are writable. Both have the
same one-bit distance code for distance one.
[SupportSeparation](../RCompress/Cost/SupportSeparation.lean)
proves that the difference exceeds any fixed charge,
including the five extra bits of the alternate.

## Checks

`lake exe DScaleStudy` compares these books against
package-merge on 286-bin histograms for [15 scales](Data/DScale.csv)
through 2^128. Both optima agree at every scale.
The harness emits and rereads exact headers. The
hand-constructed headers are both 171 bits. The
trainer with 286 supplied positions gave 177 and
171 bits. It includes a trailing zero at 285 in
the merged case. Literal price ties do not determine
header price. Count trimming is a separate decision.

The experiments operate on frequency tables, without
allocating the corresponding messages. The proof is
parametric and uses natural numbers. For a port, the
construction is useful as a compressed workload for
testing integer width, price deltas, and the distinction
between reusing an existing leaf and opening a new one.
It should not be treated as a throughput distribution
or a recommendation to use the optional spelling.
