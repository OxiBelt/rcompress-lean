# Comparing unequal pending literal states

## A continuation-aware test

At coordinate i a suffix can absorb p more literals before
the preceding match, for 0 ≤ p ≤ i. For every such p evaluate
the pending [bit tariff](ZstdJointTariff.md), including the
p literal bytes and completed class. `exact` in [PendingPrices](../RCompress/Formats/Zstd/Joint/PendingPrices.lean) proves
the result is precisely `BitPath.key p ts` for any certified
transducer record.

Require both records to agree on whether the suffix has a
match. Otherwise the next preceding match would have a
different last-sequence rule. At each p compare the evaluated
labels using the previously proved [FSE gap](FSEGap.md).
The bit difference must cover the worst possible future class
penalty. This test is a preorder and contains every comparison
permitted by the original identical-key rule. At the left
boundary it also implies an ordering of the final bit prices.

## Evidence

[ZPricesStudy](../ZPricesStudy.lean) tries 41,870 ordered pairs across four sources and
five hypothetical earlier literal limits. It checks evaluation
against fully grouped keys. The old order accepts 3,220 pairs,
the proposed one 19,740. On 655 comparisons an immediate
no-worse score can become worse after adding literals, including
48 strict reversals. The same pair can occur at several limits.
These are suffix-context probes, not a claim that one source
position supplies all contexts. Reproduce [ZPrices](Data/ZPrices.csv) with `lake exe ZPricesStudy | cmp - Research/Data/ZPrices.csv`.
The straightforward test evaluates up to i+1 labels per pair,
so search performance needs a separate comparison.
