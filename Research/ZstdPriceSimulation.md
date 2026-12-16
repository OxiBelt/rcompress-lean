# Preserve deferred prices at every token transition

## Reduce immediately

Start with a valid pattern. Compute the original
[reverse payment](ZstdDeferredLedger.md) and the
compact transition. Normalize its next pattern and
add the extra payment to the charged amount. [PriceSimulation](../RCompress/Formats/Zstd/Reverse/PriceSimulation.lean)
proves this is valid on both literal and copy steps.
Every remaining price is evaluated with the appropriate
inherited literal count and moving history.

The paid portion is essential. A reduction can remove
an entry or turn a nonterminal flag into a terminal
flag. Forgetting the payment would undercharge that
parse on every later extension.

[IStepStudy](../IStepStudy.lean) exercises three five-distance alphabets, with
14,707 updates on each. The number paying additional
charges varies from 3,392 to 11,600. All 264,726
comparisons including the earlier payments agree.
Reproduce [IStep](Data/IStep.csv) with `lake exe IStepStudy | cmp - Research/Data/IStep.csv`. The new transition has
extra normalization work. Any benefit depends on how
many future candidates become comparable.
