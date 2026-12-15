# Discarding whole match intervals

## Move the decision before expansion

A span records distance d and every matching length in [l,h].
For a replacement span X to cover Y, require containment,
no higher distance charge, first-period capacity at least as
large and steady capacity no worse after clipping at Y.hi.
The [capacity tests](DirectGraphEnvelope.md) then hold at
every length in the old span. The previous [exact two-sample
comparison](DirectTwoSamples.md) can accept extra individual
lengths, but testing all of them can require much more work.

[SpanFilter](../RCompress/Algorithms/Waves/SpanFilter.lean) proves transitivity by shortening the first comparison
to the height of the final interval. A consistent distance
ranking means that ordering two distances by the supplied
key orders every actual equal-length copy charge the same
way. This property needs proof per tariff. It does not follow
from monotonicity of a single length band alone. The selection
first removes inadmissible history distances, then prunes
and only then enumerates individual lengths. The literal edge
remains independent.

## Evidence and scope

[PSpanStudy](../PSpanStudy.lean) uses a logarithmic distance key on four sources with
twelve width and allowance combinations apiece. It checks
coverage of every original span and membership of every
retained edge. Across 15,667 admitted spans, 6,818 remain.
Expanded candidates fall from 348,185 to 162,836. The model
counts 33,032 directional span comparisons. The reductions
occur at 1,751 source positions. The source with no matches
saves nothing. Reproduce [PSpan](Data/PSpan.csv) with `lake exe PSpanStudy | cmp - Research/Data/PSpan.csv`. These are counts
for the span stage. Search quality still needs the graph-level
simulation and the real tariff proof.
