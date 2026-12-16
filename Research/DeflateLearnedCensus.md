# Interpret Boolean probe plans on real proposals

At position i collect the edges of a single size n. Every edge
reads the same suffix at i+n. Its local predicate tests the history
allowance and whether the learned quote is positive. The shared
predicate tests that suffix for nonemptiness. [LearnedCensus](../RCompress/Formats/Deflate/Learned/LearnedCensus.lean) identifies the
conjunction of these bits with nonempty proposal production.

Run the decision procedure once for a group. Emit active edge
results in their original order. This ordering is essential for
ties. If the original traversal interleaves lengths, partitioning
them and concatenating entire groups can change tie order. Keep
the original positions or prove a separate reordering result.

[JCensusStudy](../JCensusStudy.lean) reconstructs real groups on three sources and five books.
It checks each output list against the guarded tariff. Reproduce
[JCensus](Data/JCensus.csv) with `lake exe JCensusStudy | cmp - Research/Data/JCensus.csv`. The Lean filtering specification can evaluate
a pure output function repeatedly. The query counts refer to the
decision path when the group result is cached once.
