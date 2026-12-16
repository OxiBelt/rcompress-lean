# Coalescing stays inside the bounded match graph

## Why the longer match was already available

In the indexed candidate graph, keeping the copy edge
requires a legal match and a visit to the prior position
i−d in the bounded row at i. The visit does not depend
on match length. During a merge the new edge starts
at the first old position with the same distance. All
positions after the pair stay unchanged since the two
lengths add. The removed second visit is unnecessary.

[MergeGrammar](../RCompress/Formats/Zstd/Reverse/MergeGrammar.lean) separates these two obligations and reuses the
[expansion proof](ZstdMergeCopies.md) for legality.
The [unchanged maximum distance](ZstdMergeProgram.md)
also gives closure after history clipping. The proof
uses no assumption of complete match search. It applies
to this graph, which admits all legal lengths at visited
distances. An index returning just selected lengths
needs an independent closure proof.

[UGraphStudy](../UGraphStudy.lean) checks four sources, two slot counts, five depths
and two allowances. The distinct folded results equal
the normal paths in every case. Of 2,833 admitted paths
across the requests, 2,483 are fixed points. Reproduce
[UGraph](Data/UGraph.csv) with `lake exe UGraphStudy | cmp - Research/Data/UGraph.csv`. Scarce index visits still limit the
available parses and can alter the attainable frontier.
