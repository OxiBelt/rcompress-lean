# Collapse the copy projection

## One run limit per literal position

Take the literal term at l and add the largest admissible
sequence-count term. If that projected set is empty, remove
l. Otherwise retain its charged amount with a strict run
limit p<l. The same copy maximizer works for every permitted
p, since l+3c ≤ i no longer references the run length.

[ContextLimits](../RCompress/Formats/Zstd/Joint/ContextLimits.lean) proves equality with the original [triple test](ZstdSharedSamples.md)
and that no more than one limit survives per literal term.
For the current meters, at most five limits require
examining at most three copy terms each. The resulting
constraint list can be sorted independently of the runs.

[ZLimitsStudy](../ZLimitsStudy.lean) checks 24 synthetic tables at eight horizons and
eight credit values, including empty projections, negative
differences, and coincident positions. All 1,536 results
match. At horizon 128 the original 338 candidate triples
become 206 candidate pairs after the collapse.
Reproduce [ZLimits](Data/ZLimits.csv) with `lake exe ZLimitsStudy | cmp - Research/Data/ZLimits.csv`. The numbers depend on this
diagnostic table population. The general proof allows
arbitrary positions and signed values.
