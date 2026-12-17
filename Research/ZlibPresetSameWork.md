# Equal stopping points for direct and projected readers

[SameStoppingPoint](../RCompress/Formats/Zlib/Preset/SameStoppingPoint.lean) observes that reconstruction cannot create a conflict from an empty or singleton summary. Thus the proof of output equality supplies a conflict equivalence for every prefix. The general stopping theorem identifies the number of candidate calls. Counting successes on that common prefix and using the checksum-gate proof then identifies the positive counts.

The result assumes the same input order and concerns structurally admitted fallback tasks. A different index traversal can encounter a conflict earlier. The syntax and feasibility gates can terminate before either candidate reducer, which is a separate effect.

[NDCallsStudy](../Experiments/NDCallsStudy.lean) varies duplicate prefixes, early and late disagreements, failed candidates and credits. [NDCalls](Data/NDCalls.csv) records the counts for both implementations. Reproduce with `lake exe ProjectFeeStudy NDCalls | cmp - Research/Data/NDCalls.csv`.
