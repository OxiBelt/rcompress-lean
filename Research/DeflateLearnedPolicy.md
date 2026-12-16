# Deploy certified strategies on groups of six edges

[LearnedPolicy](../RCompress/Formats/Deflate/Learned/LearnedPolicy.lean) uses the [subset dispatcher](LZProbeDispatch.md) and
[physical group theorem](DeflateLearnedCensus.md). The chosen
policies work on arbitrary later groups of the same cardinality
as long as the edges are legal and have equal length. No sampling
assumption is required for output equality.

[JDeployStudy](../JDeployStudy.lean) trains and evaluates on six-edge groups of zero runs and
a run interrupted by a single byte. In case zero, book two,
H = 12 and A = 1, the selected peak is one and the sum nine.
In case one, book three, H = 4 and A = 1, the two efficient pairs
are (2,33) and (4,4). Reproduce [JDeploy](Data/JDeploy.csv) with `lake exe JDeployStudy | cmp - Research/Data/JDeploy.csv`. These are
in-sample workload scores. The test includes each chosen policy
in the ordered replay count.

Treating each fee bit as independent deliberately ignores sharing
between candidates. It is a useful conservative decision model
when keys correspond to separate queries. The same lower bound
cannot simply be transferred to a problem with known aliases.
