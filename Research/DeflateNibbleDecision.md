# An adaptive two-read classifier

[NibbleDecision](../RCompress/Formats/Deflate/Coupled/NibbleDecision.lean) gives a decision model with an initial index and a
response function. The response may give the answer immediately
or choose any second index and any function of the second
value. The family includes trees that query a position twice.

The concrete tree factors the three-argument classifier, so the
two use the same arithmetic on each reached branch. The cost
counts byte observations only. It excludes the subsequent
header comparison, input-length checks, branches and arithmetic.
The neighboring address depends on the middle field, so this
strategy can require two dependent rounds.

[KNAdaptiveStudy](../KNAdaptiveStudy.lean) exports depths and second addresses in [KNAdaptive](Data/KNAdaptive.csv). Four
suffix tests exercise independence from the payload. The
theorem quantifies over every suffix. Reproduce with `lake exe KNAdaptiveStudy | cmp - Research/Data/KNAdaptive.csv`.
