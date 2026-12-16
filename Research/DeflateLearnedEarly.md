# Prove early and late support tests equivalent on prices

Compose [local occupancy](DeflateLearnedLocal.md) with the general
[transition restriction](LZRestrictedTariff.md). [LearnedEarly](../RCompress/Formats/Deflate/Learned/LearnedEarly.lean) proves that
the two solvers cover the same route domain and applies exactness
of the Pareto characterization. For the empty result use optimal
direct scheduling to obtain a covering entry from any supported
route within the required history bound. Conversely each actual
entry explicitly supplies such a route.

[JEarlyStudy](../JEarlyStudy.lean) uses all eight-byte binary strings, five books and preset
lengths zero, one and four. The depth is three with width four and
allowance eight. Early and late search use the same graph. The
experiment checks price membership in both directions, replays
selected paths and counts matching token witnesses. There are 2,298
empty queries. Reproduce [JEarly](Data/JEarly.csv) with `lake exe JEarlyStudy | cmp - Research/Data/JEarly.csv`.

The equality of price sets alone permits different tie choices.
A downstream writer that depends on deterministic byte output needs
a stronger result. Neither price equality nor the observed ties imply
a reduction in the cost of expanding candidates.
