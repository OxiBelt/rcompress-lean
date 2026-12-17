# Exactly one shared byte at an unaligned boundary

[CombinedTraffic](../RCompress/Formats/Brotli/Snapshots/Pages/CombinedTraffic.lean) applies integer division to the two adjacent byte-span expressions, retaining the offset modulo eight. If the boundary is byte aligned their spans are disjoint. Otherwise both include the byte touching that boundary. The first-page case reads one field with implicit previous value zero.

This accounting concerns logical consecutive bytes requested by the extractor. It omits load widening, register reuse and any cache traffic. The exact five-byte ceiling applies to the fifteen-bit endpoint domain. Wider exploratory inputs in the experiment use the general overlap law.

[MLStepsStudy](../Experiments/MLStepsStudy.lean) exhausts 4,096 successive page indices at each endpoint stride from zero through 32. The per-width saving in [MLSteps](Data/MLSteps.csv) depends on the common factors of the stride and eight. Reproduce with `lake exe LabelEndpointsStudy MLSteps | cmp - Research/Data/MLSteps.csv`.
