# A savings interval without inspecting transforms

[InspectionRange](../RCompress/Formats/Shared/Masks/InspectionRange.lean) computes the set of touched names once. For a proposed per-name fee, subtract the sum over the touched names from the sum over all binding occurrences. This difference equals the recursive duplicate charge exactly. Use the minimum of one and the array length for the lower fee, and the entire length for the upper fee.

The forecast takes two binding passes and two possible-name passes after membership construction, without reading action contents. Count those passes separately if comparing against a dispatcher that never forecasts. Fixed transform data can rule out some intermediate values. The sound interval is sufficient for a robust decision.

[MHRangeStudy](../Experiments/MHRangeStudy.lean) covers empty, singleton, two-entry, fifteen-entry and full 255-entry arrays at four name counts in [MHRange](Data/MHRange.csv). Its endpoint examples vary the first matching position while holding each array length fixed. Reproduce with `lake exe SharedReuseStudy MHRange | cmp - Research/Data/MHRange.csv`.
