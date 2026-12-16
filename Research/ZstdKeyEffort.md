# Pricing early exits and lane padding

## Two comparable loop organizations

A scalar candidate visits bytes until its first mismatch.
A [column scheme](ZstdKeySelect.md) first tests all active
candidates on one plane and compacts survivors. [KeyEffort](../RCompress/Formats/Zstd/Joint/KeyEffort.lean) proves
that both count exactly the sum of the pre-filter active
lengths. The bounds are the number of planes times either
the final matches or the original input count.

Give each plane batches of width w>0 packed without gaps
except for the final batch. Total used and idle lanes then
exceed the scalar count by at most w−1 per stage. This
assumes ideal compaction, excludes the cost of moving active
indices and ignores loop setup and short-vector penalties.

## Synthetic controls

[ZPlaneCostStudy](../ZPlaneCostStudy.lean) uses 257 candidates and query zero. With consecutive
values the low-to-high order takes 262 byte probes versus
1,284 in reverse. Shifting the values by 24 bits changes
those counts to 1,030 and 516. At width 16 these become
69 and 36 batches. A repeated four-value control keeps
65 complete hits and incurs 517 or 1,285 probes.
Reproduce [ZPlaneCost](Data/ZPlaneCost.csv) with `lake exe ZPlaneCostStudy | cmp - Research/Data/ZPlaneCost.csv`. These cases isolate placement
of discriminating bytes. They are not distributions fitted
to compressed payloads.
