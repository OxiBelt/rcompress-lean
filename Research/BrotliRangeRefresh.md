# A moving support level for sequential periods

[CachedSpan](../RCompress/Formats/Brotli/Snapshots/Order/CachedSpan.lean) stores the current span width alongside its mask array. Readiness combines the supported period interval with the encoded array invariant. A period increment that stays inside the interval leaves both fields unchanged. The boundary case replaces the array by the verified ascending pass and doubles the stored span.

A caller must arrange consecutive periods or explicitly rebuild the needed scale. Arbitrary jumps and backward movement are not covered by the single-increment proof. The zero extension still gives exact masks for pages outside the current row.

[MRTwinStudy](../Experiments/MRTwinStudy.lean) refreshes the array across every unit, checks the span against integer logarithms and verifies all page positions plus two outside. See [MRTwin](Data/MRTwin.csv). Reproduce with `lake exe RangeMasksStudy MRTwin | cmp - Research/Data/MRTwin.csv`.
