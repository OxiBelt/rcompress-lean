# Fifteen-symbol alphabets with a compact spelling

The [minimum menu](DeflateMinimumMenu.md) suggests a separate
execution path for dense local alphabets. [CachedPortfolio](../RCompress/Formats/Deflate/Coupled/CachedPortfolio.lean) numbers 242
windows by their first literal a. Each can represent the
inclusive byte range from a through a + 14. The remaining
four-bit code is the end marker.

Define the residual as the smaller of the distance to an
endpoint and the amount by which the larger zero gap exceeds
138. It vanishes exactly on 38 origins. Both endpoints of a
qualifying 15-value interval must lie in the 12-byte region.
The gaps between region components are too long for the
interval to cross, proving the converse.

[KCCacheStudy](../KCCacheStudy.lean) reports each origin's reachable positions and marks the
six selected representatives in [KCCache](Data/KCCache.csv). The next construction
uses the two unfilled bits of the late 94-bit block to align the
payload while preserving its single-byte storage optimum. Reproduce with `lake exe KCCacheStudy | cmp - Research/Data/KCCache.csv`.
