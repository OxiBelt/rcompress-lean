# Support discovery with a strict insertion cap

[BoundedSupport](../RCompress/Formats/Brotli/Snapshots/BoundedSupport.lean) scans from left to right with a list of known stamps and a separate count of remaining free slots. A repeated value continues even when no capacity remains. Only a genuine insertion consumes a slot. The original reference stores new entries at the front, so its final rank order reverses discovery order.

With cap K the search examines at most K existing entries per stamp. Retained support fits K machine words. A separate rank pass is needed if earlier labels were based on the positions before prepending. The algorithm is useful as a bounded oracle and as a starting point for a fused scan.

[MKClipStudy](../Experiments/MKClipStudy.lean) checks all sequences through length seven over four values and six different caps in [MKClip](Data/MKClip.csv). It validates the duplicate order and the absent index immediately after the sequence on every success. Reproduce with `lake exe PaletteDiscoveryStudy MKClip | cmp - Research/Data/MKClip.csv`.
