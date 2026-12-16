# A closed size formula for the complete literal region

[PayloadExtent](../RCompress/Formats/Zstd/Templates/PayloadExtent.lean) uses a single stream below 1,024 regenerated symbols and four from there onward. Both sizes include their end markers, and four streams also include the jumps. Below 1,024 the largest packed region with a fresh tree is at most 526 bytes. Above that switch the packed region including the tree never exceeds the regenerated size.

Consequently the outer header width is predictable from n alone for this writer. This is a policy and a fit proof. A conforming reader must still handle other legal layout choices. In particular, short four-stream fields have their own admission rules.

[KPLayoutStudy](../KPLayoutStudy.lean) records both fresh and reuse header sizes and conservative charged maxima in [KPLayout](Data/KPLayout.csv). Reproduce with `lake exe KPLayoutStudy | cmp - Research/Data/KPLayout.csv`.
