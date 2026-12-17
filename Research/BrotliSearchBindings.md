# Bound all initial lookups in context order

[OrderedSearch](../RCompress/Formats/Shared/Search/OrderedSearch.lean) uses a separate ordered list for each base length. Stopping at a matching dictionary is safe within that length. Other lengths may still improve the packed payload. The work equation sums the charged prefix in each ordered list and bounds it by the full sum over all lists.

The experiment in [LXStack](Data/LXStack.csv) from [LXStackStudy](../Experiments/LXStackStudy.lean) exercises the aggregate offset with a distinct inert leading byte per dictionary. The last query can address a slot after 63 complete rank banks without flattening them. Reproduce with `lake exe BrotliLengthsStudy LXStack | cmp - Research/Data/LXStack.csv`.
