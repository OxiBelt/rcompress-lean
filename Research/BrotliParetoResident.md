# Bound aggregate reservation across a whole shared file

[ResidentTables](../RCompress/Formats/Shared/Search/Trade/ResidentTables.lean) constructs a data row for each length and binding in context order. Empty populations retain zero directory reservation. Each row carries its selected bill, so recording the charge needs no new optimization pass.

The aggregate bound uses 28 possible base lengths and 64 bindings. Repeated bindings can still retain independently constructed plans in this model. The bound addresses logical index reservations, with no charge for the original bytes, intermediate frontier computation, object overhead or code.

[MAStoreStudy](../Experiments/MAStoreStudy.lean) records the checks in [MAStore](Data/MAStore.csv). Reproduce with `lake exe BrotliInstallStudy MAStore | cmp - Research/Data/MAStore.csv`.
