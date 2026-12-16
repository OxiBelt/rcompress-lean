# A 2,229,248-byte lower bound for a wide static hit

[MinimumFile](../RCompress/Formats/Brotli/Reference/MinimumFile.lean) splits at 2,300,000 bytes, using the component bound below that value and the size itself above it. At equality every lower bound must be tight. The prefix plus all 64 binding capacities then leaves exactly the final slot beyond ordinary reach.

The second threshold is 769 bytes higher, the cost of a second full transform bank. Below that threshold all bindings must be full and their selected word and recipe components cannot each consume two full charges. The next step uses those facts to recover an earlier copy.

[LVMinimumStudy](../LVMinimumStudy.lean) records the checks in [LVMinimum](Data/LVMinimum.csv). Reproduce with `lake exe LVMinimumStudy | cmp - Research/Data/LVMinimum.csv`.
