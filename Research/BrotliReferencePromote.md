# Specialize a dictionary order for one context

[ContextEnvelope](../RCompress/Formats/Brotli/Reference/ContextEnvelope.lean) selects a binding by position, places it at the beginning and erases precisely that occurrence from the old list. Resolution of bindings commutes with this operation. The promoted list is a permutation, so capacities and per-binding validity survive even with repeated equal dictionaries.

Specialization touches at most 64 binding pairs, independent of the number of addressable words. It can reuse the prefix, word tables and recipes. A context identifier outside the specified range is excluded. Separate evidence is needed to use one specialization for several source contexts.

[LVTrimStudy](../LVTrimStudy.lean) records the checks in [LVTrim](Data/LVTrim.csv). Reproduce with `lake exe LVTrimStudy | cmp - Research/Data/LVTrim.csv`.
