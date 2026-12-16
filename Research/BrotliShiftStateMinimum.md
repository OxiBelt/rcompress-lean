# Seventeen bits are necessary even for a yes or no answer

[MinimumMemory](../RCompress/Formats/Brotli/Scalars/MinimumMemory.lean) maps each mask to its fixed four-byte input pair and then to the proposed saved state. Equality of two saved states would force equal continuation answers on every three-byte test pair. The separating theorem turns that into identical masks. Counting the resulting injection proves the lower bound.

The proof allows arbitrary computation before and after the pause. It assumes exact deterministic answers with no retained input, side channel, or separately cached identity of the prefixes. It applies to ShiftAll. A fixed dictionary or an error-tolerant procedure would present a different problem. [LTLowerStudy](../LTLowerStudy.lean) supplies witnesses for explicit truncation strategies in [LTLower](Data/LTLower.csv). Reproduce with `lake exe LTLowerStudy | cmp - Research/Data/LTLower.csv`.
