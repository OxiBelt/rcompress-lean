# Direct indices for all three header meters

## Where the initial charge matters

Use the [paired signal](ZstdPairedRises.md) at all positive
counts. At zero the raw meter still uses that signal.
The sequence meter has a 33-bit rise after one step. Any
positive horizon distinguishes it from an ordinary signal.
A uniform pool has an eight-bit rise after one step. Up to
horizon 31 this looks exactly like an ordinary single rise.
At 32 the second rise gives a total of sixteen. Ordinary
pairs can only have one visible increase so early.

[ExactKeys](../RCompress/Formats/Zstd/Joint/ExactKeys.lean) implements these distinctions with an optional distance.
The `none` case is the exceptional initial count. For every
admissible future the reconstructed curve is the increment
above the current amount. Conversely different reachable
indices have different curves. This proves constant-size
equality of normalized fee functions without enumerating
events or prefixes. Keep current fees in the additive ledger.

## Checks

[ZKeysStudy](../ZKeysStudy.lean) ranges over 14 counts, twelve horizons and three meters.
It compares direct index equality with [the two-margin test](ZstdHeaderResiduals.md).
Of 7,056 pairs, 2,756 share an index. Another 1,068 pairs have
equal fees at the origin but necessarily diverge within the
chosen horizon. Reproduce [ZKeys](Data/ZKeys.csv) with `lake exe ZKeysStudy | cmp - Research/Data/ZKeys.csv`. These keys classify
header increments. They cannot replace the literal-length
entropy classes or decoder continuation state.
