# The scheduler recovers the entire fourteen-byte gap

[LookaheadWitness](../RCompress/Formats/Zstd/Templates/Schedule/LookaheadWitness.lean) proves the route result by reducing the two real jobs, then invoking the functional solver equality. The final frame is exactly the known 74-byte wire from the [local tie](ZstdTemplateTie.md), saving fourteen over raw. Both input chunks force the same origin.

For any proposed fixed origin, if neither block by itself would justify installation over the selected plain price, paying once and reusing can beat two plain blocks by at most fourteen. The proof includes the raw or RLE price and is attained here.

[KQTieStudy](../KQTieStudy.lean) checks the neighborhood on both sides of each fee transition in [KQTie](Data/KQTie.csv). Reproduce with `lake exe KQTieStudy | cmp - Research/Data/KQTie.csv`.
