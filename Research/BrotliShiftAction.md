# A modular action with an independent byte relation

[ScalarRelation](../RCompress/Formats/Brotli/Scalars/ScalarRelation.lean) defines Changes by relating the two images, independently of the decoder's byte update. Equality of the fixed fields and a single congruence determine the postimage by reconstruction. The same calculation proves that a move may reduce the displacement first.

Composition is unrestricted natural addition at this layer. Mapping that sum back to one wire parameter requires a further representability check. The 21-bit case will expose the gap. [LSActStudy](../LSActStudy.lean) reports the unreduced sum crossing the modulus separately from equality of the transformed bytes in [LSAct](Data/LSAct.csv). Reproduce with `lake exe LSActStudy | cmp - Research/Data/LSAct.csv`.
