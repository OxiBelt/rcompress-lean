# A price-only terminal search with an exact certificate

[PageOffer](../RCompress/Formats/Brotli/Snapshots/Order/PageOffer.lean) passes one split family to the guarded optimizer. After the query schedule returns a permutation, compute the price using the family's measured prior and terminal widths. The serialized row is not part of the result. The proof compares this offer against an arbitrary order using the physical cost equality.

The solver's low-level entry point expects a positive period and a row satisfying the outer guard. Its unconditional call-count bound does not by itself establish valid ordinals or safe resource use. The public installation path performs the size and support checks first.

[MQValidStudy](../Experiments/MQValidStudy.lean) independently emits each result, compares it with the guarded order routine and records both the lower bound and the old-order excess in [MQValid](Data/MQValid.csv). Reproduce with `lake exe ScreenOffersStudy MQValid | cmp - Research/Data/MQValid.csv`.
