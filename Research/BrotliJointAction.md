# Update both transition summaries with one byte

[ProductAction](../RCompress/Formats/Brotli/Segmentation/ProductAction.lean) proves the two passes independently with the mixed-radix embedding theorem. The inner component changes first, then the outer component changes while preserving that result. Applying the lemma at each appended octet establishes the complete fold.

The common tag describes both operations' requests. Each destination digit already accounts for whether its walker would treat the new byte as a leader or as an outstanding follower. No alignment assumption on the incoming chunk is required.

[MCActStudy](../Experiments/MCActStudy.lean) records the checks in [MCAct](Data/MCAct.csv). Reproduce with `lake exe BrotliJointStudy MCAct | cmp - Research/Data/MCAct.csv`.
