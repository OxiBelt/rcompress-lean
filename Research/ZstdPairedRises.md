# The last visible increase is a complete index

## Encode a future in one integer

Let two equal rises occur at A and B, where the gap G=B−A
is at least A. For current count x and horizon h, keep the last
positive shift into [1,h], or zero if no future rise is visible.
If this shift k exceeds G, it must be B−x and both rises are
visible. The earlier one is k−G. For k ≤ G only one rise can
remain. This recovers every future increment.

[PairedRises](../RCompress/Formats/Zstd/Joint/PairedRises.lean) proves reconstruction, proves every k from zero through
min(h,B) has representative B−k, and proves distinction. For
j<k the signal for k changes between k−1 and k, while the
signal for j has already stopped. Thus no quotient preserving
the full future increment function can join two different
indices. Generating a key requires constant comparisons and
saturating arithmetic. There is no list of horizon entries.

## Checks and limits

[ZPairStudy](../ZPairStudy.lean) exercises (1,2), (3,8), (32,4096) and (128,32512)
at seven horizon settings each, including the boundary gaps.
It checks 256,382 input counts and 1,647,870 evaluations of
the resulting signals. Reproduce [ZPair](Data/ZPair.csv) with `lake exe ZPairStudy | cmp - Research/Data/ZPair.csv`.

The gap assumption prevents a first-only rise from mimicking
the last of a pair with both visible. The equal-height
assumption is essential when the same distance can come
from either threshold. The exceptional rise when leaving
zero is handled separately in the concrete fee models.
