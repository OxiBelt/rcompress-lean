# Recognize exactly when an anchor step is tight

## The equality case matters

A lower price is only a filter unless one can realize
it. Begin a step with the exact anchor. At positive
distance the predicted value is valid and follows the
move-to-front update except in the following case.

* No literals precede the copy.
* The requested distance equals the first slot.
* The second slot differs from the first.

The prediction assumes a duplicate slot and costs
value one. The actual zero-literal use of value one
takes the second slot. The obstruction is therefore
local but can invalidate a whole speculative trace.

[AnchorTight](../RCompress/Formats/Zstd/Reverse/AnchorTight.lean) also handles the converse. Equal prices do not
always imply equal values. Values two and three tie,
and the ordinary tariff also has a plateau at larger
codes. Above value three the only legal candidate for
this distance is explicit, which removes the larger
plateau ambiguity. When two and three tie at the
minimum both updates still give the same next anchor.
This holds for both final and nonfinal commands.

[YClearStudy](../YClearStudy.lean) checks 750 combinations for each of two literal
counts and two terminal statuses. Each zero-literal set
has 100 obstructions. There are 72 extra tied choices
across the four sets. Reproduce [YClear](Data/YClear.csv) with `lake exe YClearStudy | cmp - Research/Data/YClear.csv`.
