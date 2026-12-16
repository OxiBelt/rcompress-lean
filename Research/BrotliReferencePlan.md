# One command, no literals and a chosen distance

[CommandTail](../RCompress/Formats/Brotli/Reference/CommandTail.lean) concatenates the length tail for the zero-insert command with the inverse distance's extra value. Neither singleton code requires a body traversal bit. The grammar still consumes any required extra fields. Their order matters even when one field is empty.

In particular the base length is the dictionary word length before transformation. A front end that writes the post-transform size as the copy length can select a different static dictionary region.

[LUPlanStudy](../LUPlanStudy.lean) records the checks in [LUPlan](Data/LUPlan.csv). Reproduce with `lake exe LUPlanStudy | cmp - Research/Data/LUPlan.csv`.
