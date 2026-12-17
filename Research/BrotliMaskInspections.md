# An exact count of avoided predicate checks

[InspectionBill](../RCompress/Formats/Shared/Masks/InspectionBill.lean) stops a logical scan at the first whole-word action. A failed scan tests every entry. Sum this work once per distinct referenced name and charge the remaining occurrences as avoidable repetitions. An induction over the name range accounts for exactly one new charge when a previously absent key is inserted.

This test count excludes building the membership and output arrays, looking up groups and allocating pages. A first-entry hit can make grouping unprofitable even when many names repeat. With no repeated names the avoided predicate count is zero regardless of array lengths.

[MHInspectStudy](../Experiments/MHInspectStudy.lean) selects first positions 0, 1, 127 and 254 and uses 255 as the absent-hit marker. The data in [MHInspect](Data/MHInspect.csv) compare the scan counts with the independent formula for equal-width lists. Reproduce with `lake exe SharedReuseStudy MHInspect | cmp - Research/Data/MHInspect.csv`.
