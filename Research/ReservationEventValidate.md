# Move coded-output validation before mutation

[PendingCharge](../RCompress/Algorithms/Reservation/PendingCharge.lean) derives the size of a prepared command without requiring that every allocated slot be occupied. This licenses the existing validation-first operation on the new bank. It calculates output extent and progress from the instruction before appending potentially overlapping bytes. The equality includes unchanged state on failure or pause.

[OBAdvanceStudy](../Experiments/OBAdvanceStudy.lean) covers literal and echoed output around budget and packet boundaries in [OBAdvance](Data/OBAdvance.csv). The effect can still require parsing literals and resolving a word. No bound on CPU speculation, allocator calls or native execution time follows. Reproduce with `lake exe GrowthMeterStudy OBAdvance | cmp - Research/Data/OBAdvance.csv`.
