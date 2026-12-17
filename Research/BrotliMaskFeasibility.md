# Deciding whether two masks can share a source

[MaskWitness](../RCompress/Formats/Brotli/Snapshots/MaskWitness.lean) defines feasibility by the existence of actual bytes producing the two lists under the independent scalar flag functions. For a nonempty word, check that the two heads agree with the incoming counters. Count initial false flags in the tails, require that recovered state to be among the deduplicated children, and continue recursively. The fuel is the prescribed length.

The heads depend only on the current state. The uncovered byte can be chosen from any class admitting the recovered child. This proves sufficiency without assuming that the two channels can choose unrelated bytes. The executable can stop as soon as the recovered child is absent. The proof accepts arbitrary bit lists and needs no text-encoding premise.

[MIRealStudy](../Experiments/MIRealStudy.lean) checks a direct image formed from 234,372 canonical input and state combinations against the full square of the two bit masks in [MIReal](Data/MIReal.csv). A separate malformed-length vector checks that unused suffix bits cannot pass unnoticed. Reproduce with `lake exe MaskLanguageStudy MIReal | cmp - Research/Data/MIReal.csv`.
