# Attain every cost with a legal direct program

Emit the initial seed when the stream needs one. Then issue
k copies and finish with 70−10k literal zeros. If k = 0, the
whole input is literal. [LearnedRunOptima](../RCompress/Formats/Deflate/Learned/LearnedRunOptima.lean) proves expansion by induction
over the overlapping copies with a nonempty zero history.

The model checks support, the one-byte requirement, copy count
and the period cost. The previously proved optimal schedule
construction supplies the actual legal execution. Use the
[bit-count identity](DeflateLearnedRunWeight.md) to obtain
the exact bit length. This joins validity and attainability
on the very same token sequence.

[JLongWitnessStudy](../JLongWitnessStudy.lean) constructs the task lists and compares the predicted
price against the binary-skip solver. Reproduce [JLongWitness](Data/JLongWitness.csv) with
`lake exe JLongWitnessStudy | cmp - Research/Data/JLongWitness.csv`. Copy-first placement is sufficient at this width. No
assumption about its optimality at narrow widths enters the
proof.
