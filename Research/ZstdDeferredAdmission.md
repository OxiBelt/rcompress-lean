# Match the complete assignment and schedule product

## Close the proof against the original grammar

Combine the [normal-domain projection](ZstdDeferredReduction.md)
with the [bounded closure theorem](ZstdMergeGrammar.md)
and the free-end assignment proof. [DeferredAdmission](../RCompress/Formats/Zstd/Reverse/DeferredAdmission.lean) obtains
equality with the physical frontier for the restricted
graph and with the [all-products oracle](ZstdChoiceOracle.md)
at full depth.

Assume positive issue width, at most 131,072 source
bytes, empty byte history and distinct first two repeat
slots. The selected offer realizes its charged payload
length. The direct replay uses the stated number of
issues and reconstructs the input. The result is for
predefined sequence tables and the stored literal
policy. It leaves the final repeat state unconstrained.

## Independent enumeration

[UAdmissionStudy](../UAdmissionStudy.lean) exhausts binary strings through seven bytes
at three widths. Full enumeration generates 328,235
parse, assignment and schedule combinations across
765 requests. They realize 5,751 distinct per-request
prices and 777 efficient prices. Both the branching
and deterministic algorithms agree on every efficient
price. Reproduce [UAdmission](Data/UAdmission.csv) with `lake exe UAdmissionStudy | cmp - Research/Data/UAdmission.csv`. The exhaustive
oracle is only intended for tractable instances.
