# Unequal mask limits under one dictionary order

[LegalPage](../RCompress/Formats/Shared/Masks/LegalPage.lean) describes a prepared page by the existence of a limit producing its actual arrays for its own dictionary. An aligned page list projects to the original dictionary list in order and contains only legal pages. This weaker synchronization requirement allows storage sharing while preserving every logical occurrence.

A lookup either stays inside the first dictionary or subtracts its capacity and continues on the aligned remainder. The limit is irrelevant to output correctness. Promotion erases by position and prepends the selected occurrence. Replacing duplicate bindings by a single dictionary would change every later address, even if the duplicated words were identical.

[MHValidStudy](../Experiments/MHValidStudy.lean) rotates the limits and promotes each occurrence independently in [MHValid](Data/MHValid.csv). Keep a separate immutable word source and per-binding transforms in a port. Limits control computation and storage only. Reproduce with `lake exe SharedPoolStudy MHValid | cmp - Research/Data/MHValid.csv`.
