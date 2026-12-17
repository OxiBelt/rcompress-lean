# Preserve resource collection at every physical chunk

[ScheduledMachine](../RCompress/Formats/Container/Rolling/ScheduledMachine.lean) keeps the collection, dictionary bank and validation code unchanged. Padding passes through. A directory or footer checks the live channel before clearing it. A content chunk first resolves and executes its codec, then submits identical bytes to the resource and metadata checks.

Use the same ownership and key policy across the two machines. This step does not remove the collection itself. [OETransitionStudy](../Experiments/OETransitionStudy.lean) varies credit and key availability on annotated, hidden-dictionary and continued inputs in [OETransition](Data/OETransition.csv). It checks the complete collected state after each successful transition. Reproduce with `lake exe ChannelUnionStudy OETransition | cmp - Research/Data/OETransition.csv`.
