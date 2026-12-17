# What the optimization bank must remember

[DirectMasks](../RCompress/Formats/Brotli/Snapshots/Order/DirectMasks.lean) collects one requirement per preceding page, one final requirement and the physical number of positions in the final group. With a ready range level every mask comes from one or two bounded requests. The number of preceding masks determines the middle prize. Guarded preparation computes the same access path and per-mask charges as the full family.

Keep duplicate masks in the list, since they represent separate objective terms. Collapsing labels inside a page to a set does not authorize removing repeated pages. The last count is essential because rounding depends on the final number of positions even if the requirement mask never changes.

[MTMaskStudy](../Experiments/MTMaskStudy.lean) compares the compact descriptor to direct splitting and also tests periods longer than the row. See [MTMask](Data/MTMask.csv). Reproduce with `lake exe RootLoopStudy MTMask | cmp - Research/Data/MTMask.csv`.
