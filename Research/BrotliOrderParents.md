# Reconstruction by one recorded label

[WitnessOrder](../RCompress/Formats/Brotli/Snapshots/Order/WitnessOrder.lean) follows a chain of strict mask decreases. At each step the selected label belongs to the current set. The rest of the witness equals the one at the address obtained by clearing that label. This justifies using a single recorded label along with the numerical score.

For a full n-label assignment reserve n steps and stop earlier on a zero mask. Missing or stale pointers invalidate the reconstruction hypothesis. Validate persisted tables or rebuild them from the price function. The reference includes empty and singleton cases.

[MMTraceStudy](../Experiments/MMTraceStudy.lean) extracts only the first labels and then follows those pointers for every mask at three price parameters. It retains the truncated-witness negative control in [MMTrace](Data/MMTrace.csv). Reproduce with `lake exe OrderLinksStudy MMTrace | cmp - Research/Data/MMTrace.csv`.
