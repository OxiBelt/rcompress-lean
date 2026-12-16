# Make sparse selection interchangeable with the list scan

## Complete the substitution

Tag the input with distinct positions. Build its
[sparse table](WavePreferenceTable.md) and apply
[ordinal restoration](WavePreferenceRestore.md).
Erasing the positions recovers the exact ordered
output of the underlying list implementation. [PreferenceSelect](../RCompress/Algorithms/Waves/PreferenceSelect.lean)
also proves that a size-based switch and optional
reduction of the compatible codes preserve the result.

The implementation keeps the simple list scan for
inputs at or below the chosen cutoff. No particular
threshold is implied by the proof. Choose it from
measurements of the appropriate workload in a later
implementation study. A very small table may yield
only collisions and provide no reduction in comparisons.

[HSelectStudy](../HSelectStudy.lean) exhausts four item types through input length
seven, including distinct witnesses tied on price.
Three moduli and three cutoffs give 196,605 full-list
comparisons. All agree on the original 43,180 retained
occurrences across the underlying inputs. Reproduce
[HSelect](Data/HSelect.csv) with `lake exe HSelectStudy | cmp - Research/Data/HSelect.csv`.
