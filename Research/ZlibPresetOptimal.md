# Global minimality of a separating zlib file

[OptimalSeparator](../RCompress/Formats/Zlib/Preset/OptimalSeparator.lean) first identifies the exact size of the synthesized body plus header with the predicted threshold. Any shorter attempted witness lies strictly inside the proved agreement region. The length comparison includes padding and all wrapper fields. The constructor need not enumerate blocks or measure arbitrary bit strings.

There can be other files of the same minimum size. Reversing a pair can change which output checksum is attached while preserving length. The completeness result quantifies over files beginning with the same known valid header, with its preset flag set. It does not cover a caller-selected change of format.

[NABestStudy](../Experiments/NABestStudy.lean) builds in both directions and checks the transition across several input budgets for each case. [NABest](Data/NABest.csv) records the number of earlier allowances and generated orientations. Reproduce with `lake exe PresetWitnessStudy NABest | cmp - Research/Data/NABest.csv`.
