# A compact family of unused-symbol suffixes

[TailNormal](../RCompress/Formats/Zstd/Huffman/Reduction/TailNormal.lean) places k reserved cells, a single positive count m−r if needed, then r−k reserved cells. When all mass is reserved the insertion disappears. The family has at most r+1 positions and the same slot count for all k.

The four-slot example rejects two tempting policies. Always placing the positive count first or always placing it last can both lose. Enumerate all permitted positions when minimization matters. The legal table bound will keep this a small search.

[KOFormStudy](../KOFormStudy.lean) reports the minima and both rejected endpoint rules over 660 combinations in [KOForm](Data/KOForm.csv). Reproduce with `lake exe KOFormStudy | cmp - Research/Data/KOForm.csv`.
