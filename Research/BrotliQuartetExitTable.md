# A byte index into the transition alphabet

[TransferAddresses](../RCompress/Formats/Brotli/Segmentation/TransferAddresses.lean) compiles an array of 625 exit ranks and a separate array of 235 paired transitions. There are 1,095 logical payload bytes. The construction uses linear rank searches among the distinct entries. Once both arrays are retained, execution takes two dependent indexed reads. The paired counter functions can then be projected for either action.

Build the arrays together in a future port and validate them against all canonical codes before distributing constants. The rank order follows the enumerator and is internal to this algorithm. Changing the order of one array alone silently changes transitions. The footprint omits construction intermediates, alignment and runtime object headers.

[MFDenseStudy](../Experiments/MFDenseStudy.lean) records use counts and total logical reads per rank in [MFDense](Data/MFDense.csv). An implementation with significant dependent-load latency should also evaluate the flat layout. Reproduce with `lake exe BrotliTilesStudy MFDense | cmp - Research/Data/MFDense.csv`.
