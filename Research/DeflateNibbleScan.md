# Bound a tail-recursive pair reader

[NibbleScan](../RCompress/Formats/Deflate/Coupled/NibbleScan.lean) defines a recursive reader over the remaining byte list.
Check the first index before demanding output credit. A 15
there is legal even at zero credit. Check for a second-half
end before requiring two free positions. Otherwise two output
bytes are necessary and recursion proceeds with k − 2.

The associated `inspected` function follows the same conditions.
On success with m newly produced bytes the consumed input length
is exactly floor(m / 2) + 1. A prefilled output array keeps its
old size in the bound. The proof counts logical array elements.
It does not specify allocation strategy or generated stack frames.

[KNScanStudy](../KNScanStudy.lean) exercises credit from zero to above the required length.
[KNScan](Data/KNScan.csv) tracks append counts separately from initial buffer size. Reproduce with `lake exe KNScanStudy | cmp - Research/Data/KNScan.csv`.
