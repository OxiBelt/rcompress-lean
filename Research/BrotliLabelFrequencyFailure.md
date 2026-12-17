# Two counterexamples to greedy frequency ordering

[FrequencyFailure](../RCompress/Formats/Brotli/Snapshots/Pages/FrequencyFailure.lean) obtains stamps 255, 221 and 153 from four-byte words beginning respectively with 65, 192 and 224 and continuing with three copies of 65. In the first example a page of eight copies of the second stamp is followed by three pages containing seven copies of the first and one of the third. The most frequent stamp occurs 21 times but never fills a page. Placing the second stamp first yields eight free entries.

The second example has pages of size 32. Two pages contain only the first stamp, one only the second and two contain 31 copies of the first plus one of the third. Keeping the first label and swapping the other two saves four bytes. The zero-width coverage stays at 64. The unpaged label row costs 40 bytes. All six orders add the same three representative bytes.

[MLBadStudy](../Experiments/MLBadStudy.lean) verifies all reordered lookups in [MLBad](Data/MLBad.csv). A row-specific optimum can therefore require reasoning about co-occurrence inside pages. Reproduce with `lake exe LabelMenuStudy MLBad | cmp - Research/Data/MLBad.csv`.
