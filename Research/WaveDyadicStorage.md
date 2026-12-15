# Why a smaller alphabet may save no cell bits

## A negative packing result

The [minimum alphabet](WaveLagAlphabet.md) at jump level j
contains W−2^(j+1)+1 distinguishable values when the historical
lookup is live. If W is a power of two, 2^(j+1) is then at
most W/2. Thus the alphabet is still larger than W/2 and needs
the full R = log2 W bits. Subtracting one from a positive lag
already fits W possible values in R bits. A reduced alphabet
alone gives no fixed-cell payload saving here.

[DyadicStorage](../RCompress/Algorithms/Waves/DyadicStorage.lean) proves this for every live column and the zero-bit
interpretation of inactive levels. The total over all useful
history levels is

    R × ((R−1)(W−1) − (2^(R−1)−1)) bits.

This follows by summing the individual ages W−2^j−1. The
closed form uses truncated natural subtraction and also
handles widths one and two. It assumes all levels needed for
a full-depth planner. Fewer modes may need less storage.

## Choosing a layout

At W = 64 a full five-column rectangular history has 315
entries. The age-limited store needs 284, or 213 bytes under
bit-exact packing. At W = 32 it needs 109 entries or 545 bits.
Round once or per column according to layout. Count alignment,
ring cursors, age tests, current distances and DP state separately.
An array of native words may trade extra storage for fewer
extraction operations.

[WDyadStudy](../WDyadStudy.lean) sums level capacities directly and checks the formula
at 27 exponents through 128. The large rows are numerical tests
only. Reproduce [WDyad](Data/WDyad.csv) with `lake exe WDyadStudy | cmp - Research/Data/WDyad.csv`. A port using dyadic widths
may prefer a uniform bit layout. Non-dyadic widths should be
evaluated with the original alphabet theorem.
