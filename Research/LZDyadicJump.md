# Choose the largest safe power-of-two jump

Visit the [interval ladder](LZMaskLadder.md) from largest to smallest.
Select the first span fitting the remaining input whose cover is
disjoint from the live mask. If no level qualifies, return zero.
[DyadicJump](../RCompress/Algorithms/Waves/DyadicJump.lean) proves maximality among the discrete spans and a bound for
general gaps. With n levels, any admissible skip below 2^n is
at most twice the selected length. The proof uses the fact that
a prefix of any safe interval is safe.

[JBestSkipStudy](../JBestSkipStudy.lean) computes the true prefix directly using repeated left shifts.
It checks the returned length against rounding the prefix down to
a power of two on eleven caps, with four ladder levels. For seven-bit
masks and cap fifteen the returned distances sum to 6,694 versus
10,822 for the full prefixes. Reproduce [JBestSkip](Data/JBestSkip.csv) with `lake exe JBestSkipStudy | cmp - Research/Data/JBestSkip.csv`.

One decision requires at most n level tests and can stop on the
first success. The approximation concerns skipped positions per
decision. It gives no approximation factor for total solver time.
