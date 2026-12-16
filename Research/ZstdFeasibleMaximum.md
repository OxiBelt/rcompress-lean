# Project away two context dimensions

## Recover independence locally

At a fixed literal count l, the active conditions on the
other two coordinates are c>0 with l+3c ≤ i, and p<l.
The match and trailing-length sets now vary independently.
Filter their [shared price entries](ZstdSharedSamples.md)
separately and take a maximum on each side. If either
side is empty, no triple can fail at this l. Otherwise
the two selected entries combined with l are a legitimate
worst case.

[FeasibleMaximum](../RCompress/Formats/Zstd/Joint/FeasibleMaximum.lean) proves the maximum selector returns an attaining
element or certifies an empty list. It proves the projected
test equivalent to the full constrained comparison and
uses the single terminal decision below four bytes.

## Controls

[ZMaxStudy](../ZMaxStudy.lean) checks six signed credits for each of 980 pairs
and horizons and separately compares the complete test
against the [reduced direct product](ZstdFeasibleBasis.md).
All 5,880 credit checks agree. The preliminary checks can
settle 664 of the 980 order decisions before the factor
tables are needed. Of 374 successes, 78 exceed the
earlier box rule. Reproduce [ZMax](Data/ZMax.csv) with `lake exe ZMaxStudy | cmp - Research/Data/ZMax.csv`.

The simple implementation forms temporary filtered lists
and repeats the scans across literal positions. Probe
counts alone omit those costs. The positions permit a
second implementation that shares more work.
