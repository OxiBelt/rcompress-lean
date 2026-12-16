# Project a complete frontier onto any bucket

## Local selection with a global specification

The [single-step property](WavePreferenceKey.md)
extends through the full right fold. [PreferenceSlice](../RCompress/Algorithms/Waves/PreferenceSlice.lean) proves the
local frontier is the exact key projection of the
global one. Membership of a proposal is determined by
the result of its own bucket.

An insertion removes old proposals while preserving
the order of those it keeps. If the new proposal
survives it goes last. Thus the final list is a
subsequence of the reversed input. These two facts
supply the local and global obligations for stable
reconstruction.

[HFilterStudy](../HFilterStudy.lean) checks 30 combinations of list size and
modulus. At length 128 the largest input bucket falls
from 128 to four when using 41 possible keys, with
37 occupied. Reproduce [HFilter](Data/HFilter.csv) with `lake exe HFilterStudy | cmp - Research/Data/HFilter.csv`. The direct
slice implementation scans the input for each key and
serves as a specification, with no claim of efficient
construction.
