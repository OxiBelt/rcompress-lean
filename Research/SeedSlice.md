# Choose the nearest history boundary once

[EndSlice](../RCompress/Algorithms/Seeds/EndSlice.lean) returns a short or exact source unchanged, otherwise it extracts the final w elements. A relative position i translates to saturating subtraction of w from the source length followed by addition of i. Reversing these operations on a short history can make several indices coincide.

The nesting equation permits a caller that already knows both limits to extract once. Both cuts must refer to the same point in the stream. Inserting output between them changes that premise. A source larger than the window can still require copying w live bytes when a retained slice would keep an oversized owner alive.

[NEClipStudy](../Experiments/NEClipStudy.lean) enumerates ordered cut pairs, checks an out-of-range access at each first boundary and records maximum slice sizes in [NEClip](Data/NEClip.csv). Reproduce with `lake exe SeedStartStudy NEClip | cmp - Research/Data/NEClip.csv`.
