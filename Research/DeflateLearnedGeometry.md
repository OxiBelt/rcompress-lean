# Realize the sharp set at one history position

Arrange the history from oldest to newest as three zero bytes,
a run of ones and exactly w−1 zero bytes. Choose the length of
the ones so the entire history is 24,576 bytes. Request the
next three output bytes to be zero.

[LearnedGeometry](../RCompress/Formats/Deflate/Learned/LearnedGeometry.lean) proves near matches by extending a constant history, and the
isolated far match by reading the first three bytes. For a distance
in the gap, the first copied byte lies inside the run of ones,
except for the two partial matches next to the old zero prefix.
For those two the third byte exposes the mismatch.
The [overlap rule](https://www.rfc-editor.org/rfc/rfc1951.html#section-3.2.3)
permits distances one and two to read earlier output positions.

[JGeometryStudy](../JGeometryStudy.lean) directly addresses the concatenated byte array before
applying the supported-price filter. Reproduce [JGeometry](Data/JGeometry.csv) with
`lake exe JGeometryStudy | cmp - Research/Data/JGeometry.csv`. The construction concerns a single three-byte match
position and allows history from a preset or earlier output.
