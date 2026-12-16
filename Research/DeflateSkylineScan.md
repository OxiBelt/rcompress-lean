# Carry lane and price extrema in opposite directions

At distance d, carry the greatest earlier lane capacity into the
right subtree or remaining tail. On the way back, recover the
smallest later fee. Keep d only when its lane count beats the
earlier maximum and its fee beats the later minimum. Each extreme
excludes the current cell itself.

[SkylineScan](../RCompress/Formats/Deflate/Learned/SkylineScan.lean) proves an exact split law. The left segment receives the
minimum of the outside right price and the right segment price.
The right segment receives the maximum of the outside left
capacity and the left segment capacity. Their answer lists can
be appended in order.

[JBridgeScanStudy](../JBridgeScanStudy.lean) tries three lane boundaries and six price boundaries at
every cut of each test list. Reproduce [JBridgeScan](Data/JBridgeScan.csv) with `lake exe JBridgeScanStudy | cmp - Research/Data/JBridgeScan.csv`. The
split equality holds for arbitrary lists. The interpretation as
a complete distance frontier also needs the strictly increasing
keys supplied by [compaction](DeflateSkylineSorted.md).
