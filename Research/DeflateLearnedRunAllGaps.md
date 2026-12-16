# Attain the issue-gap ceiling for every nonscalar width

At k = 0 the formula reduces to ⌈N/w⌉. At k = 7 it equals
the original output length, since no spare literal can fill an
otherwise unavailable lane in the seven chains. [LearnedRunAllGaps](../RCompress/Formats/Deflate/Learned/LearnedRunAllGaps.lean) joins the
endpoint witnesses and the [absolute bound](DeflateLearnedIssueGap.md).
The two scores differ by seven bits but share the same stored size.
At width one their issue difference vanishes.

[JLongGapsStudy](../JLongGapsStudy.lean) asks the actual learned solver for the shortest unpadded
score and separately prunes to stored bytes. Reproduce [JLongGaps](Data/JLongGaps.csv)
with `lake exe JLongGapsStudy | cmp - Research/Data/JLongGaps.csv`. The highest possible difference is computed at the
same length and width as the candidate itself.

For an encoder optimizing a single byte-aligned final stream,
retain issue prices when applying the byte ceiling. This example
does not charge entropy decoding or literal dispatch. It isolates
the overlap-resolution component of the abstract decoder.
