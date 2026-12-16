# Attain the full seven-bit difference

Use four zero bytes and the two paths from
[the shortest raw example](DeflateLearnedRounding.md). The
literal zero now costs three bits, whereas the length-three
symbol and distance each cost one. The copy therefore saves
seven bits on its three bytes.

The bit bucket for positive byte size m consists of 8m−7
through 8m inclusive. [LearnedSeven](../RCompress/Formats/Deflate/Learned/LearnedSeven.lean) certifies both extreme positions
with a real header, a complete physical product and explicit
raw bytes. The shorter path loses when issue count is compared
after alignment. There is no need for an extra byte to select
the one-issue schedule.

[JSevenStudy](../JSevenStudy.lean) shifts two literal events in the histogram while retaining
eleven observations of the same copy. Reproduce [JSeven](Data/JSeven.csv) with
`lake exe JSevenStudy | cmp - Research/Data/JSeven.csv`. These histograms train candidate models. The concrete
codebook is validated separately by parsing its transmitted
fields. Placement inside the byte matters even with unchanged
body prices.
