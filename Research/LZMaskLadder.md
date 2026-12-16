# Build reusable skip masks by doubling

[MaskLadder](../RCompress/Algorithms/Waves/MaskLadder.lean) splits the witness interval at a, obtaining the concatenation
law for [covers](LZCoverMasks.md). Set b equal to a. The recurrence
starts at span one with the support mask P. Each new level with
old span a forms the bitwise OR of the previous word and its
right shift by a. The returned list is ordered by decreasing span.

Nine levels with spans 256 through one suffice for binary decisions
up to 511 positions. At width 258, independently byte-rounded
fields use at most 9×33 = 297 bytes before level metadata or word
alignment. Spans can be implicit constants. A port may stop early
when the support radius is shorter.

[JLevelsStudy](../JLevelsStudy.lean) compares every generated level with direct shift enumeration
across twelve widths and five masks. Reproduce [JLevels](Data/JLevels.csv) with `lake exe JLevelsStudy | cmp - Research/Data/JLevels.csv`.
The work columns count shifts excluding zero and ignore the width
in machine words. Construction may dominate on small inputs or when
every current row passes the mask test.
