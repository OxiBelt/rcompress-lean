# Determine the wide-issue cost from the first token

After the first token, an open issue with enough room for all
remaining output absorbs every subsequent literal. A copy starts
its own ten-issue chain and resets the carry to one. Induct over
the remaining expansion, maintaining used lanes plus remaining
output at most w.

[LearnedRunPosition](../RCompress/Formats/Deflate/Learned/LearnedRunPosition.lean) proves the formula on all nonempty paths with the stated
token types and width premise. The first copy is possible only
with suitable history. If an initial literal is mandatory, moving
the later copies does not change the cost at this width.

[JLongRoleStudy](../JLongRoleStudy.lean) varies the width, number of copies and initial literal
count on runs of 70 bytes. At width four all thirty tested
placements violate the wide-issue formula. At 64 some inputs
already agree even though the hypothesis is unavailable.
Reproduce [JLongRole](Data/JLongRole.csv) with `lake exe JLongRoleStudy | cmp - Research/Data/JLongRole.csv`. The negative cases motivate a
different count for partial waves.
