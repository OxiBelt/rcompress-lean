# Exhibit a false replacement below saturation

Start with three prior zeros and encode four more. The book
accepts a literal path and three single-copy alternatives.
The third distance has a shorter code. Its rebased transfer
needs two issues at width four and allowance four. The first
two distances can each complete in one issue.

[LearnedUnsupportedOrder](../RCompress/Formats/Deflate/Learned/LearnedUnsupportedOrder.lean) checks the header, full path list, restricted path list
and both physical products. Premature pruning changes the bit
frontier from (135,1) and (134,2) to (140,1) and (134,2).
The byte frontier changes from (17,1) to (18,1) and (17,2).
The latter pair set leaves neither a byte-free nor an issue-free
way to recover the missing alternative.

[JMissStudy](../JMissStudy.lean) varies the allowance and verifies the discovered header
against training. Reproduce [JMiss](Data/JMiss.csv) with `lake exe JMissStudy | cmp - Research/Data/JMiss.csv`. The failure is
a counterexample to ignoring the guard. It is retained separately
from the executable selector.
