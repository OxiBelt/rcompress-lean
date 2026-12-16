# Lift local filtering through a dependent table

[Expansion](LZPriceGate.md) distributes over a token guard without
further assumptions. Pruning is harder. A property of the path may
be invisible to the row order. [GatedTable](../RCompress/Algorithms/Waves/GatedTable.lean) asks for a threshold matching
the path predicate on every viable row from the permitted start.
This is a substantive hypothesis. It avoids making claims about
fabricated rows or the interior of a preset dictionary.

Both incoming proposals and pruned rows are viable under the
readiness invariant. Convert the path predicate to the threshold
there, commute it with pruning using
[downward closure](LZDownwardSelection.md), and convert it back.
A fuel induction uses strict positive edge size to apply the induction
hypothesis to every read. Thus the optimized recurrence itself
constructs the filtered rows. No extra full table is needed.

[JFilteredStudy](../JFilteredStudy.lean) builds two separate tables on fifteen source bytes, varying
preset lengths, graph depth including zero and four books. It checks
array equality, including terminal states, against filtering the
reference. Reproduce [JFiltered](Data/JFiltered.csv) with `lake exe JFilteredStudy | cmp - Research/Data/JFiltered.csv`. The work inequality concerns
proposal counts and preference tests. It does not charge eligibility
lookups or a scan of a suffix whose first edge is disallowed.
