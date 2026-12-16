# Separate local tag tests from whole-search work

## Two different units

[DeferredStudy](../RCompress/Formats/Zstd/Reverse/DeferredStudy.lean) counts tests for a single visited state at each
token. The branching solver tests one value per literal
and four per copy before eliminating impossible aliases.
The deferred solver issues one offer. That offer can
inspect up to three pending records. Neither the number
of visited states nor the cost per offer is the same
in the two searches.

[UEffortStudy](../UEffortStudy.lean) therefore counts the full expansions and
retained labels at every nonterminal position on six
sources and two widths at depth three and allowance
nine. All twelve examples favor the deterministic
solver in generated and stored label counts. On the
last case at width eight, the peak drops from 2,083
to 300. Reproduce [UEffort](Data/UEffort.csv) with `lake exe UEffortStudy | cmp - Research/Data/UEffort.csv`.

## Limits

The two bound columns sum m(m−1) for each list of m
incoming proposals. These are worst-case comparison
counts from the list algorithm. They are not observed
branch or cycle counts. Retained totals sum across
all rows, including rows no longer live under ring
reuse. Smaller label counts on these examples do not
establish a universal ordering of the algorithms.
