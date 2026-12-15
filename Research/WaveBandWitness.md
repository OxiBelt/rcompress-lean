# Task reconstruction directly from tokens

## The second pass

The [folded price query](WaveBandProbes.md) returns the selected
cap but intentionally retains no path. [BandWitness](../RCompress/Algorithms/Waves/BandWitness.lean) revisits the tokens
at that cap and seeds the ordinary path table. The same fold
can seed price-labelled frontiers at every representative cap.
Only the input traversal changes. Look up the last row at the sum
of the token sizes. `single_eq` and `several_eq` identify these
solvers with their expanded references. `checked_eq` and `output`
lift the identities to admission and to the complete history
sweep. The input list of byte operations is now unnecessary
during both probing and schedule construction.

The path table still scales with output lengths. The result
can require one task per byte. Do not transfer price-only ring
bounds to path storage. On large traversals a consumer may
prefer a recorded split or recomputation strategy. Preserve
the preflight guard to bound work on untrusted lengths.

## Evidence

[WPickPathStudy](../WPickPathStudy.lean) compares 360 policy calls on six token families across
five widths. It also compares the complete labels and tasks of
the history frontiers for stage sum and stage peak separately.
The 186 selected plans contain 959 tasks. All 419 Pareto
witnesses agree in order as well as price. Reproduce [WPickPath](Data/WPickPath.csv)
with `lake exe WPickPathStudy | cmp - Research/Data/WPickPath.csv`. This chapter still uses expanded operands when
executing a selected path.
