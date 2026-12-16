# Exclude every obstructed optimum

## Eliminate a search dimension

[MergeFrontier](../RCompress/Formats/Zstd/Reverse/MergeFrontier.lean) uses two independent price domains. The original
allows every parse in the selected graph, every actual
repeat assignment and every rebasing and schedule.
The smaller domain requires normal parses and charges
the deterministic anchor prediction. Both retain the
same decoder objective.

The [emission theorem](ZstdMergeCharge.md) embeds the
smaller domain into the original. In the other direction,
coalesce any original parse and transport its existing
program and schedule using [operation preservation](ZstdMergeProgram.md).
The price can only decrease. If the parse was not normal
the byte decrease is strict. Thus even a tied efficient
parse cannot contain the forbidden adjacency.

## Preconditions

Require empty byte history, at most 131,072 input bytes,
distinct first two entering repeat slots, a free terminal
repeat state, stored literal policy and predefined tables.
The graph has to admit the coalesced parse. The complete
domain satisfies this condition. The price theorem is
independent of how the optimal parses are found.

[UFrontStudy](../UFrontStudy.lean) varies source, width and active distance cap.
Out of 3,006 legal within-cap parses, 2,492 are normal.
Their deterministic prices agree with optimization over
7,612 assignments. All 63 efficient parses are normal.
Reproduce the 49 distinct per-request frontier entries
through the aggregate ledger [UFront](Data/UFront.csv) with `lake exe UFrontStudy | cmp - Research/Data/UFront.csv`.

This removes alias branching, including the need to keep
multiple histories for a fixed path. Searching all parses
can still have exponential cost. The result alone gives
no speed comparison with the state-pruned joint solver.
