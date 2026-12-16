# The cost of crossing two marked widths

[CommandBarrier](../RCompress/Formats/Deflate/Coupled/CommandBarrier.lean) bounds the last marked position j for a program costing B.
With an earlier mark and at least one more slot following j, B is
at least three and

    j ≤ 6 + 6 (B − 3) + 90 floor((B − 3) / 8).

Charge six slots per bit. A long zero command can buy another
90 above the allowance of its first eight bits. The induction
separates the cases where one command covers both positive marks,
only the earlier mark, or neither. Marked positive slots cannot
be swallowed by long zero runs. Already at j = 187 this forces
B ≥ 19. The DEFLATE end marker is farther away at 256.

[KCBarrierStudy](../KCBarrierStudy.lean) inserts three direct ones around two long zero commands
whose lengths sum to 255. [KCBarrier](Data/KCBarrier.csv) keeps all valid placements,
including duplicates of the same literal position. The lower
bound applies to other alphabets and counts as well. Reproduce with `lake exe KCBarrierStudy | cmp - Research/Data/KCBarrier.csv`.
