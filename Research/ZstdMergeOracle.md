# Enumerate the bounded frontier with deterministic tags

## Executable oracle

Use the [bounded graph closure](ZstdMergeGrammar.md)
and clip it to the selected history allowance. Enumerate
normal paths, price each using one anchor trace and
the minimum periodic direct schedule, then select a
Pareto frontier. [MergeOracle](../RCompress/Formats/Zstd/Reverse/MergeOracle.lean) proves the equivalence against
the original solver without assuming agreement of its
token or offset representatives.

Every admitted path gives a legally scheduled price.
A returned path reconstructs the original output by
direct replay. With a valid block size and distinct
entering first two repeat slots, the deterministic
offer has the charged physical size and satisfies the
group execution relation.

## Cost boundary

[UOracleStudy](../UOracleStudy.lean) compares starts (1,4,8) and (4,1,4). Across
60 requests, all 76 selected prices agree, including
the cases at depth zero. Reproduce [UOracle](Data/UOracle.csv) with `lake exe UOracleStudy | cmp - Research/Data/UOracle.csv`.
The second history tests a repeated third slot. Only
the first two slots must differ.

The independent path oracle materializes all possible
expansions before route filtering. One price per normal
parse removes the assignment product, while the number
of parses can still be exponential. Keep this version
as a small-input cross-check for a bounded-state planner.
