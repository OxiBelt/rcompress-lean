# A verified bank of circular jump columns

## Structure

[CompactRings](../RCompress/Algorithms/Waves/CompactRings.lean) uses an indexed family of banks. At level j store a
[recent-value ring](WaveRelativeIndex.md) whose element has
the [minimum independent cell width](WaveLagAlphabet.md).
Its capacity is the [historical age cutoff](WaveRollingLimits.md).
At a terminal level emit the current fresh distance. Otherwise
read a previous half-jump if required, calculate the next
distance, store the clipped current value and continue.

At each step, the emitted distance must be the **fresh** one.
The stored representation is valid only as the second operand
of a later saturated sum. The code preserves the old column
until its corresponding query has been made. No absolute input
ordinal is part of the bank.

## Invariants

`Holds` relates each occupied cell to the independently defined
ancestor powers of the fixed operation stream. `next` discharges
the age and value hypotheses for an individual lookup. `counted`
proves the full step and `lookup` provides every element of
the output vector for a capped previous-position count.
`storage` and `allocated` give exact totals over levels.
In particular the [dyadic formula](WaveDyadicStorage.md)
applies directly.

For depth d the step computes d+1 current distances, with at
most d earlier-cell lookups and one attempted push per level.
A zero-capacity push writes no element. Keep cursors, output
columns, cost cells and temporary allocations separate from
the logical payload bits. Persistent arrays with aliases can
copy storage during updates. The theorem concerns the retained
state after an update.

## Reproduction

[WBankStudy](../WBankStudy.lean) builds full symbolic predecessor tables as the reference,
then compares the relative answers one position at a time.
The 280 runs vary widths, level limits and reference patterns.
At width 256 and depth eight the bank has 1,658 cells and
13,264 logical bits. Input length 1,145 forces multiple wraps.
Reproduce [WBank](Data/WBank.csv) with `lake exe WBankStudy | cmp - Research/Data/WBank.csv`.
