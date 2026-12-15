# Checked run replay into an arbitrary consumer

## End-to-end path

[BandExecution](../RCompress/Algorithms/Waves/BandExecution.lean) checks the tokens before any expansion. It clamps the
history allowance by the supplied format limit, applies
[lag-aware scheduling](WaveDelaySearch.md), then feeds the
chosen maximal spelling directly through the bounded issue
consumer. This last operation uses the generic [run fold](WaveBandFolding.md).
Only an empty remaining task list and an empty unfinished
buffer return a sink result.

`executed` proves the final retained suffix and arbitrary
consumer state. `contract` identifies success with a valid
bounded expansion, existence of a physically schedulable plan
under the three limits and the scalar consumer result.
`accept` gives the byte version. `scalar` uses a positive-width
mode, full permitted window and a conservative fee allowance
of output credit times the selected mode price. The equivalence
covers every pending-byte ceiling, even zero. No extra output
is accepted on malformed sources.

## Operating assumptions

A caller can use the fold for a bounded incremental sink or
collect all bytes. An arbitrary sink has its own memory needs.
Price probes and final execution can regenerate the operand
runs. The selected schedule, original token input and path
reconstruction can still scale with the full work unit.
The prefix lag guarantee starts once that schedule is ready.
The current model requires byte-addressable backward references.
Restore a codec's own distance histories and dictionary rules
before presenting ordinary tokens to it.

## Checks

[WConsumeStudy](../WConsumeStudy.lean) compares two consumers, a count beginning at 19 and a
full byte collector. It varies output credits, history bounds,
fees and eight lag values. Of 8,960 tests, 3,080 pass source
and credit admission and 2,262 also meet the policy. All 256
fallback comparisons agree with the independent scalar result,
including 88 successful ones. Reproduce [WConsume](Data/WConsume.csv) with `lake exe WConsumeStudy | cmp - Research/Data/WConsume.csv`.
