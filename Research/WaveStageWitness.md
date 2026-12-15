# A legal schedule at every useful stage budget

## Constructing the witness

Select the menu with maximum stage count R and width 2^R.
For an output length n select an integer budget s through
the [cutoff](WaveStageEnvelope.md). Below the cutoff take
m = n−B(R,s) issues. Concentrate the stage budget among them
using the [filling rule](WaveStagePotential.md). Give each issue
of depth j its full capacity of 2^j active lanes. These capacities
sum to exactly n, so every issue is nonempty. At the cutoff
switch to the minimum-count full-block and tail construction to
avoid overfilling the final partial issue.

[StageWitness](../RCompress/Algorithms/Waves/StageWitness.lean) proves both the allocation and the byte schedule. `emit`
converts depth assignments to valid ordered partitions of a unit
chain. `constructed` certifies exact price and schedule at each
budget. `replay` proves the same byte expansion as the reference
at every nonempty history. A distance-one program with no preset
and no prior output remains illegal unless its length is zero.

## Evidence and costs

The explicit witness generator spends work proportional to the
number of issues in the returned list. It needs no per-byte
optimization table. [WWitnessStudy](../WWitnessStudy.lean) checks every useful budget at 24
lengths through 258 for exponents zero through eight. It verifies
all outputs and both price coordinates. The maximum observed
number of mode changes is two. Reproduce [WWitness](Data/WWitness.csv) with `lake exe WWitnessStudy | cmp - Research/Data/WWitness.csv`.

Use the same construction as a reference when testing a compact
representation. The result concerns the direct dependency program.
A decoder using periodic broadcasts, byte replication or another
specialized instruction need not follow the doubling model.
