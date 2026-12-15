# Fusing pressure into the placement cursors

## One extra value per direction

The existing forward legality cursor already knows the accumulated
header volume A. Keep a maximum P starting at zero. For the next
chunk of weight h and interrupted charge x, update

    A' = A+h
    P' = max(P,A',A+x).

The backward cursor knows the suffix volume D. With its maximum F
initially zero, update in reverse physical order

    D' = h+D
    F' = max(F,D'+x).

[PeakColumns](../RCompress/Formats/Container/PeakColumns.lean) proves these increments agree with the
[associative summaries](ContainerPeakSummary.md). Only the needed
half of each triple is computed. The existing header length projection
avoids building copies just to take their lengths. The compiler is
free to choose representation and allocation. No SIMD or instruction
throughput is assumed.

The candidate vector includes every refusal in its original slot.
`batch` proves equality even on source lists for which there is no
semantic writer guarantee. Correctness of the selected wire still
requires the original source hypotheses. Do not compact the pressure
columns independently or they can become misaligned.

## Work

`work` counts pressure-related row updates. Independent recomputation
traverses n rows for each of m admitted candidates. The two additional
maxima ride the existing scans for 2n updates. Strict reduction holds
exactly for a nonempty source with more than two admitted gaps. At a
single eligible gap separate evaluation can cost fewer pressure updates.
Pricing directory spans and filtering are shared costs outside this
comparison. The executable columns use linear intermediate storage.
A future implementation can retain one direction and produce the
other while emitting the reversed score vector.

[MScanStudy](../MScanStudy.lean) checks all slots, list order, the all-pairs frontier and both
visit counts over 36 inputs. In [MScan](Data/MScan.csv) mode two with 512 chunks
blocks 256 gaps and retains 95 survivors. Mode three with 512
chunks admits all 513 positions and retains 53. Reproduce with `lake exe MScanStudy | cmp - Research/Data/MScan.csv`.
