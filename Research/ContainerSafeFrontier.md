# The target-preserving execution frontier

## Scope and theorem

For a writable plain source assume that its original parsed execution
and finalization succeed under the specified policy, standard and
credit. Require the same explicit reference targets after inserting
the directory. The independent comparison in [SafeFrontier](../RCompress/Formats/Container/SafeFrontier.lean) uses a structurally
legal [arbitrary spelling](ContainerPlacedSpelling.md), fixed targets,
and an actual successful packet read at the full body cap.
It does not assume any threshold, continuation or dominance result.

`frontier` identifies the optimum cost set with the optimized planner's
output. The [combined gate](ContainerSemanticGaps.md) equates direct
execution checks with a position predicate independent of spelling.
The [dominance proof](ContainerSpellingDominance.md) then reduces
the expanded domain to one candidate per allowed gap. The resulting
subsequence still has the order needed for the linear Pareto scan.
`chosen` certifies every selected site on the emitted bytes, including
all packetizations, either early-check policy, mapped positions, visible
contents and unchanged credit.

## Reject a late filter

[NFrontStudy](../NFrontStudy.lean) checks every survivor against a separate all-pairs filter on
all qualified trials. It tries three metadata spellings at each of
160 structural gaps. Of the 480 attempted executions, 273 have both
fixed targets and successful reads. Across the 17 inputs the optimized
planner returns 68 survivors at 91 permitted gaps. Filtering only
after structural pruning loses eleven, including every answer on
five inputs. For instance in the multipart example, three of four
structural gaps qualify but the only nondominated safe site does
not survive the earlier structural comparison. Reproduce [NFront](Data/NFront.csv)
with `lake exe NFrontStudy | cmp - Research/Data/NFront.csv`.

Prevalidate the original parsed content once for the fixed execution
environment and run the two gates before comparing candidates.
The fixed-target condition intentionally excludes accidental aliases
and equivalent byte strings at different locations. The theorem
covers a mandatory directory, a final footer and a fixed source with
no pre-existing index. It does not assert a global optimum over all
possible encodings of an application's resources.
