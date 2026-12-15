# Checked archive planning and emission

## Research interface

[ArchiveSelection](../RCompress/Formats/Container/ArchiveSelection.lean) joins source validation, a single preflight execution, the
[semantic gap scan](ContainerSemanticGaps.md), the
[pressure planner](ContainerPeakPlanner.md) and direct emission.
Call `Transport.Writer.openSource` with the policy, standard,
credit and immutable list of ordinary pieces and padding. Keep the
returned `Prepared` object. Its type indexes the same source and
its proof identifies the exact menu. The interface accepts an index
into that menu, without trusting a caller-provided offset or span.
Use `Prepared.write` only for the points of interest.

1. Check each source chunk independently. Parsing the proposed
   encoded chunk must recover the supplied object, including raw
   header bytes. Padding uses a numeric width check. Refuse a
   pre-existing directory or footer.
2. Interpret the source content once and check finalization.
   Remember the resulting archive and remaining credit.
3. Compute all structural scores, filter by reference and channel
   conditions, then take the per-workload Pareto set.
4. Choose an index by workload constraints and render directly.
   Preserve the checked source, policy and external dictionary
   environment for the lifetime of the selection.

## Proofs and operational limits

`writable` and `source` justify preflight syntax. `ready` and
`opened` identify the source execution. `Prepared.available`
proves that the cost triples obtainable by successful writes are
**exactly** the independent [execution frontier](ContainerSafeFrontier.md).
`Prepared.sound` proves actual wire length, visible data, remaining
credit and the tight packet-cut bound. `Transport.chosen` also gives
the full physical resource and metadata relabeling. `out_of_range`
classifies invalid menu indices. The [alias fixture](ContainerAddressAlias.md)
has an additional theorem proving both file lengths are 82.

The menu can be empty, as for an empty source, without invalidating
the source pieces. Under these definitions a refused execution can
reflect a credit limit, a missing dictionary or an invalid body.
No detailed cause is inferred from this single outcome. The wire
family requires an inserted index and a final footer. A port with
a smaller body limit, different cost accounting, changed dictionary
lookup or a changed size-reporting rule must qualify that separately.

Validating all source chunks and decoding once can be expensive.
This prototype retains the original decoded archive and uses a
linear list menu with linear indexing. The comparative savings apply
to pricing and avoiding per-gap executions. They do not remove the
initial interpretation and do not bound full process memory.
Use independently bounded inputs and resource descriptors. Avoid
materializing very large padding and use checked address arithmetic.

## Reproduce

[NWriteStudy](../NWriteStudy.lean) checks ten source scenarios in both bit conventions and
tries the first unavailable index. In [NWrite](Data/NWrite.csv) status 0 means an
empty menu, 1 a selected file, 2 a source refusal and 3 an execution
refusal. All 118 emitted files decode under both early-check choices,
including the safe rewrite of the alias case. The 100-resource
workload has 51 survivors per convention. Reproduce with `lake exe NWriteStudy | cmp - Research/Data/NWrite.csv`.
