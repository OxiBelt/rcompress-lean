# Joint encoder labels with coding context

## What a label preserves

Use a right-to-left transducer. Starting at its fixed end state,
prepending a token generates zero or more offers. Each offer
supplies a prior state, a tag needed to reconstruct the coding
decision and a nonnegative bit charge. A separate finish
function can reject a state or add an initial charge.
`Tariff.Encodes` in [DirectLabels](../RCompress/Algorithms/Waves/DirectLabels.lean) states the relation. The executable
list generator enumerates it exactly. The tags are kept in
token order even though the choices are generated backward.

Carry the code witness and the [direct suffix profile](DirectReverseTokens.md)
on the same label. A replacement must have identical coding
state, no more committed bits and a no-worse profile. Distinct
witnesses can satisfy these conditions in both directions.
`earlier` preserves the same incoming offer, and `lower`
compares completed prices. A finite product of alternatives
can still be large. No constant state bound is assumed.

## Negative result

An artificial two-state price schedule gives suffix [1] a
zero-cost encoding ending in state false and a one-unit option
ending in state true. Adding the earlier literal 0 costs ten
units from the former and zero from the latter. The minimum
closed total is one. Dropping the more expensive suffix first
leaves only ten. `lost` verifies the two-token example.
This is an adversarial cost model, independent of any wire claim.

[PModelStudy](../PModelStudy.lean) enumerates every zero-one literal input through length
nine. There are 29,524 encodings across 1,023 inputs. A
context-blind local choice loses on 968 inputs. Reproduce
[PModel](Data/PModel.csv) with `lake exe PModelStudy | cmp - Research/Data/PModel.csv`. Preserve the state key, or separately
prove a stronger equivalence for the particular code table.
