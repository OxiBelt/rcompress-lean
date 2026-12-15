# Every rejection has a legal same-source witness

## Realize the abstract context

Start with a preset of c zeros covering both distances.
For a failed replacement, use the occupancy i and literal
suffix length k from the [literal obstruction](DirectTransferEquivalence.md).
Emit i zero literals, the proposed match and k more zeros.
Do the same with the incumbent distance. Both copies are
legal with the same bytes by the overlapping source rule.

The initial i literals fit a single direct issue and leave
occupancy i. Charging that first issue commutes with the
continuation scan. Consequently the strict loss detected
on abstract carries also holds for actual direct counts.
`obstruction` in [TransferWitness](../RCompress/Algorithms/Waves/TransferWitness.lean) proves existence on every legal
instance with both distances covered. This is a universal
replacement obstruction. A particular source with less
available history or different coding states can have fewer
possible contexts.

## Checks

[PBadStudy](../PBadStudy.lean) obtains a failing occupancy from the [two samples](DirectTwoSamples.md),
then adds zero literals to the right if a count loss is
already visible, or fills the remaining space in the better
carry otherwise. On 24,120 directed comparisons of distances
and lengths within DEFLATE token limits, all 8,915 rejected
directions yielded equal scalar output and different direct
task counts. At most 31 surrounding literal bytes were used.
Reproduce [PBad](Data/PBad.csv) with `lake exe PBadStudy | cmp - Research/Data/PBad.csv`. This test is at the token
interface and uses preset history. It makes no assertion
that bit costs also tie.
