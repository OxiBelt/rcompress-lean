# Universal dominance and literal obstructions

## Can either side be strengthened?

The [two-probe criterion](DirectTwoSamples.md) checks a
lexicographic order on carries. Each positive-distance copy
at positive width produces a valid occupancy. A better
terminal carry gives no greater cost under every good suffix
profile, by the one-issue gap. Conversely, take the [backward
summary](DirectReverseCarry.md) of a literal continuation.
If dominance holds for every good profile, evaluation at
each incoming occupancy gives no greater cost on this word.
The [literal distinguishing theorem](DirectOrder.md) then
forces the carry order itself.

`strongest` and `literal` in [TransferEquivalence](../RCompress/Algorithms/Waves/TransferEquivalence.lean) give both equivalences.
More constrained graph contexts may admit additional safe
choices. The universal criterion needs no knowledge of which
incoming occupancy or suffix will occur. A different coding
state or a higher bit price still requires independent
consideration.

## Counterexample search

[PEquivStudy](../PEquivStudy.lean) compares the test with all room thresholds at one
positive suffix price, including a room-zero profile. The
45,535 cases have a total threshold domain of 779,625.
Each of the 17,718 rejected directions has a concrete
incoming occupancy and a literal suffix exposing a loss.
For the first bad occupancy selected in order, 8,955 already
show a count penalty and 8,763 need a nonempty suffix.
Reproduce [PEquiv](Data/PEquiv.csv) with `lake exe PEquivStudy | cmp - Research/Data/PEquiv.csv`. The program searches for one
witness per failure and does not assert shortest witnesses.
