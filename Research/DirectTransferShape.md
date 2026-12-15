# Two charge levels and clipped occupancy slopes

## The parameter that matters

For positive length n and fixed width, history cap and distance,
let A(i) be the charge on entry occupancy i and U(i) the
resulting occupancy. Set D=min(w,d). The backward token
summary with empty suffix already gives the charge shape.
It is a lower constant through R and a higher constant
after R. The first interval may be empty. A(i) never decreases.

[TransferShape](../RCompress/Algorithms/Waves/TransferShape.lean) proves that for i and j with the same charge,

    U(i)+min(j,D) = U(j)+min(i,D).

In a free step both inputs are below D and occupancies
increase by n. After an opening, equal charges give equal
quotients. Subtract the two quotient and remainder equations.
The only change in their zero-based indices comes from the
different free amounts (D−i)₊ and (D−j)₊. The equation concerns
the [actual carry](DirectPeriodJump.md), not just the price.

## Directed tests

If replacement X has at least as large D as incumbent Y,
the occupancy difference Ux−Uy cannot decrease on a common
plateau. Testing the last position of a plateau of Y suffices.
Indeed, earlier charges of X can only improve. If charges tie
at an earlier point they also tie at the tested end, and the
slope comparison applies. Reverse the endpoint roles when
X has a smaller D. `fromEnd` and `fromStart` prove these
implications without enumerating occupancy within the proof.

[PShapeStudy](../PShapeStudy.lean) checks 8,283 transfers and 4,574,262 ordered occupancy
comparisons, including large arithmetic lengths. 3,609,946
comparisons have equal charges. Reproduce [PShape](Data/PShape.csv) with `lake exe PShapeStudy | cmp - Research/Data/PShape.csv`.
The tested K can differ from D. No saturation assumption is
used.
