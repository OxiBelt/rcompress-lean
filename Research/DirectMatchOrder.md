# When a coding offer can replace a match

## A replacement has three obligations

At the same source position both candidates must already be
legal edges. Equal length makes their successor coordinate
the same. The [two-sample test](DirectTwoSamples.md) compares
the effect on any schedule summary for positive match lengths
and distances. Coding requires its own relation. For every
suffix state and every offer of the incumbent, provide a
replacement offer with identical returned state and no
greater charge. The physical tag can change because the
replacement carries its own coding witness.

[MatchOrder](../RCompress/Algorithms/Waves/MatchOrder.lean) packages these as `Replaces`. It proves reflexivity,
transitivity and a same-successor extension law. For an
[additive tariff](DirectFixedTariff.md), simulation reduces to
a single scalar comparison. For a stateful tariff, `sim_iff`
assumes that the supplied state list really covers every
state. A smaller state restriction would need a reachability
proof. Nothing here compares the relative cost of preparing
the two offers.

## Negative evidence

[POrderMatchStudy](../POrderMatchStudy.lean) tests a synthetic two-state tariff with both
state-dependent and distance-dependent charges. Among 76,528
equal-length directions, 47,827 satisfy scheduling and 20,944
satisfy coding simulation. Only 9,997 satisfy both. Considering
only the initial false state would approve 5,296 additional
directions failing the second state. Reproduce [POrderMatch](Data/POrderMatch.csv) with `lake exe POrderMatchStudy | cmp - Research/Data/POrderMatch.csv`.
These failures concern the simulation contract. They do not
imply that a concrete compressed block actually realizes
the distinguishing state.
