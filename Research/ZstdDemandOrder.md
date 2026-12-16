# Two models decide history inclusion

## Inclusion without history enumeration

For x to replace y it must accept every history admitted by
y. An absent y has no obligation. Otherwise construct two
histories by retaining y's bound fields and filling every
other coordinate first with one, then two. If x admits both,
it cannot bind any free coordinate of y. Each fixed coordinate
is tested at its exact value. [DemandOrder](../RCompress/Formats/Zstd/Reverse/DemandOrder.lean) proves the characterization
without a finite bound on the repeat values.

A one-sample membership oracle cannot work in general.
Given any sample, the first field alone can be fixed to
that sample while another history is rejected. The two
probes are sufficient for this black-box strategy. Direct
symbolic field inspection is another constant-cost option.

The [reverse transition](ZstdDemandStep.md) preserves
coverage for the same prepended choice. This supplies
a way to compare different constraint records while
retaining the complete accepted domain.

## Checks

[YOrderStudy](../YOrderStudy.lean) compares both probes against enumeration over
domains of sizes three, four and five. Because those
domains include both fills and all literals in the
requirements, the tests are independently representative.
There are 67,190 ordered pairs and 2,811 inclusions.
The first fill alone admits 837 more. The 22,488 sampled
preimage transfers preserve all accepted comparisons.
Reproduce [YOrder](Data/YOrder.csv) with `lake exe YOrderStudy | cmp - Research/Data/YOrder.csv`.
