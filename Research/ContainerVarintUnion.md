# One word for partial, complete and failed fields

## Tag placement

A separate phase tag is avoidable when one buffer stores both the
input checkpoint and the final result. In the
[terminal representation](ContainerVarintTerminal.md) the most
significant one sits at a positive multiple of seven, no higher than 63.
Every [partial register](ContainerVarintStep.md) fits below 2^57. Put
it in the interval starting at 2^57 by adding that amount. All such
words have leading position 57. Zero is a dedicated failed status.
The partial test on trusted state is a right shift by 57 followed by
comparison with one.

In [VarintUnion](../RCompress/Formats/Container/VarintUnion.lean), `closed` proves the exact admission test for arbitrary
64-bit input. There are many unused words. Validate the inner register
for a partial read, including the nonzero test. A terminal word must
have a high one at a permitted position. A corrupt pattern outside
the image produces no status, even if a stored rejection would be a
legitimate status. Accepting a pattern proves membership only, without
integrity or provenance.

## Information bound and partition checks

The joint domain consists of one failure, 72,624,976,668,147,841
prefixes and 128 completions for every prefix. The dense numbering
has exactly **9,368,621,990,191,071,490** elements. The proof gives a
two-sided correspondence to the independent legal states. For closed
storage that restores status and raw spelling, `Relay.exact` establishes
necessity and sufficiency at any numbered capacity. `Relay.width`
specializes it to exactly 64 bits as the minimum fixed word. The sparse
choice avoids dense rank decoding. A caller that never saves completed
results needs only the prefix theorem.

[JUnionStudy](../JUnionStudy.lean) takes boundary and deterministic probes for each exponent
from 0 through 63. It compares a search of disjoint numeric intervals
with the bit tests, round trips both encodings and checks restored
states with the original grammar. The sample emphasizes powers of two
and includes duplicates. Its pattern frequencies do not estimate
the acceptance probability of random data. Reproduce [JUnion](Data/JUnion.csv) with
`lake exe JUnionStudy | cmp - Research/Data/JUnion.csv`.

For a future implementation reserve zero for a failed field and keep
the biased initial register separate. Preserve any untouched suffix
outside this object. Use leading bit detection on positive operands
and bounded shifts. The proof covers one field, excluding the
outer frame and later payload. It makes no throughput prediction.
