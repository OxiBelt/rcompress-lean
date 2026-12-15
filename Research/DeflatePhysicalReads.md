# Exactly 140 sparse reads in the worst legal book

The [150-read bound](DeflateSparsePrices.md) applies to a
general width sequence of length at most 318. The same
sequence must satisfy additional Kraft constraints to
be a legal DEFLATE codebook. These reduce the maximum.

## Derive a bound with a small residual

[DPenaltyModel](../RCompress/Formats/Deflate/DPenaltyModel.lean)
charges 2,292 units per transmitted width, one per occupied
depth-15 slot, and gives a reward of 18,676 to each active
coordinate. For each coordinate allow enough subsidy to
fund a single instance if the ordinary charge is insufficient.
Any further instances have to pay the full price. Sum the
inequality over all coordinates and retain the unused
positive-group residual. The total including both alphabets
is at most 1,328,878. Thus at most 71 coordinates can be
active. If 71 are active, at most 2,882 units of residual
remain. The proof shows both Kraft capacities must be filled
in that case. Degenerate or absent alphabets cannot reach it.

[SparseDepth](../RCompress/Formats/Deflate/SparseDepth.lean)
then examines the last three depths. With so little residual,
each multiplicity of depths 13, 14 and 15 must be 6 or 7
modulo eight. Reaching 7 costs at least 1,961, so at most
one such depth can use it. The combined depth-15 occupancy
is congruent to four times the first multiplicity plus
twice the second plus the last, modulo eight. None of
the permitted combinations gives zero, in contradiction
to a fully used 65,536 slots. Hence there are at most 70
active coordinates.

## Achievability and the adjusted cost threshold

The witness supplies both literal/length and distance
alphabets, an actual dynamic header and a member that
decodes to four copies of byte one. It attains 70 nonzero
coordinates and two table reads per nonzero, with no long
zero runs. The tight all-input test for the sparse path
under the earlier charge model becomes 122T ≤ 104R for
test price T and read price R. The old condition over
general bounded sequences still applies outside the
legal-book premise. The proof counts rank-table reads.
It does not count every memory reference or processor
instruction of the encoder.

[DPenaltyStudy](../DPenaltyStudy.lean) explores candidate
integer multipliers. Its relaxation first reaches 71 in
the recorded limit-2,048 row. The multiplier search is
a discovery technique. The proof verifies the selected
integers independently of the search. [DTightStudy](../DTightStudy.lean)
searches a restricted path family and checks the explicit
witness, including the threshold tie at T = 52, R = 61,
exact four-byte recovery and refusal at budget three.
A failed search alone would not prove the maximum.

Replay the [multiplier grid](Data/DPenalty.csv), the
[restricted search](Data/DTight.csv) and the external
fixture comparisons with

```bash
set -eo pipefail
lake exe DPenaltyStudy | cmp - Research/Data/DPenalty.csv
lake exe DTightStudy .lake/dtight | cmp - Research/Data/DTight.csv
for f in .lake/dtight/*.gz; do
  gzip -dc < "$f" | cmp - "${f%.gz}.bin"
  pigz -dc < "$f" | cmp - "${f%.gz}.bin"
done
```

For a port, keep the threshold conditional on the reader's
and writer's actual alphabet restrictions. Preserve the
charged extremal vector when optimizing the key path or
changing the data layout.
