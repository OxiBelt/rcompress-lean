# Price a dynamic block with a fixed learned book

Keep one valid dynamic header and both canonical alphabets fixed while
searching. Training may have seen a different input. A legal history
copy can require an absent distance or length symbol. Assigning zero
bits to an absent symbol would make an impossible spelling attractive.

[LearnedTariff](../RCompress/Formats/Deflate/Learned/LearnedTariff.lean) charges the sentinel `15N+1` for a missing token, where N is
the source length, excluding preset history. The existing permitted
field bounds imply that the sum for a supported route is at most 15N.
Add the three block bits, the *actual* header field count and the
end symbol width to both the sum and the cutoff. The header validity
proof supplies the end symbol even for empty training input. Thus a
strict test suffices. On success the modeled price equals the emitted
length before final alignment. On failure the numeric price is only a
search key. Never pass such a route to a writer.

[JLearnStudy](../JLearnStudy.lean) enumerates all legal parses on the small inputs and separately
checks occupied indices from the literal and distance histograms.
It also checks the byte ceiling on every successful pair.
Reproduce [JLearn](Data/JLearn.csv) with `lake exe JLearnStudy | cmp - Research/Data/JLearn.csv`.

For a future implementation use checked arithmetic for the sentinel
and totals. This comparison is only within a book. Remove failures
before comparing alternatives with different headers or rounding
prices. A reusable support map can avoid the large sentinel entirely.
