# Answer an excess constraint directly

[ProfileLookup](../RCompress/Algorithms/Reservation/ProfileLookup.lean) chooses k = max(0,v−g−1) and checks the required depth before [computing J](ReservationShiftIndex.md). It can return the same parent from several thresholds. A repeated index is a valid answer to a budget query even though the [streaming enumerator](ReservationQuote.md) suppresses such duplicates. The terminal price is v+F(J). At zero the sentinel parent is zero.

[NVLookupStudy](../Experiments/NVLookupStudy.lean) compares each result with the general optimizer in [NVLookup](Data/NVLookup.csv), including every integral threshold through v+2 at ceilings up to 32,768. Above this range it checks the feasible suffix and selected refusals. The price can be read directly, without expanding the chosen schedule. Reproduce with `lake exe GrowthWeightsStudy NVLookup | cmp - Research/Data/NVLookup.csv`.
