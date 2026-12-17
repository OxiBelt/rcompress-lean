# Exact distance and suffix semantics across policies

[ReserveLookup](../RCompress/Algorithms/Reservation/ReserveLookup.lean) checks positivity and actual occupied count at the read boundary. Those conditions are equivalent to a legal distance within the full history and the declared window. The ring's retained bytes are exactly the last min(window,length) bytes. These observations are invariant under changes to the growth plan. Internal cursor placement and unused cells need not coincide.

[NWViewStudy](../Experiments/NWViewStudy.lean) compares two policies across 126 inputs in [NWView](Data/NWView.csv). In 39 paired states the allocated capacities differ. The distance queries include zero, the last legal position and positions beyond the possible history or configured limit. Reproduce with `lake exe ReservedPacketStudy NWView | cmp - Research/Data/NWView.csv`.
