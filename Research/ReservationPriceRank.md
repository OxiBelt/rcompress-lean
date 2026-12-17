# Decoding the parent by local rank

[PriceRank](../RCompress/Algorithms/Reservation/PriceRank.lean) uses induction on i and the one-mark interval between consecutive prices. Thus F(i) has exactly i marks below it. The [implicit pointer](ReservationPointer.md) gives F(j) = F(i)−i for the parent j. The number of marks in [F(i)−i,F(i)) is i−j, which directly recovers j by subtraction.

[NPRankStudy](../Experiments/NPRankStudy.lean) verifies both ranks and the local count against explicit table parents in [NPRank](Data/NPRank.csv). The comparison charges two complete prefix scans to recover both ranks, although i is already available in the proposed walker. A prefix-only competitor could reuse i and pay only for the earlier rank. The local rule's main advantage is that successive intervals are disjoint. Reproduce with `lake exe GrowthRanksStudy NPRank | cmp - Research/Data/NPRank.csv`.
