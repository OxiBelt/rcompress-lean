# Bound cumulative requests by clipped volume

[CompactAggregate](../RCompress/Algorithms/Reservation/CompactAggregate.lean) charges a packet at most its destination capacity. A second bound charges growth to the replacement slots and stable packets to the smaller of packet length and horizon. The first can be tighter on saturated streams. The second can be much tighter on many short packets.

[OCTotalStudy](../Experiments/OCTotalStudy.lean) varies capacity, packet size and count in [OCTotal](Data/OCTotal.csv). The seven-packet example incurs a 32,768-cell first replacement. Under the original update each of six later packets costs 131,072 puts. With the changed update each costs 32,768. The synthetic example assumes packets are already materialized and excludes all output production. Reproduce with `lake exe CompactReaderStudy OCTotal | cmp - Research/Data/OCTotal.csv`.
