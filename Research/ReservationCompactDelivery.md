# Substitute shortened transfers at live Brotli boundaries

[CompactDrain](../RCompress/Algorithms/Reservation/CompactDrain.lean) changes the transfer underneath header, payload and coded-body reconstruction. An unopened reader still waits. A completed reader still releases storage. Reusing the earlier liveness witness is justified because the new tuple agrees in all fields, including physical array order.

[OCDrainStudy](../Experiments/OCDrainStudy.lean) checks controller, bank and suffix after each packet on streams with four raw blocks and an explicit terminator in [OCDrain](Data/OCDrain.csv). A compressed or stored block can be larger than the history horizon. The suffix optimization never omits bytes from the output given to a consumer. Reproduce with `lake exe CompactReaderStudy OCDrain | cmp - Research/Data/OCDrain.csv`.
