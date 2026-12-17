# Reconstruct a complete delivery log

[GrowthTrace](../RCompress/Algorithms/Reservation/GrowthTrace.lean) drains after every feed. At each such boundary the next reference cursor's total produced length is the new delivered count. This invariant makes it possible to compute the reference events without retaining a second representation of the history. Induction covers the empty packet list and intermediate empty packets.

The recorded fields omit raw bytes, tables and the suffix itself. They suffice for the stated history charges. They cannot replay the decompressor or establish input identity. [OBTraceStudy](../Experiments/OBTraceStudy.lean) also compares the last event's acceptance with count-only decoding on nonempty packet lists in [OBTrace](Data/OBTrace.csv). Reproduce with `lake exe GrowthQuoteStudy OBTrace | cmp - Research/Data/OBTrace.csv`.
