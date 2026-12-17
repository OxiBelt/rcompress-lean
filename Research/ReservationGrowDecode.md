# Recover exact Brotli streams across packet and strategy choices

[GrowingStream](../RCompress/Algorithms/Reservation/GrowingStream.lean) first equates two independently defined readers via the full stream relation. Applying the consumer theorem to array concatenation gives byte equality. Applying it to size accumulation gives count equality. On certified input, a shorter successful result at smaller credit would also be accepted at exact credit, contradicting determinism.

Switching the strategy between independent runs or changing packet cuts preserves the complete answer. This proof makes no promise about silent replacement of a controller midway through a stream. [OAWireStudy](../Experiments/OAWireStudy.lean) includes lengths on both sides of 65,536 and checks empty packets, trailing bytes, coded runs and the stored writer in [OAWire](Data/OAWire.csv). Reproduce with `lake exe GrowingStreamStudy OAWire | cmp - Research/Data/OAWire.csv`.
