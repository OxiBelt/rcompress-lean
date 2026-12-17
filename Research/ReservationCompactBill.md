# Predict the shortened reader's actual writes

[CompactLogs](../RCompress/Algorithms/Reservation/CompactLogs.lean) identifies three separate situations. Unopened and closed states cost zero history transfers. Growth costs all initialized destination slots. A stable transfer costs one index per surviving byte. Clipping only the write component of the original event charge implements all three cases.

Apply this change before aggregation. Clipping the total by the largest allocation would lose legitimate writes from earlier packets. [OCRecordStudy](../Experiments/OCRecordStudy.lean) verifies the event-level calculation on both sides of three window sizes in [OCRecord](Data/OCRecord.csv). Reproduce with `lake exe CompactReaderStudy OCRecord | cmp - Research/Data/OCRecord.csv`.
