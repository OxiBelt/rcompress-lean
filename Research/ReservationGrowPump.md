# Terminate the scheduled packet pump

[GrowingPump](../RCompress/Algorithms/Reservation/GrowingPump.lean) admits an instruction only when its total demand fits the fixed budget and the resumption progress predicate holds. Those facts give lexicographic descent. The running state stores a controller, syntax and bit suffix. The full history witness in the liveness proposition is erased.

This proves termination for each finite feed. It does not bound the number of times a caller can resubmit an incomplete instruction. In particular, an arbitrary amount of malformed input offered after a pause can enlarge the unread suffix. [OAPumpStudy](../Experiments/OAPumpStudy.lean) checks prefix decisions, credit and empty retries in [OAPump](Data/OAPump.csv). Reproduce with `lake exe GrowingStreamStudy OAPump | cmp - Research/Data/OAPump.csv`.
