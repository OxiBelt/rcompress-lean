# A 73-byte dictionary that realizes the exceptional gap

[ActivationOracle](../RCompress/Formats/Shared/Search/Share/ActivationOracle.lean) uses words [65,65,65,65] and [97,98,99,100]. The first three ranks prepend 2 and shift every group by 1, 2 or 3. The last prepends 1 and shifts by zero. The workload requests the final operation's first word once and the first operation's first word nine times.

The proof computes validity through the independent reader, checks actual dictionary hits and derives the entire decision sequence. [LZTestStudy](../Experiments/LZTestStudy.lean) reparses the serialized bytes and checks costs, ties and decoded payloads in [LZTest](Data/LZTest.csv). The counterexample is about planning decisions under the stated fees. Reproduce with `lake exe BrotliFileStudy LZTest | cmp - Research/Data/LZTest.csv`.
