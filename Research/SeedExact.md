# Substitute a direct start under arbitrary tape consumers

[PaddedInitial](../RCompress/Algorithms/Seeds/PaddedInitial.lean) supports existing list call sites by converting only the live suffix. An array caller can keep the original array when lengths coincide. The resulting tape owns an empty current batch. By equality substitution the downstream consumer may even inspect internal state.

[NEInitStudy](../Experiments/NEInitStudy.lean) includes windows zero and 32,768 and seven starts for each window. The command pair is a literal followed by six bytes of copying at each of six distances. Four credit settings exercise both priority and success. [NEInit](Data/NEInit.csv) records 678 successes, 1,086 invalid sequences and 1,764 insufficient credits. Counters include repeated boundary cases.

In the packet decoder, keep validation, visible history length and first error unchanged. A real performance experiment must account separately for any list traversal and retained aliases. Reproduce with `lake exe SeedStartStudy NEInit | cmp - Research/Data/NEInit.csv`.
