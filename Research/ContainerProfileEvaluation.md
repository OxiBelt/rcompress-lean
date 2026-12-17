# Evaluate the directory and footer once

[ProfileAnswers](../RCompress/Formats/Container/Profiles/ProfileAnswers.lean) evaluates the compact order code once. For extended reading, first check the extended order code and then the shared directory and footer predicates. The physical answer additionally excludes a last padding chunk. Profile selection after this point needs only the four Boolean values in the score record.

[NKAnswerStudy](../Experiments/NKAnswerStudy.lean) compares direct inspection with the monitor for four profiles over 120 files in [NKAnswer](Data/NKAnswer.csv). It includes repeated padding, absent or displaced footers and complete directories. Counting a terminal check once does not assign a constant cost to the variable-length directory comparison. Reproduce with `lake exe ProfileMonitorStudy NKAnswer | cmp - Research/Data/NKAnswer.csv`.
