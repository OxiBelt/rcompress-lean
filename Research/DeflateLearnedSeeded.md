# Reach the three-byte minimum with a preset

Keep one prior zero, emit three zeros and allow one byte of
history for execution. A distance-one copy fits this budget,
yet the issue plan cannot directly address an older byte to
break its chain. Literal output is independent. The alternative
spelling trades three additional bits for two fewer issues with
no extra stored byte.

[LearnedRoundedLoss](../RCompress/Formats/Deflate/Learned/LearnedRoundedLoss.lean) uses a separately certified 123-bit header and a five-entry
schedule product. Its output-length lower bound follows because
no copy of length less than three is legal, independently of
dictionary size. The combined size still meets the earlier
[four-byte bound](DeflateLearnedMinimal.md).

[JSeededStudy](../JSeededStudy.lean) reconstructs the example from a training histogram and
sweeps allowance and width. Reproduce [JSeeded](Data/JSeeded.csv) with `lake exe JSeededStudy | cmp - Research/Data/JSeeded.csv`. A larger
execution allowance can support a different rebasing of the same
physical copy. The observed effect is specific to that schedule
model. The DEFLATE distance remains one.
