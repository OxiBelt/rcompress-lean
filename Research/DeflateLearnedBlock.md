# Emit a supplied dynamic book and supported path

## Reusable writer contract

Fix an actual header under the complete dynamic rule.
A different legal header for the same book is a separate
pricing choice. Do not charge the shortest header unless
the writer will actually emit it.

[LearnedBlock](../RCompress/Formats/Deflate/Learned/LearnedBlock.lean) proves a dynamic block at any bit position with
either final flag, under the selected 32 KiB window.
For a final stream the three block bits, header, body
including the end-of-block symbol and final padding
give the exact stored length. The existing writer's
append law and 64-bit bound carry over. A complete
reader with sufficient output credit preserves any byte
suffix.

[JBlockStudy](../JBlockStudy.lean) combines four token paths with three different
books, including the [extreme distance tree](DeflateDistanceWitness.md).
The long-copy case uses 24 bytes with its trained book,
47 with the dense one and 64 with the extreme one.
Reproduce [JBlock](Data/JBlock.csv) with `lake exe JBlockStudy | cmp - Research/Data/JBlock.csv`. The input token path is
held fixed. Header and codebook menu selection remain
independent optimization decisions.
