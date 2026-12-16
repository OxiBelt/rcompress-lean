# Emit and verify complete token-only frames

## End-to-end scope

[MergeFrames](../RCompress/Formats/Zstd/Reverse/MergeFrames.lean) takes any [certified planner](ZstdMergePlanner.md),
regenerates offset values, encodes the two physical
sections or a selected plain block, and prefixes the
six-byte dictionary-free header. The result is a valid
single-block frame with a 131,072-byte window for both
window interpretations. It is at most nine bytes longer
than the source.

The price comparison holds at the same search bounds
as the original joint planner. With full depth it
ranges over the specified physical frame grammar.
Optimality concerns frame bytes and abstract direct
issues. It assumes the specified literal storage and
predefined sequence table policy. It does not range
over unrestricted entropy coding or block boundaries.

## Exhaustive credit checks

[UFrameStudy](../UFrameStudy.lean) covers all binary sources of lengths nine and
ten at three widths. Across 4,608 requests, 120 have
a price strictly smaller than the best plain block.
All 4,644 selected frames decode at exact credit and
fail at one byte less under both window rules. Reproduce
the 9,288 successful and 9,288 failed reads with `lake exe UFrameStudy | cmp - Research/Data/UFrame.csv`
against [UFrame](Data/UFrame.csv). Direct replay also verifies the selected
token program independently of compressed decoding.
