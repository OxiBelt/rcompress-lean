# Lift repeat assignments to standard frames

## Fixed frame, variable command stream

Start from the dictionary-free repeat state 1, 4, 8.
Use the six-byte header with window 131,072, no checksum
and no size field. [ChoiceFrames](../RCompress/Formats/Zstd/Reverse/ChoiceFrames.lean) composes the
[block theorem](ZstdChoiceBlocks.md) with the independent
framing and output relations. Decoding succeeds with
credit at least the source length. Uniqueness of the
executable result excludes every shorter credit.

Adding the same six bytes is order preserving and
reflecting for this Pareto comparison. With positive
issue width, at most 131,072 input bytes and complete
match depth the prices cover all raw, run and modeled
compressed choices. The latter use the stored literal
policy and predefined sequence tables. The theorem
does not optimize over arbitrary entropy tables, window
descriptors or multiple blocks.

## What a single scalar objective loses

At width eight, case 7 in [YFrame](Data/YFrame.csv) gives 23 bytes in two
abstract issues or 19 in three. Both frames recover the
same 16 bytes. [YFrameStudy](../YFrameStudy.lean) checks ten raw, three run and
sixteen compressed witnesses. There are 58 successful
reads under the two rules plus 52 insufficient-credit
checks on nonempty input. Run `lake exe YFrameStudy | cmp - Research/Data/YFrame.csv`.

Use the actual selected tagged commands for emission.
The replay program describes a feasible issue schedule.
These counts make no timing prediction for entropy
decoding, memory traffic or branch behavior.
