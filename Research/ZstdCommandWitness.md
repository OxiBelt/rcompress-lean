# Attain the minimum on real histories

## From the cost automaton to real distances

The [thirteen-bit cycle](ZstdCommandFloor.md) uses
offset value one everywhere. Start with one zero
literal. A first command at positive literal count
therefore copies four zeroes at distance one. The
history now has five bytes. Each subsequent command
has zero literals, so value one swaps the first two
repeat distances. They alternate between four and
one. The byte history remains all zeroes. Append an
unmatched literal one to require two distinct symbols.

[CommandWitness](../RCompress/Formats/Zstd/Reverse/CommandWitness.lean) proves execution for either window convention.
For k positive commands the output has 4k+2 bytes.
The block limit allows this family through k = 32,767.
For larger counts the lower bound still holds on legal
runs. Attainability there is open.

## Physical size

Add 17 initialization bits and one termination bit
before rounding up. Include one mode byte and the
command count field of one, two or three bytes. The
empty section costs just one byte. For k > 0 the result is

    amount(k) + 2 + floor((17 + 13(k−1)) / 8).

[YMatchStudy](../YMatchStudy.lean) parses the packed sections and decodes complete
frames. The two literals add three bytes and this frame
envelope adds nine. Reproduce [YMatch](Data/YMatch.csv) with `lake exe YMatchStudy | cmp - Research/Data/YMatch.csv`.
The minimum rises by three bytes from 127 to 128
commands. A filter based solely on a fractional cost
per command misses such changes. A cheaper parse of
the same input may use a different command count.
