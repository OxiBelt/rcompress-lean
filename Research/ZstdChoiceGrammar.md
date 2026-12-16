# Run the actual retagged sequences

## Separate distances from offset spellings

[ChoiceGrammar](../RCompress/Formats/Zstd/Reverse/ChoiceGrammar.lean) turns the [tagged paths](ZstdRepeatShift.md) into
actual sequences. The grouped literal lengths and match
lengths come directly from the path. The offset values
come from its copy tags. A separate proof shows the result
is the original explicit sequence list retagged with these
values and preserves the sequence count.

For a legal closed token path, adjoining older history
preserves relative reads. The explicit projection recovers
the requested distances. Substitution using the chosen
forward realization then produces the exact original
bytes and the **chosen** terminal repeat state. Both
modeled window rules are supported. This permits changing
the terminal triple, so callers must propagate it or
request a particular terminal state separately.

## Binary controls

[YSeqStudy](../YSeqStudy.lean) checks every assignment through nine binary
source bytes under both window rules. The forward
decoder returns the expected final triple and output
in all 14,414 runs. Of the 7,207 assignments, 22
shorten the packed section and the others tie the
explicit size. The final repeat state differs from
the explicit one in 2,220 assignments. Reproduce
[YSeq](Data/YSeq.csv) with `lake exe YSeqStudy | cmp - Research/Data/YSeq.csv`.

The gains concern one sequence section, before a
plain block comparison. Many bit savings disappear
at byte boundaries.
