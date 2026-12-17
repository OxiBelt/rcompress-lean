# Three observable results of preset selection

[DistinctAnswers](../RCompress/Formats/Zlib/Preset/DistinctAnswers.lean) separates uncertainty about the source from uncertainty about the decoded bytes. A failed candidate contributes nothing. A second successful candidate producing the same output does not change the answer. Two distinct successes establish ambiguity regardless of future additions.

This is a catalogue policy layered over the existing explicit-preset reader. It does not redefine valid zlib encodings. The surrounding format or application supplies exactly which dictionaries are allowed. A missing output can reflect the output budget, an unavailable preset or invalid framing. The three-way value alone does not diagnose which occurred.

[NCAnswerStudy](../Experiments/NCAnswerStudy.lean) enumerates lists over absence, a present empty string and two distinct one-byte strings. [NCAnswer](Data/NCAnswer.csv) tests the distinction between an empty output and no output. Reproduce with `lake exe CatalogueReferenceStudy NCAnswer | cmp - Research/Data/NCAnswer.csv`.
