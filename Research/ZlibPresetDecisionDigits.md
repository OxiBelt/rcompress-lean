# Dense base-eleven comparison blocks

[DecisionDigits](../RCompress/Formats/Zlib/Preset/DecisionDigits.lean) makes the first record least significant. Integer division by the base removes one entry. The inverse spelling requires the number of entries, because high zero digits do not increase the numerical value. Indexed extraction needs a positional divisor and a residue operation. A bounded implementation can retain nine divisors for one 32-bit block.

Natural values beyond machine width are used only as an oracle. For the concrete table the word-size proof must precede conversion. A truncated high block can otherwise alter several adjacent decisions.

[NBBlockStudy](../Experiments/NBBlockStudy.lean) exhausts small blocks and uses deterministic interior samples plus the largest value on wider blocks. [NBBlock](Data/NBBlock.csv) gives required bits and maximum rank. Reproduce with `lake exe PresetRadixStudy NBBlock | cmp - Research/Data/NBBlock.csv`.
