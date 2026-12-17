# Decode full DEFLATE streams with shortened transfers

[CompactInflate](../RCompress/Algorithms/Reservation/CompactInflate.lean) retains the independent wire-to-token stage. Nonfinal groups use the compact transfer and the last group directly returns its output. Induction identifies this expansion with the scheduled decoder, and the already proved token refinement supplies the scalar relation.

Only the transfer work changes. The prototype still retains the token list and a private group output buffer. [OCInflateStudy](../Experiments/OCInflateStudy.lean) trains dynamic headers on runs spanning batch widths 63, 127, 128, 129 and 256 in [OCInflate](Data/OCInflate.csv). Each begins with a literal to establish a legal source. These tests check actual wire outcomes independently of the initialized-history maximum. Reproduce with `lake exe CompactCodecStudy OCInflate | cmp - Research/Data/OCInflate.csv`.
