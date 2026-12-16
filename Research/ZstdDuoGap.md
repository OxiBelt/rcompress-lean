# A telescoping inequality for alternating FSE

[AlternatingGap](../RCompress/Formats/Zstd/Huffman/Alternating/AlternatingGap.lean) imports the directed one-step order inequality from the earlier FSE model. Associate one unit of potential with each coordinate in which the writer's state exceeds the rival's. A backward step changes one coordinate and swaps the two lanes. The unaffected penalty cancels. Induction from the terminal pair therefore gives a bound with no factor depending on source length.

Equal-length paths leave both chosen state numbers no greater than the rival's. In the other direction the terminal stopping rule limits the total excess to the accuracy log plus one. Both results assume the layout hypotheses for the symbols actually used. Changing the distribution is outside this comparison.

Keep the two first cells and one inverse transition per earlier symbol. A Cartesian search over final states buys no bit reduction here. [KMDuoStudy](../KMDuoStudy.lean) records minima, maxima and ties in [KMDuo](Data/KMDuo.csv). Reproduce with `lake exe KMDuoStudy | cmp - Research/Data/KMDuo.csv`.
