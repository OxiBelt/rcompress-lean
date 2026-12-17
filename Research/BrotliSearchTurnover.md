# Why more reuse can favor a different index

[ActivationInterval](../RCompress/Formats/Shared/Search/Share/ActivationInterval.lean) compares W+TQ to the two affine prices WTQ and 4T+WQ. A strict inequality between affine functions holds between any two points where it holds. For T greater than W, the posted alternative has a lower query slope, so the additional upper test becomes W+(T−W)Q < 4T.

At W=2, T=3 the projection and posted alternatives tie at ten requests. At larger counts posting wins. Treating reuse as a reason always to prefer the word table would give the wrong assignment. In [LZTurn](Data/LZTurn.csv) from [LZTurnStudy](../Experiments/LZTurnStudy.lean), 1025 in the first column of activation bounds means no opening was observed within the sampled range. Reproduce with `lake exe BrotliFileStudy LZTurn | cmp - Research/Data/LZTurn.csv`.
