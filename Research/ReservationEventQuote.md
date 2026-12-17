# Reprice a live delivery from another policy's event

[BoundaryPrediction](../RCompress/Algorithms/Reservation/BoundaryPrediction.lean) composes the stage correspondence, cost reconstruction and per-packet invariance theorems. An unopened decoder has no history. A closed decoder has no future history read. Neither performs a ring transfer, including when substantial output arrives in the final packet.

The equality is about the five counters specified by the materialization model. It leaves the costs of building the plan or making a decoder call outside the comparison. [OBTickStudy](../Experiments/OBTickStudy.lean) checks active, paused and terminal steps against concrete arrays in [OBTick](Data/OBTick.csv). Reproduce with `lake exe GrowthQuoteStudy OBTick | cmp - Research/Data/OBTick.csv`.
