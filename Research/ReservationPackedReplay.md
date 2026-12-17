# Recovering the entire optimal history

[MarkedHistory](../RCompress/Algorithms/Reservation/MarkedHistory.lean) iterates the [backward step](ReservationBackStep.md) with fuel v and a list accumulator. The loop visits the optimal parent prefix at each step and stops at the zero marker. At termination all initial price has transferred to the bit-read meter. The chronological list can be passed directly to a forward consumer.

[NPReplayStudy](../Experiments/NPReplayStudy.lean) compares 1,532 events and 1,290,159 bit reads in [NPReplay](Data/NPReplay.csv). For failing targets the test uses the last attainable prefix. Reference experiments may reconstruct several times for comparison. One successful solver request needs one walk. Reproduce with `lake exe GrowthRanksStudy NPReplay | cmp - Research/Data/NPReplay.csv`.
