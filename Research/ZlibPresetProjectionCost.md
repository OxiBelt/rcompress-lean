# A crossover for shared token analysis

[ProjectionTrade](../RCompress/Formats/Zlib/Preset/ProjectionTrade.lean) charges each direct attempt a parse and expansion. The projected path pays one parse, one address plan, inspection per attempt, key-byte charges for successes and restoration on a unique result. The exact inequality uses truncated subtraction so it also covers the nonpositive marginal saving case. The comparison is for a fallback after identical header work.

[NDTradeStudy](../Experiments/NDTradeStudy.lean) sets parse to raw byte count, marking to token count plus key width, direct expansion to output length and restoration to seed span plus output length. A key byte costs one. The inspection tariff ranges from one through sixteen units per token. At 384 output bytes with eight matching copies then a conflict, the direct charge was 5,202. At four units per token the projected charge was 4,960. At eight it rose to 9,568.

[NDTrade](Data/NDTrade.csv) records all profiles, including rejected cases. These are sensitivity calculations. They do not calibrate the cost of a real checksum pass. Reproduce with `lake exe ProjectFeeStudy NDTrade | cmp - Research/Data/NDTrade.csv`.
