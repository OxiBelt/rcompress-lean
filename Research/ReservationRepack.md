# One final-size materialization

[RepackTape](../RCompress/Algorithms/Reservation/RepackTape.lean) computes k = min(capacity,available). Place byte i from distance k−i for i below k, otherwise write zero. Use cursor k for a partial ring and zero for a full ring. The address proof shows each permitted backward lookup lands in exactly the copied slot, including the distance equal to occupancy. The operation also works at zero.

[NXTapeStudy](../Experiments/NXTapeStudy.lean) checks every valid reconstructed suffix and padding slot in [NXTape](Data/NXTape.csv). The 363 blocked cases deliberately request a longer history than the retained source can supply. Such growth is invalid after earlier discards. The [scheduled destination proof](ReservationDestination.md) enforces the needed condition. Reproduce with `lake exe GrowthCommitStudy NXTape | cmp - Research/Data/NXTape.csv`.
