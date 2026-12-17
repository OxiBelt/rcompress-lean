# Cross a dictionary boundary with spare ring cells

[GrowingSource](../RCompress/Algorithms/Reservation/GrowingSource.lean) computes the dictionary offset j from the distance minus the smaller of the logical position and the copy window. Subtracting physical availability instead would give a different position whenever private output extends beyond that window. There were 4,536 shared probes with this distinction.

If the length does not exceed j the immutable slice completes the operation. Otherwise the first j output bytes bring the original distance into range. Keep the distance fixed while advancing the write cursor. This also covers copying earlier bytes of the same command. The address proof requires j inside the supplied dictionary.

[OACopyStudy](../Experiments/OACopyStudy.lean) compares full output after the copy, including the undropped prefix, with the array interpreters in [OACopy](Data/OACopy.csv). The immutable dictionary is outside the ring charge. Reproduce with `lake exe GrowingBankStudy OACopy | cmp - Research/Data/OACopy.csv`.
