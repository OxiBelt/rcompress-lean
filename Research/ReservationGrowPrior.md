# Retain delivered bytes under a fixed Brotli budget

[GrowingBank](../RCompress/Algorithms/Reservation/GrowingBank.lean) connects the scheduled ring to [rolling Brotli](BrotliRolling.md). The committed prefix of length p satisfies p ≤ credit. Retaining min(window, credit, p) therefore retains exactly min(window, p) useful bytes. The uncommitted output array extends this source. There is no premise that a tentative instruction has already passed its credit gate.

For a real environment use the larger of two and its copy window. This keeps the two bytes needed for literal context, including the case of an unusually small synthetic window. Keep the delivered count and the recent-distance state. They cannot be inferred from ring occupancy. Full output appears only in the proof relation.

[OABankStudy](../Experiments/OABankStudy.lean) compares the bank with an array containing the entire prefix plus tentative output in [OABank](Data/OABank.csv). Shorter ceilings and spare cells are counted separately. Reproduce with `lake exe GrowingBankStudy OABank | cmp - Research/Data/OABank.csv`.
