# Releasing private output to a scheduled ring

[ReserveRelease](../RCompress/Algorithms/Reservation/ReserveRelease.lean) transfers the private array through [the scalar byte loop](ReservationStateSplit.md). It also defines packet processing with a remaining output budget checked before decoding each token. A malformed copy with insufficient credit follows the same precedence rule as the reference. A successful transfer applies exactly the same ordered byte updates as direct loading.

[NWCommitStudy](../Experiments/NWCommitStudy.lean) compares complete controller and ring states in [NWCommit](Data/NWCommit.csv), including empty cuts, 3,551 capacity changes between cuts and 3,636 positions beyond a first full history. This baseline pays every intermediate allocation. Future fused commits may change the physical state while preserving all contracted observations. Reproduce with `lake exe ReservedPacketStudy NWCommit | cmp - Research/Data/NWCommit.csv`.
