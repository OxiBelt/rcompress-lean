# Prove mixed sparse history updates

[SparseHistory](../RCompress/Algorithms/Waves/SparseHistory.lean) states an invariant at absolute time t with reference sequence
F. Every age d between one and min(t,w) must return F(t+1−d).
There is no content obligation at unwritten or expired positions.
The bitmap and physical array still obey their capacity bounds.

One insertion uses the [newest and prior read laws](LZStampedRows.md).
For a gap, the caller must prove each omitted reference entry empty.
The [bulk shift identity](LZBlankRanges.md) then permits induction
over the number of omitted rows. This division makes the cache
usable with other sources of certified gaps. A large gap alone
never establishes permission to skip.

[JTickStudy](../JTickStudy.lean) expands the same inputs into an ordinary dense array and
checks all available ages after each operation. Reproduce [JTick](Data/JTick.csv)
with `lake exe JTickStudy | cmp - Research/Data/JTick.csv`. It includes zero capacity, zero advances, overtaking
the oldest live slot and overwrites immediately following jumps.
Initialization requires w empty slots and one zero mask. No per-row
timestamp is stored in the array.
