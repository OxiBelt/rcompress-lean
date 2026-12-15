# A moving sentinel for the 57-bit register

Use the [distinguishing value](ContainerVarintMinimum.md)
as the live register. Initially it is one. After k
continuation bytes the highest set bit is at position
7k. It serves as both an end marker and an insertion
address.

[VarintRegister](../RCompress/Formats/Container/VarintRegister.lean) widens the value, removes that marker and
adds the whole incoming byte shifted left by 7k.
If the incoming top bit is set, it becomes the new
marker. Otherwise the result is the decoded integer.
At k = 8 a high byte rejects before a new waiting
state can be returned. The temporary arithmetic is
64 bits, sufficient even for an eight-bit insertion
at position 56. The saved register itself has 57 bits.

## Validity and implementation

A saved word is admissible exactly when it is
nonzero and its highest set bit is at a multiple
of seven. Recover each lower group by remainder
modulo 128 and restore the continuation marks.
The proof gives the original pending spelling,
including zero-valued high groups. This remains
necessary if a later consumer compares the raw
header bytes.

For a future port, guard zero before asking for a
highest set bit. Do not truncate a terminal result
to the size of the pending register. `work`
preserves the number of byte transitions rather
than establishing that one register update costs
less than a list append. Capturing the final
spelling can require up to eight reconstructed
prefix bytes.

## Evidence

[VStepStudy](../VStepStudy.lean) checks all 256 next bytes on 3,713
states. The 950,528 transitions yield 409,728
new waiting states, 475,264 terminations and
65,536 rejections. Additional cases check
admissibility around powers of two. Replay
[VStep](Data/VStep.csv) with `lake exe VStepStudy | cmp - Research/Data/VStep.csv`.
