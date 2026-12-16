# A sharp floor for predefined sequence updates

[ZstdSizing](../RCompress/Cost/ZstdSizing.lean) already
gives the same numerical lower bound for defaultable
commands. Here the transition proof only assumes sized
length fields, allowing hypothetical offset values, and
the cycle construction supplies equality at every count.

## Recover the missing bit

A coarse sum of the three minimum transition widths
suggests 4 + 4 + 4 = 12. But an offset symbol with a
four-bit state update also consumes at least six extra
bits. The amount k + updateBits(k) is always at least
five. The length updates each require at least four bits,
and their extra bits are nonnegative.

[CommandFloor](../RCompress/Formats/Zstd/Reverse/CommandFloor.lean) verifies the complete length tables by finite
reduction, proves closure of the four literal and three
match classes, and folds this argument over all sized
sequences. For k > 0 commands, the resulting lower
bound is 13(k−1). The final command still pays its extra
bits. The fixed initialization, termination, amount and
mode charges are outside this count.

## An attaining cycle

Use literal count one, offset value one and match length
four. Follow with any number of commands of the same
form with literal count zero. In reverse order the
zero-literal command loops on class (0,0). Every update
costs exactly 13 and every extra field is empty. The
first command may leave the loop because it has no
predecessor. Reachability as a byte stream is a
separate obligation.

[YFloorStudy](../YFloorStudy.lean) checks the 12 classes against 36 literal codes,
53 match codes and 18 offset codes, ignoring nonnegative
length extras for the displayed minimum. It also tests
257 cycle lengths. Reproduce [YFloor](Data/YFloor.csv) with `lake exe YFloorStudy | cmp - Research/Data/YFloor.csv`.
This lower bound is specific to the predefined tables.
Reused or learned tables need their own minima.
