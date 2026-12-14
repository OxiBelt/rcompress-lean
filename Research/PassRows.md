# Sharing rows across bit phases

The [minimum all-phase guard](GuardClasses.md) uses 746
distinguishable states with ten possible token classes.
The state lower bound does not require an unrelated table
entry for every pair of state and symbol. Separate the
rotation of the eight phase answers from the number
accepted. This gives three destinations per row, a
four-bit output count and an independently updated phase.

## Which information is shared?

Use exactly the same summary (n,a,r) as before. The
number W of starting positions p in 0…7 that pass is

    8                                  if n ≤ 9 and a ≤ 88
    min(8, max(0,88−a))                otherwise.

From W and r the answer is `8 ≤ W + ((r+p) mod 8)`.
[PassCount](../RCompress/Algorithms/PassCount.lean)
proves this equation and the count itself. Define an
independent observation problem. After every possible
continuation the reporter must answer how many positions
pass. It receives no information about the earlier
prefix other than its stored summary. This problem
intentionally ignores *which* positions pass.

Erase the phase in each variable form of the exact key.
Keep both countdown fields and the rejecting class.
This suffices for every future count. It is also
necessary. Apply the same low-literal continuation
used to expose a variable state. Reaching a count of
one through seven reveals the exact allowance at that
point. Subtracting the suffix allowance recovers the
original value. If a count-dependent exception matters,
extend to nine tokens and compare a full acceptance
count to a smaller one. For the remaining states the
counts identify the original all-or-none decisions.
[PassExact](../RCompress/Cost/PassExact.lean)
proves equality after erasing phase if and only if
all future counts agree.

There are 7 phase-independent terminal or countdown
states, 9 + 10 forced phases and 45 + 45 groups of
eight. This gives 116 rows. An earlier estimate of
109 missed the last seven rows. The finite coverage
check failed on labels 690…745, exactly 56 labels.
Their representative lengths are ten tokens and their
allowances 81…87. They accept seven down to one
starting positions, then reject every further token.
They cannot be combined with the rejecting sink even
though they have identical transitions.
[PassLower](../RCompress/Cost/PassLower.lean)
checks those rows and proves the minimum of 116
for the count problem, even if restricted to valid
continuations from a common 257-byte preset.
[PassRows](../RCompress/Algorithms/PassRows.lean)
checks every number and the collapse from the full table.

## Packed table handoff

The [row data](Data/PassRows.csv) are an executable
description of the transition and answer functions. Row
zero rejects forever. Start at row 7 with phase one.
For every token compute the fixed-code price including
the extra bits. Advance the phase modulo eight. Choose
a transition based on just the token class. All copies
increase a by ten regardless of their fixed-code price.
[PassJump](../RCompress/Algorithms/PassJump.lean)
proves that a single representative per input class
suffices for this transition.

| Bits of one unsigned word | Contents |
|---|---|
| 0…6 | Destination for a literal in 0…143 |
| 7…13 | Destination for a literal in 144…255 |
| 14…20 | Destination for a copy |
| 21…24 | Number W accepted at the current row |
| 25…31 | Zero |

Use the output of the final row for the phase comparison.
At more than twelve tokens reject immediately. This
decision only declines the shortcut. It is unrelated to
a format rejection. For standalone output query p = 0.
For hypothetical bit offsets use the intended position.
All shifts and masks refer to the numerical word.
[PassWord](../RCompress/Algorithms/PassWord.lean)
proves exact field extraction and no overflow.
[PassEngine](../RCompress/Algorithms/PassEngine.lean)
verifies the traversal including its phase and the
resulting complete encoder’s output.

| Representation | Logical payload bytes |
|---|---:|
| Full ten-destination table, packed ten-bit labels and eight-bit masks | 10071 |
| Three destinations and count, packed 25-bit rows | 363 |
| Three destinations and count, one 32-bit word per row | 464 |

The implemented table uses `Vector UInt32`. The 464-byte
figure counts the words only. Neither the vector wrapper
nor the runtime’s representation is modeled. This layout
does not assert a minimum total number of table bytes.
It uses seven state bits and the three-bit phase for
the complete observation. There is no conflict with the
ten-bit lower bound. For software with small input
slices the arithmetic-only filter can avoid the lookup
entirely. Compare one dependent word access per token,
the remaining fixed-price calculation, specific shift
costs, extra phase state, instruction count and the
cost of a final lookup. This is a layout and operation
comparison, with no measured CPU speed claim.

## Cross-check

[PassStudy](../PassStudy.lean) independently enumerates
235 length and allowance pairs through the twelve-token
horizon. It minimizes them by success counts and ordered
child signatures, obtaining 116 classes in bijection
with the packed rows. Over 1628 reachable summaries it
checks 16280 transitions and 13024 answers against the
larger table and arithmetic formula. Rebuild and check
the word values from the repository root.

```bash
set -eo pipefail
lake exe PassStudy --oracle | grep '235 bill states, 116 rows, 1628 summaries, 16280 moves, 13024 answers'
lake exe PassStudy | cmp - Research/Data/PassRows.csv
```
