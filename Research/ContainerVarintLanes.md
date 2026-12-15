# Associative reduction of varint lanes

A single field can occupy at most nine bytes.
Consider reading a bounded group from the available
packet and reducing it in a tree. The complication
is that a terminator can occur before the final
lane. Later bytes must remain available to the
next parser.

[VarintTree](../RCompress/Formats/Container/VarintTree.lean) summarizes a group by the number of consumed
bytes, accumulated low-order data and a closed flag.
A closed left operand ignores the right summary.
For an open left operand of length k, combine
numbers by adding the right value times 128^k
and add the lengths. Propagate the right closing
flag. The operation is associative without
commutativity. A reduction can change parentheses
while retaining lane order.

## Applying the live state

Limit inspected bytes both by packet availability
and by remaining space in the nine-byte field.
Apply the result to the [sentinel register](ContainerVarintStep.md).
The proof bounds the numeric contribution below
2^63 and restores the exact remainder even after
speculation. It distinguishes an open partial
group from a ninth continuation. The latter
is a rejection.

The scalar step count is a lower bound on the
number of inspected lanes in this model. A short
field can therefore pay for extra input work in
exchange for reduced dependency depth. A port
must avoid loading absent packet bytes, even if
their values would later be masked out.

## Evidence

[VWordStudy](../VWordStudy.lean) varies every nine-lane continuation mask,
all nine waiting lengths and packet availability.
Of 59,904 trials, 46,080 terminate, 8,194 remain
open and 5,630 reject. Sequential consumption
takes 92,160 byte steps. The group path inspects
215,040 bytes, up to eight extra per decision.
With eight bytes already pending no excess is
possible. Replay [VWord](Data/VWord.csv) with `lake exe VWordStudy | cmp - Research/Data/VWord.csv`.
