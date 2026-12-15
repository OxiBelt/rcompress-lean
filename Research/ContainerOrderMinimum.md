# Minimizing compact and extended order states

The [order-only language](ContainerOrderState.md)
admits an empty stream. Add the requirements
selected by a decoded profile bit. The compact
profile permits one resource and data events only.
The extended profile needs at least one resource,
with additional ordering obligations. These
definitions use the already interpreted mode.
They do not resolve the conflicting polarity of
[§8.1](https://www.rfc-editor.org/rfc/rfc9841.html#section-8.1)
and [§8.4.12](https://www.rfc-editor.org/rfc/rfc9841.html#section-8.4.12).

## Derived control

[ProfileOrder](../RCompress/Formats/Container/ProfileOrder.lean) first pairs an order mode with a resource
presence bit. It rejects nondata events and second
starts on the compact path. Padding leaves the
state unchanged. The final decision requires both
presence and a complete order. The proof matches
the independent predicate on every event sequence
and on the projection of actual located chunks.

Several pairs are impossible or indistinguishable.
A numbering of the remaining classes, including
rejection, requires four codes in compact mode
and six in extended mode. Explicit histories and
distinguishing tails prove necessity for arbitrary
encoders preserving continuation validity. The
bounded implementation stores these classes in
two or three bits respectively and refines both
event updates and finalization.

The product construction is a specification.
A port need not carry the full count, all order
modes and a separate seen bit. Keep the chosen
profile available throughout. The minimum concerns
only this control component, excluding parser
and closing state.

## Replay

[ORoleStudy](../ORoleStudy.lean) tests both profiles over all strings of
zero through six events. It compares validity and
reachable codes with the observed continuation
patterns. There are 1,632 successful finalizations
among 274,514 cases. At a fixed positive length
compact examples need only three classes, since
the initial empty prefix is absent. The lower
bound also accounts for that fourth starting state.

Replay [ORole](Data/ORole.csv) with `lake exe ORoleStudy | cmp - Research/Data/ORole.csv`.
