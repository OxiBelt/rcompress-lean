# An unavoidable penalty for adaptive validators

The [dense example](GzipValidationBounds.md)
shows that a shorter accepting certificate exists.
An adaptive algorithm must find it before learning
the layout. That distinction changes the comparison
with ordinary jumps.

## The price of leaving a high byte unread

[GJumpModel](../RCompress/Formats/Gzip/GJumpModel.lean) fixes a record offset i and a low payload
length byte l. Every unobserved high byte k permits
a landing at i+4+l+256k. A forcing set omitting that
high byte must account for all possible landings.
The proof isolates 255 required second identifiers
and 254 further high bytes. These 509 positions are
distinct and precede the final landing at k = 255.

[ValidationCharge](../RCompress/Formats/Gzip/ValidationCharge.lean) models a correct deterministic reader as
a tree of byte requests. Any equally long input
agreeing on its probed positions follows the same
path. Either the path already pays three probes
per actual record or an alternative legal layout
can keep the entire trace while jumping over many
of the probed cells. Accounting for the leading
and subsequent records gives the theorem
`adversary`. Saving even one probe on a legal
input forces an excess of at least 508 probes over
the baseline somewhere at that same input length.

The ordinary reader is therefore Pareto efficient
across legal layouts under this byte-observation
model. The result does not rule out improvements
for a known distribution, aligned transfers or an
interface with previously retained evidence.
It also does not assert that 508 is attained as
the smallest possible worst loss.

## Experiments

[GJumpStudy](../GJumpStudy.lean) varies all 256 high bytes for each of
seven low bytes. Every selected layout remains
valid while the ordinary price ranges from three
to 768. Mutating the required sites exercises the
509 witness positions per low byte.

[GPriceStudy](../GPriceStudy.lean) implements a reader specializing in a
particular dense template, with ordinary validation
as fallback. At 16,383 cells it saves 63 probes on
the intended layout. Changing the first high byte
to 255 preserves its 49,086-probe trace, yet the
baseline now pays only 189. The loss of 48,897
is a reason to preserve a direct jump strategy
when workload evidence is absent.

Replay [GJump](Data/GJump.csv) with `lake exe GJumpStudy | cmp - Research/Data/GJump.csv` and [GPrice](Data/GPrice.csv) with `lake exe GPriceStudy | cmp - Research/Data/GPrice.csv`.
