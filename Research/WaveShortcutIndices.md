# A width-limited planning alphabet

## A schedule equivalence

For planning only replace d by min(d,W), where W bounds all
mode widths. In a slice of length at most W, a distance of W
already reaches preceding history from every lane. The numerical
parent is zero for both this and every larger address. In
longer slices, a mode of width at most W is ineligible before
inspecting the dependencies.

[ShortcutIndices](../RCompress/Algorithms/Waves/ShortcutIndices.lean) proves equality of parent walks on each short slice
and lifts it to all complete schedules. Prefix boundaries and
every optimal price set in the generic metric are preserved.
The statement includes nonpositive widths when no nonempty
issue is possible.

## A necessary separation

For history [3,7] and a single reference of distance two,
the output is 3. Clip the distance to one and the output
becomes 7. The legal schedule remains a one-byte direct issue.
`different` checks the counterexample in the kernel.
Use the clipped address only while pricing. Keep the real
address for the committed gather unless there is an additional
byte proof such as the [periodic rule](WavePeriodicRemap.md).

[WClipStudy](../WClipStudy.lean) checks short streams over distinct
preset values. Of 840 programs, 731 would change bytes on
improperly clipped replay. All 1,842 retained schedules from
the two price models are checked on the original inputs.
Reproduce [WClip](Data/WClip.csv) with `lake exe WClipStudy | cmp - Research/Data/WClip.csv`.

In a future implementation, a compressed scheduling index may
store a bounded distance or a terminal tag alongside an independent
operand source. Do not truncate or overwrite the token stream.
