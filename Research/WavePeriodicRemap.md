# Jumping by bounded multiples of a match distance

## Address formula

For offset i within a match of positive distance d, let C be
a local ceiling on **additional** history use. Take

    q = min(max(0, floor(C/d)−1), floor(i/d))
    new distance = (q+1)d.

If C is smaller than d the original distance remains valid.
When the ceiling permits all repetitions, this rule reads the
same periodic seed as the [within-copy gather](RollingHistory.md).
When the ceiling binds, a later lane can still read from an
earlier repetition in the current match.

[PeriodicRemap](../RCompress/Algorithms/Waves/PeriodicRemap.lean) proves arithmetic feasibility and maximality. Applying the
independent copy equation q+1 times yields the original byte.
The first q links remain in the same match. The final link can
reach preset data or the output of a different token. The proof
does not require that those previous bytes were compressible or
that the source was a literal. `accurate` covers full token
streams, including the empty stream.

## Practical constraints

The extended distance is at most max(C,d). To respect an actual
history limit clamp C to that limit and admit the original token
first. A smaller working set than the wire window may justify
a lower local ceiling. The total charge must include any extra
reads from older portions of a circular buffer.

[WRemapStudy](../WRemapStudy.lean) compares the distance at each position with exhaustive
multiples and compares the result to periodic expansion. The 416
rows cover distances through 32 and thirteen ceilings through
256. Reproduce [WRemap](Data/WRemap.csv) with `lake exe WRemapStudy | cmp - Research/Data/WRemap.csv`. Computing both quotients per
byte is a reference formulation. The ceiling quotient is fixed
per token, and the position quotient changes only at period
boundaries.
