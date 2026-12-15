# An exact padding frontier under payload caps

The [least-width writer](ContainerPaddingSize.md)
minimizes length-field bytes at a specified physical
span. A receiver that admits at most c declared
payload bytes puts pressure in the opposite direction.
The two costs should remain separate.

[PaddingLengths](../RCompress/Formats/Container/PaddingLengths.lean) studies one padding chunk occupying t bytes
under the full §4 varint grammar. Let m be the
unconstrained minimum field length. A field of
width k leaves a payload of t−k zero bytes. The
set of feasible widths is exactly

    max(m, t−c) ≤ k ≤ min(9, t).

It is nonempty precisely when t is positive,
t ≤ 2^63+8 and t ≤ c+9. Increasing a feasible
width reduces the payload and increases numeric
capacity, so there are no internal gaps. Every
feasible width gives one wire spelling by the
fixed-count digit theorem. The inverse proof
`image` recovers the choice from any admitted
padding word carrying the stated payload size.

## Cost and limits

A port can compute the lowest feasible width with
one max after the ordinary width selection. Use
saturating natural subtraction or check c ≥ t.
The mathematical upper bounds involving c+9 need
widening if c is itself a large machine integer.
The optional frontier enumerates at most nine
values. A wider header always saves exactly as many
payload bytes as it adds field bytes, so no two
choices strictly dominate in those two coordinates.

This is a model of admission by declared payload
size. A reader that streams zero checks with a
countdown needs different memory accounting.
Additional high zero groups are nonminimal and
require an accepting grammar. Neither memory use
nor CPU throughput follows from physical size alone.

## Evidence

[PChoiceStudy](../PChoiceStudy.lean) enumerates all nine candidate widths for
103,362 small size and cap pairs, plus 825 near
each of nine radix boundaries. Of 110,787 cases,
50,610 reject. There are 473,924 feasible choices
and 3,064 cases where the selected header must grow.
The maximum increase is eight bytes. The test
decodes each selected field before a fixed tail
without materializing enormous zero runs.

Replay [PChoice](Data/PChoice.csv) with `lake exe PChoiceStudy | cmp - Research/Data/PChoice.csv`.
