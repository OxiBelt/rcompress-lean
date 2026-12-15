# An exact price window without traceback

## Price-only service

The [reconstruction engine](WaveScheduleTable.md) stores earlier
prefixes so it can return a path. If the consumer needs only the
minimum price, remove the path component before computing a
minimum. `Roll.project` in [WaveWindow](../RCompress/Algorithms/Waves/WaveWindow.lean) proves the commuting law.
The reference scalar price at prefix e is `Roll.value`.

Store the empty-prefix price first. At the next endpoint e every
positive candidate width a asks for D(e−a). Age one is therefore
the cost of the old prefix. The ring holds the latest W results,
where W is the greatest mode width. Read every needed price
before overwriting its oldest cell. The current result is also
available separately, including the empty prefix at width zero.
The engine stores optional naturals and leaves an infeasible
prefix absent.

`prefixState` proves the combined invariant over every prefix of
a legal operation stream. `final` gives ring capacity and exact
price equality, including failure. This stage bounds the number
of slots. The values themselves can grow with the total number
of operations. It cannot reconstruct a full schedule after old
positions are overwritten.

## Checks and transfer

[WWindowStudy](../WWindowStudy.lean) varies six menus, three rate laws, five input patterns
and sixteen lengths. It checks the reconstruction engine and,
through length four, also evaluates the independent exhaustive
oracle. At width 32 and length 4,096 only 32 earlier results are
retained. Reproduce [WWindow](Data/WWindow.csv) with `lake exe WWindowStudy | cmp - Research/Data/WWindow.csv`.

The recurrence needs at most one earlier result per positive
mode and one ring push per endpoint. This excludes the boundary
engine and any growing output accumulator. If a caller will
later require a trace, retain a predecessor log, replay selected
parts, or use the full table with an explicit space budget.
