# The incremented predecessor need never be stored

## Separate the derived value from the key

Consider an arbitrary domain D containing every requested
distance. All explicitly stored requirements must lie in D
or be open. The [predecessor inverse](ZstdBoundaryPacking.md)
can demand d+1, which may be outside D. Crucially this
appears in the **first** slot of the derived fresh state.
A backward match tests that field against its required
distance before retaining the lower two requirements.
A backward literal selects only the positive case.

[PackedRepeatKeys](../RCompress/Formats/Zstd/Reverse/PackedRepeatKeys.lean) proves closure under every such extension, including
inconsistent transitions. The stored positive pattern
introduces d itself or no new value. The normalized tag
does not affect the property. Thus D can be the block
window, the actually requested distance set or another
known admissible superset.

## Boundary evidence

For distance 131,071 and value three the kernel checks
a stored triple with a bound third slot 131,071. Its
derived fresh requirement starts with 131,072. Use a
wider temporary or a checked bound in a future port.
Truncating the intermediate to 17 bits would turn it
into the wrong condition.

[YBoundStudy](../YBoundStudy.lean) checks 2,592 transitions including 1,428 viable
results. All 2,959 inspected stored slots belong to the
supplied domain. In 119 cases the derived first requirement
does not. Reproduce [YBound](Data/YBound.csv) with `lake exe YBoundStudy | cmp - Research/Data/YBound.csv`.
