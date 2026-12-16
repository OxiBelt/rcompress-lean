# Characterize calendar tokens in the graph

A copied length n sees all distances whose longest admitted
match reaches n. [SkylineGraph](../RCompress/Formats/Deflate/Learned/SkylineGraph.lean) proves this membership characterization
through a descending iteration with ascending output order.
The complete copy phase ends at length three. Available literals
are filtered separately and placed before those copies.

Equality of scalar and parallel calendar emissions is preserved
when attaching the literal prefix. No sorting of output tokens
is needed between these implementations.

[JSkyGraphStudy](../JSkyGraphStudy.lean) checks positions on a source with long constant regions
and a corresponding preset. It verifies every selected token
against the actual graph and book predicate. Reproduce [JSkyGraph](Data/JSkyGraph.csv)
with `lake exe JSkyGraphStudy | cmp - Research/Data/JSkyGraph.csv`. This stage establishes membership and relative order
inside the new solver. Replacement of omitted tokens is a further
obligation.
