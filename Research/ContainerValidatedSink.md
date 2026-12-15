# Validate and consume in lockstep

[ValidatedSink](../RCompress/Formats/Container/ValidatedSink.lean)
takes any frame consumer and places the
[early layout guard](ContainerEarlyLayout.md) before each
resource operation. Initialize the order state from the
flags alongside the user state. On a complete chunk, first
attempt the layout transition. Only a successful transition
permits the resource operation. Reject at close if layout
does not accept, otherwise return the user's closing result.

The successful fold of this pair agrees with performing
both individual folds over the same ordered located entries.
If any operation fails the final result is absent. The
theorem `combined` establishes the product law on parsed
frames. `inspect` lifts it to arbitrary input packets, and
`limited` retains the exact declared-body guard at smaller
caps. A collecting consumer recovers the entire original
inspector. A producer of resource results need not collect
the frame at all.

This equivalence is for pure, fallible state transitions.
A user callback can run before the complete directory agrees.
Buffer, isolate or make those effects reversible until final
success. The optimized algorithm can perform more work on a
bad file than checking the whole structure first, even though
it eliminates an intermediate list on valid files. The result
does not identify a unique cause or timing for rejection.

[LPairStudy](../LPairStudy.lean) uses two consumers. The first
can refuse a flag, a given number of chunk deliveries or a
close with no resources. The second deliberately collects
all parsed chunks for comparison. It tests all four profiles
and eight body-cap and callback-limit pairs. Of 384 cases,
240 passed structure, 90 of those failed the consumer without
additional body filtering, and 82 passed both the consumer
and the selected body cap. All 13,280 split tests agreed.
Replay [the table](Data/LPair.csv) with
`lake exe LPairStudy | cmp - Research/Data/LPair.csv`.
