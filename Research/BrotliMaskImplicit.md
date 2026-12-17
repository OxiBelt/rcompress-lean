# The last interval needs no lookup under a validating consumer

[ImplicitLast](../RCompress/Formats/Brotli/Snapshots/ImplicitLast.lean) stops comparing when only one interval remains and passes the residual to it. A singleton list takes zero weight reads. On an oversized index the raw choice can be invalid, so the correct interface includes a mandatory residual check. The proof covers zero-width intervals and arbitrary downstream result types.

A singleton of width one and input one witnesses the danger of exposing this as an ordinary lookup. The immediate checker rejects. The deferred selector returns a provisional child with residual one. A client must validate that residual before returning a successful result or performing irreversible output.

[MJLastStudy](../Experiments/MJLastStudy.lean) enumerates small interval profiles and appends three excess indices per profile in [MJLast](Data/MJLast.csv). Both the false provisional choices and the savings remain visible. Counts isolate weight reads, with no estimate for branch prediction. Reproduce with `lake exe MaskPeakStudy MJLast | cmp - Research/Data/MJLast.csv`.
