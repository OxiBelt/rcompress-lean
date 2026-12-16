# Isolate the two positive width commands

[IsolatedWidth](../RCompress/Formats/Deflate/Coupled/IsolatedWidth.lean) works on a price-labelled command grammar. A change from zero
to one cannot use a repetition of the previous width. At the start
of the stream the previous symbol is absent, so a leading one
also requires a direct command. The middle zero string must be
nonempty to justify the second cut.

The proof retains the previous value after each cut. It leaves
the widths after index 256 together. This avoids inventing a reset
at the literal and distance tree boundary. Use the adjacent case
i = 255 separately wherever this lemma is applied.

[KCIsolatedStudy](../KCIsolatedStudy.lean) reports the component prices for the interior placements
in [KCIsolated](Data/KCIsolated.csv). These are executable certificates at one price vector. Reproduce with `lake exe KCIsolatedStudy | cmp - Research/Data/KCIsolated.csv`.
