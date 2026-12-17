# Writer transfer to the scheduled inflater

[GrowthWriter](../RCompress/Algorithms/Reservation/GrowthWriter.lean) combines the [reader equality](ReservationRawStream.md) with the established writer proofs. The selected writer compares full byte sizes for its three candidates. These theorems transfer the chosen payload without assuming that it was the smallest possible DEFLATE representation outside that menu.

[NYWriterStudy](../Experiments/NYWriterStudy.lean) exercises each representation separately in [NYWriter](Data/NYWriter.csv), including their automatic selection. The zero-input control may have no smaller nonnegative output budget. Appending one byte must fail the strict whole-input interface. Reproduce with `lake exe ScheduledRawStudy NYWriter | cmp - Research/Data/NYWriter.csv`.
