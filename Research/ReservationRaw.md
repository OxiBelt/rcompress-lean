# Scheduled expansion behind the DEFLATE wire reader

[GrowthInflate](../RCompress/Algorithms/Reservation/GrowthInflate.lean) takes the existing [byte-to-token reader](../RCompress/Formats/Deflate/LiveRead.lean) as the syntax stage. A completed token sequence and exact remainder are passed to the [scheduled expansion](ReservationPayload.md). The same declarative expansion condition characterizes both implementations, giving equality before the byte stream theorem is used. A whole token list is resident in this experiment.

[NYRawStudy](../Experiments/NYRawStudy.lean) includes empty input, complete and truncated stored and fixed blocks, incorrect length complements and a reserved block kind in [NYRaw](Data/NYRaw.csv). Of 900 calls, 480 returned a payload and suffix, while 420 refused. This layer tests exact on-wire acceptance within the existing rule interpretations. Reproduce with `lake exe ScheduledRawStudy NYRaw | cmp - Research/Data/NYRaw.csv`.
