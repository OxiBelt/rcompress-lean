# Release terminal history without losing the final decision

[GrowingFeed](../RCompress/Algorithms/Reservation/GrowingFeed.lean) branches on parser state. It preserves a still-uninitialized cursor, flushes a live one and retires a completed one. Hand pending output to the consumer before draining. Draining after completion preserves the suffix and cumulative produced count. A caller must still check the end decision after its final input.

[OAFeedStudy](../Experiments/OAFeedStudy.lean) puts a delivery boundary between an arbitrary raw prefix and a second block that copies it, then tries extra bytes after the completed stream. [OAFeed](Data/OAFeed.csv) sums retained counts across strategies at each measurement point. Each trial runs separately. The sum provides no estimate of simultaneous residence. Reproduce with `lake exe GrowingStreamStudy OAFeed | cmp - Research/Data/OAFeed.csv`.
