# Consume a shortened ring from the oldest live byte

[CompactFeed](../RCompress/Algorithms/Reservation/CompactFeed.lean) uses validation-first execution for the packet contents and the shortened drain for history. The result equals the original consumer for every input, including unsuccessful files. A caller still observes the final status only after checking the suffix.

[OCFlowStudy](../Experiments/OCFlowStudy.lean) first fills a window of 1,008, 2,032 or 4,080 bytes. A new raw batch can exceed the window. A final coded block copies exactly the window at the maximum backward distance. Expected output is the first prefix, the entire second batch and its last window. [OCFlow](Data/OCFlow.csv) includes split and joined packet layouts with the same wire bytes. Reproduce with `lake exe CompactReaderStudy OCFlow | cmp - Research/Data/OCFlow.csv`.
