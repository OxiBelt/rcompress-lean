# Sharp mask-word limit and an eight-kibibyte ceiling

[WordMasks](../RCompress/Formats/Brotli/Snapshots/Order/WordMasks.lean) fixes the rolling codec to an unsigned 16-bit word. The array contains one slot per eight original positions. The bound assumes packed payload and a single physical copy. The original input, temporary registers, the active search array and any reward table are separate. A boxed layout or copy-on-write alias can cost more.

At the maximum length there are 4,095 useful units, 4,096 slots and eleven doubling passes. The independent test uses a periodic input, so a complete period of that input is sufficient to obtain its mask even on long pages. The formal word proof applies to all admitted rows.

[MRSmallStudy](../Experiments/MRSmallStudy.lean) varies the alphabet from one through sixteen labels and checks the logical byte ceiling in [MRSmall](Data/MRSmall.csv). Reproduce with `lake exe RangeMasksStudy MRSmall | cmp - Research/Data/MRSmall.csv`.
