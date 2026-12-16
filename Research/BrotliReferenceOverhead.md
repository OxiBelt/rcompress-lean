# A lower bound on all non-prefix bytes

[FullBindings](../RCompress/Formats/Brotli/Reference/FullBindings.lean) combines the absolute prefix bound with shortest integer encoding. Three seven-bit groups cannot represent the prefix. Four suffice below the chosen split. Four fixed bytes, at least four length bytes and at least 130 binding bytes give the 138-byte common overhead. Add 131,100 word bytes and 769 recipe bytes.

These are lower bounds on any admitted wire. The threshold argument only needs one full binding and therefore remains valid when some bindings use other components. [LVMapsStudy](../LVMapsStudy.lean) reports the idealized layout arithmetic in [LVMaps](Data/LVMaps.csv). Reproduce with `lake exe LVMapsStudy | cmp - Research/Data/LVMaps.csv`.
