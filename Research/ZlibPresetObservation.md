# Reading one backward position through a legal block

[FirstObservation](../RCompress/Formats/Zlib/Preset/FirstObservation.lean) uses the first equality of the independent copy relation. The source of output position zero is in the old history, regardless of dependencies among the next two positions. A missing source cannot produce any legal result. With a present source the periodic specification constructs all three output bytes. Strict probe acceptance includes the end marker and an empty trailing suffix.

These are finite conformance witnesses for a codec. They do not establish that a particular message reads every available position. They establish what a possible future message can request.

[NAGetStudy](../Experiments/NAGetStudy.lean) compares the result with a direct chronological index on binary histories through length seven. See [NAGet](Data/NAGet.csv). Reproduce with `lake exe PresetReachStudy NAGet | cmp - Research/Data/NAGet.csv`.
