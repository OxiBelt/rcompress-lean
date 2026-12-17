# Stage affix checks around one shared table

[StagedEntries](../RCompress/Formats/Shared/Search/Share/StagedEntries.lean) binds the chosen core procedure, required output length and two affixes at construction. The common directory is constructed only when the projected length is positive and at least one member requests it. Complete omissions retain only the constant result. A rank table remains local to its class.

A future implementation can store one immutable family directory handle with multiple readers. Separate the handle from the affix-specific state. The exact function equality supplies the contract for replacing a previously independent page.

[LYEntryStudy](../Experiments/LYEntryStudy.lean) records the checks in [LYEntry](Data/LYEntry.csv). Reproduce with `lake exe BrotliSharingStudy LYEntry | cmp - Research/Data/LYEntry.csv`.

**Execution caveat.** These are function equalities. A partially applied Lean function can delay evaluation to the call that supplies the last argument. Inspection of the generated code showed that this reference implementation can repeat the posting-table construction. For a resident implementation, materialize the core plan and any posting map in a data record before exposing the reader.
