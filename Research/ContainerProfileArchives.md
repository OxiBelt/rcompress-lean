# Extract once and answer all profile queries

[ArchiveDiagnostic](../RCompress/Formats/Container/Profiles/ArchiveDiagnostic.lean) relies on the fact that the framing profile does not change dictionary lookup, checksum interpretation or the payload transition. It keeps those other policy parameters fixed. Joining packet pieces changes neither the output nor the profile report. Requesting only the original profile at full body cap recovers the original one-shot archive extraction.

[NKReadStudy](../Experiments/NKReadStudy.lean) varies packetizations, grants and encoded body caps over both generated conventions in [NKRead](Data/NKRead.csv). Always require a selected-profile success before delivering to an application. This diagnostic never resolves a conflict by falling back to an unrequested interpretation. Reproduce with `lake exe ProfileArchiveStudy NKRead | cmp - Research/Data/NKRead.csv`.
