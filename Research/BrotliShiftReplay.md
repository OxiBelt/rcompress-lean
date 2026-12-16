# Predict one field and verify it in the original walker

[AbsoluteTarget](../RCompress/Formats/Brotli/Scalars/AbsoluteTarget.lean) predicts a candidate by extracting the phase difference and discarding all but its low 16 bits. A successful parameter must share this residue at the supported stride. The signed test and full key equality are both validated by replaying the predicted field and comparing exact bytes.

This bounds calls to the original transform at one, even on an impossible query. The pivot must still be found and the candidate materialized. For cached banks, comparing summaries may be cheaper. For early mismatches an online filter may save further work. [LSGateStudy](../LSGateStudy.lean) separates the three outcomes in [LSGate](Data/LSGate.csv). Reproduce with `lake exe LSGateStudy | cmp - Research/Data/LSGate.csv`.
