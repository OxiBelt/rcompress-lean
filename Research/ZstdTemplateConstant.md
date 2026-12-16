# Exact book bytes from a range lookup

[FastPrice](../RCompress/Formats/Zstd/Templates/FastPrice.lean) takes the upper price from the last endpoint and a lower bound from the first on the same table. The two prices coincide. This proves equality throughout the interval. The ordered band prices then transfer the extrema-based selection rule to the compact writer.

The hot price calculation needs only the group lookup. The bit emitters remain necessary for the winning plan unless the implementation stores precomputed bytes. Avoid running the inverse FSE recurrence for rejected offers.

[KPCertStudy](../KPCertStudy.lean) reports the three equal lengths and the exact gain over the balanced benchmark in [KPCert](Data/KPCert.csv). Reproduce with `lake exe KPCertStudy | cmp - Research/Data/KPCert.csv`.
