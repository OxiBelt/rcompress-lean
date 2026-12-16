# Bound the last address at each extra-bit width

[ExtraSpan](../RCompress/Formats/Brotli/Reference/ExtraSpan.lean) isolates the leading contribution of the direct range and the scale of the postfix bits. Taking the maximum over row parity, residue and extra value gives the bound. At zero extra bits the expression reduces to NDIRECT. Initial short symbols require the separate maximum with 16.

Use the endpoint to reject impossible configurations without materializing a symbol list. The upper bound alone does not prove every smaller address is encodable or that an endpoint survives the extended cutoff.

[LUReachStudy](../LUReachStudy.lean) records the checks in [LUReach](Data/LUReach.csv). Reproduce with `lake exe LUReachStudy | cmp - Research/Data/LUReach.csv`.
