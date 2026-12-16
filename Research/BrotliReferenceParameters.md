# The complete configuration space for a single reference

[DistanceMode](../RCompress/Formats/Brotli/Reference/DistanceMode.lean) considers an explicit first distance with the initial recent cache and a singleton distance code. NPOSTFIX is p in 0 through 3 and NDIRECT is b·2^p for a four-bit b. The distance fee is the fixed symbol-field width plus the extra bits of the chosen symbol. A singleton prefix code consumes no further path bits.

[Alphabet sizes](https://www.rfc-editor.org/rfc/rfc7932.html#section-3.3) and [simple codes](https://www.rfc-editor.org/rfc/rfc7932.html#section-3.4) define the ordinary charge. [RFC 9841 §6](https://www.rfc-editor.org/rfc/rfc9841.html#section-6) changes the theoretical alphabet and imposes a separate upper bound on the distance represented by any symbol with maximal extra bits. For p=3 and b=15, the extended row has 1,128 theoretical entries but only 1,056 active ones. Use the former for field size and the latter for legality.

[LUModeStudy](../LUModeStudy.lean) records the checks in [LUMode](Data/LUMode.csv). Reproduce with `lake exe LUModeStudy | cmp - Research/Data/LUMode.csv`.
