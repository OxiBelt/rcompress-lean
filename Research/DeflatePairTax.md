# A four-bit premium for three busy leaves

[PairTax](../RCompress/Formats/Deflate/Coupled/PairTax.lean) uses the scaled area of a one-bit code. At most one
of three active leaves fits at depth one. The other two
each pay at least one additional bit on each use. The
argument also works when extra leaves share the alphabet.

Use counts two for direct ones, L for long zero commands
and Z for the cheaper representative of the two small zero
symbols. The result addresses the exact boundary where the
earlier three-bit lower premium left an unachievable saving.
[KCTariffStudy](../KCTariffStudy.lean) checks 324 fitting depth triples per count setting.
[KCTariff](Data/KCTariff.csv) tracks premiums over the base bill including the
seven extra bits of each long command. Reproduce with `lake exe KCTariffStudy | cmp - Research/Data/KCTariff.csv`.
