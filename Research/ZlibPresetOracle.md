# The independent known-preset catalogue relation

[AllowedPresets](../RCompress/Formats/Zlib/Preset/AllowedPresets.lean) uses [RFC 1950 §2.3](https://www.rfc-editor.org/rfc/rfc1950.html#section-2.3) for the surrounding format's role in designating permitted dictionaries. The oracle considers no dictionary and every supplied dictionary. A bare stream can use no dictionary even for an empty list. A stream with FDICT requires a matching supplied preset through the original independent grammar.

The catalogue result is an additional application interface for callers who know a set but lack a unique choice. It describes possible outcomes over those inputs. It must not silently substitute a different dictionary when a protocol specifies an individual one.

[NCOracleStudy](../Experiments/NCOracleStudy.lean) enumerates subcatalogues with repetitions, empty outputs, both kinds of preset disagreement, unknown IDs and malformed words. [NCOracle](Data/NCOracle.csv) verifies invariance under reverse order and duplicate removal. Reproduce with `lake exe CatalogueReferenceStudy NCOracle | cmp - Research/Data/NCOracle.csv`.
