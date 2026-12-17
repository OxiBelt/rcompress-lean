# Choose the shortest field at fixed frame form

[ShortestField](../RCompress/Formats/Zstd/Catalogue/Relabel/ShortestField.lean) specifies the candidate set separately, including nonminimal ID forms. The size and window widths are fixed, leaving only the dictionary selector. Its minimum width is zero at zero under the chosen default convention, one through 255, two through 65,535 and four thereafter through the unsigned 32-bit maximum. See [RFC 8878 §3.1.1.1.3](https://www.rfc-editor.org/rfc/rfc8878.html#section-3.1.1.1.3).

[NIEmitStudy](../Experiments/NIEmitStudy.lean) emits all four raw field widths and compares reader agreement and byte count in [NIEmit](Data/NIEmit.csv). Changing to a larger new ID can increase size. Later planning considers the weighted sum over a series. Minimizing over different content-size forms is a separate [header frontier](ZstdHeaderMenu.md) problem. Reproduce with `lake exe RelabelHeaderStudy NIEmit | cmp - Research/Data/NIEmit.csv`.
