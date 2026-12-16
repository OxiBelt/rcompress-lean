# Select by price and emit the winning description

[MenuMinimum](../RCompress/Formats/Zstd/Huffman/Alternating/MenuMinimum.lean) filters unavailable quotes, selects a minimum by its numeric field and calls the chosen writer. Empty menus and failure of all entries return no result. Duplicate entries preserve the value and can multiply reported ties. A separately justified method cover is needed for an unrestricted optimum.

For M entries the selector evaluates M prices and serializes at most one winner. The Lean reference builds a list of bids. A port can keep a running minimum if it preserves the desired tie order. Include the costs of numeric preparation and the second pass through the winning method.

[KMSearchStudy](../KMSearchStudy.lean) compares every menu prefix with exhaustive materialization, including duplicates and invalid candidates, in [KMSearch](Data/KMSearch.csv). Reproduce with `lake exe KMSearchStudy | cmp - Research/Data/KMSearch.csv`.
