# Construct all shortest one-byte headers

[ShortCatalogue](../RCompress/Formats/Deflate/Coupled/ShortCatalogue.lean) uses the two leaves 1 and 18 in the code-length alphabet.
Both have price one. Place exactly two long zero commands and
three direct unit widths. In the interior the long commands
encode i and 255 − i zeros. At either endpoint, split the sole
long gap as 117 + 138.

The catalogue is a finite proof over 24 indices. The underlying
literal book is constructed independently of script execution.
The distance alphabet is [1]. Check command application, exact
script price and legal trees before constructing a model.
[KCCatalogueStudy](../KCCatalogueStudy.lean) prints all these header and payload sizes in [KCCatalogue](Data/KCCatalogue.csv). Reproduce with `lake exe KCCatalogueStudy | cmp - Research/Data/KCCatalogue.csv`.
