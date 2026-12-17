# The exact header returned at each position

[SampleWindows](../RCompress/Formats/Brotli/Snapshots/Pages/SampleWindows.lean) splits the packed directory before the desired entry. The number of preceding descriptors times three is its byte address. Previously proved serialization facts recover the little-endian header, with the low sixteen bits providing the page start and the high byte giving the stride. The cumulative payload bound prevents carry into the stride field.

The start need not strictly increase. A zero-width page consumes no payload, and the next page can therefore begin at the same byte. The lookup must use the stride and the selected page number instead of inferring length by searching for a strictly larger start.

[MLFewStudy](../Experiments/MLFewStudy.lean) compares every recovered pair with running byte offsets and the independently built segment list. The table in [MLFew](Data/MLFew.csv) includes empty rows and final partial pages. Reproduce with `lake exe LabelPagesStudy MLFew | cmp - Research/Data/MLFew.csv`.
