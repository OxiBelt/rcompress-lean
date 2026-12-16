# Bound live rows by the active distance alphabet

## From viable copies to finite demands

For a suffix of length n at position i, let c be the
search allowance and w the positive issue width. A
viable copy references a distance in 1 through c.
This follows from the independent expansion relation
and the maximum required history of the entire suffix.
Recovering the tagged path and excluding impossible
transitions puts each stored requirement inside the
[finite alphabet](ZstdChoiceSearch.md) of size

    A(c) = 4c³ + 7c² + 4c + 1.

[ChoiceFrontier](../RCompress/Formats/Zstd/Reverse/ChoiceFrontier.lean) pairs this catalog with the position-sensitive
header count H from the compact tariff. Applying the
row profile bound to the product gives at most

    H(i,n) · A(c) · (n+1) · w

labels on a frontier. The final factors allow different
price residues and decoder room. This counts labels
in one row. It excludes retained paths, edge generation,
list nodes, work to compare candidates and temporary
allocations. Multiplying by a bound on live positions
only bounds the label count in a circular table.

## Why a dense array is unattractive

[YTableStudy](../YTableStudy.lean) checks every live requirement and row length for
two sources under three history budgets. At c = 9
there are 3,520 potential requirements and at most 76
observed in any row. At c = 0 exactly one is possible.
The bound admits many inconsistent combinations of
positions, headers and prior histories. Reproduce the
69 observations in [YTable](Data/YTable.csv) with `lake exe YTableStudy | cmp - Research/Data/YTable.csv`.

For a future implementation, first restrict the distance
alphabet, then consider sparse grouping by requirement.
Retain the comparison inside a group. Distinct incoming
histories can still make the same physical price useful.
