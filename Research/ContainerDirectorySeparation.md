# A common-length family with distinguishable directory suffixes

For n nonempty regions of radix k, use the
[padding construction](ContainerAddressFamily.md).
Append a canonical directory naming the expected entries,
then a footer with omitted total and a pointer to the
directory. The policy sets the extended bit according to
its explicit convention. For a fixed k and n that pointer
is independent of the digits.

[DirectorySeparation](../RCompress/Formats/Container/DirectorySeparation.lean)
uses these sufficient range assumptions.

    0 < n
    5+(k+3)n < 2^63
    2+14n < 2^63

Every resource address is below the first bound. Each entry
requires at most nine bytes for the pointer, one for the length
and four copied bytes. The directory also needs the tag and
zero repeat pointer. This explains the second bound on bytes.
It is conservative for small addresses.

## Universal cross-check

Given two digit lists X and Y of length n, concatenate the
prefix of X with the directory and footer of Y. The parser
recovers a grammatical frame for **every pair**. Data chunks
have the same widths and padding total in each region. The
directory position is correct for both. There is no repeat
metadata. Insertion at the end of the content has no effect
on the listed positions. Hence the independent list of
expected entries remains exactly the directory computed
from X.

The directory condition accepted by layout inspection forces
the unique directory actually present to equal the expected
one. By injectivity this implies X = Y. Conversely a matched
file is accepted by the structural round-trip theorem for the
[verified placement writer](ContainerDirectoryWriter.md).
This separates rejection by the directory comparison from
syntax failure. The argument depends on the particular
insertion point and the nonempty-resource premise.

[LSepStudy](../LSepStudy.lean) crosses all pairs in seven
finite grids and two conventions. All 31,368 materialized
files parsed. The independent inspector and incremental
early validator agreed on 512 accepts and 30,856 rejections.
Every matched file had zero declared content. Replay
[the table](Data/LSep.csv) with
`lake exe LSepStudy | cmp - Research/Data/LSep.csv`.

For a read-once consumer that cannot revisit the prefix,
a stored summary must answer the suffix belonging to each
candidate. Hash collisions require resolution if error-free
validation is required. A seekable input or an external
archive of earlier data changes the available information
and the corresponding memory question.
