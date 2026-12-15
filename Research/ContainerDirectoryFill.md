# Filling every legal directory size with four-byte headers

## Deriving the count

Use a resource whose full copied header is four bytes, starting at
offset five and repeated at stride four. Each directory row needs
the copy, an address and a field for the copy length. Each field
may occupy at most nine bytes. A row therefore occupies at most
22 bytes. The tag and repeated pointer together need at most ten.
For a requested extent n ≥ 8, the minimum positive row count is

    1 + floor(max(0,n−11) / 22).

[DirectoryFill](../RCompress/Formats/Container/DirectoryFill.lean) proves the lower bound by measuring arbitrary spellings in
the independent row grammar. For the converse write every row
except the first at its full width. The first has address five
and length four. At shortest width these two fields, the copy,
the tag and a zero repeated pointer take eight bytes. Increase the
pointer width first, then the copy length width, then the repeated
pointer width. That supplies 24 additional positions. Consecutive
counts overlap because the row increment is only 22. The last actual
resource address and the first free position remain below 2^63 over
the entire input range.

This is a family of valid stress vectors. It deliberately uses
nonminimal fields and is not a recommended compressor layout.
Minimality concerns the number of four-byte copied headers for
the prescribed body size. A directory with other header lengths
can behave differently. The proof so far is at the directory layer.

## Evidence and costs

[KFillStudy](../KFillStudy.lean) checks materialized bodies at every extent 8 through 512
and six further boundaries through 16,385. It checks size,
parser equality, header values and all smaller positive counts.
The twenty large cases in [KFill](Data/KFill.csv) check scalar arithmetic only.
At 2^63−1 the predicted count is 419,244,183,493,398,900 and the
first free position is 1,676,976,733,973,595,605. No experiment
materializes that input.

Planning needs fixed arithmetic and three saturating increments.
Emission writes the prescribed byte count. For future tests generate
large cases as streams and retain the arithmetic plan separately.
Reproduce with `lake exe KFillStudy | cmp - Research/Data/KFill.csv`.
