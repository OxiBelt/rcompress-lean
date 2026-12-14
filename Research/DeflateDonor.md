# A strict length-258 leaf without retraining

In a compatible block the extra spelling may be the only
way to send length 258 directly. [Fixed fallback](DeflateStrictTransfer.md)
can then be expensive. Consider a dynamic literal/length
tree containing 284 and the end marker, without 285. Use
the complete-tree policy. Keep the distance book unchanged.

## Two local edits

If the original width vector is 286 entries long, drop
its final zero. Otherwise it already has 285 entries
because symbol 284 is active. Pick any active symbol i
of width w.

- **Transfer** its slot to the new symbol 285. Set width
  i to zero. The donor must be unused in the strict
  token stream. In particular never transfer the end marker.
- **Split** its slot between i and 285. Both widths become
  w+1. This also works on the end marker. It requires w < 15.

Both operations preserve Kraft mass, including when
the two new positions are far apart. Rebuild canonical
codes. Reusing old bit patterns after a width change
can corrupt even symbols whose own width stayed fixed.

[ReplaceUnit](../RCompress/Prefix/ReplaceUnit.lean) proves
the generic identity with scaled integer masses.
[TreeUpdate](../RCompress/Formats/Deflate/TreeUpdate.lean)
rules out the singleton exception and proves truncation
safe. [RevisedTree](../RCompress/Formats/Deflate/RevisedTree.lean)
proves both updates produce legal, writable books. This
is a structural test. Before committing a transfer check
the histogram against actual use of the donor.

## The best universal split guarantee

A complete tree with at most 285 leaves has an active
leaf of depth at most eight. Otherwise at precision 15
the available mass is at most 285 × 64 < 32,768.
[DonorBound](../RCompress/Cost/DonorBound.lean) proves
there is always a split giving 285 at most nine bits.
This applies even when every active symbol is used.

[ChangeBook](../RCompress/Experiments/ChangeBook.lean)
constructs a tree with exactly 256 active leaves of depth
eight. Every split there gives nine. This establishes
sharpness for this edit family. It says nothing about
global retraining. A separate tree has 284 at depth 15,
where splitting that particular symbol would violate
the format limit.

## Executable checks

`lake exe DTradeStudy` tries all 570 symbol and operation
pairs on each of three trees. For all 543 structurally
legal edits it writes and parses the dynamic header,
compares the two width vectors and checks the ordinary
item parser on a distance-one length-258 copy.
[Results](Data/DTrade.csv) include a flat-tree split
with header length 294 and another costing 314 bits.
Even identical new leaf widths can carry different
metadata charges. These are syntactic item tests.
An actual distance-one match needs history.

The search can scan at most 285 donor widths with two
tests per position. A direct implementation that copies
the tree and rebuilds the header each time pays up to
570 additional tree and header construction costs.
For payload selection one can first rank candidates
by their frequencies and widths. Include header bits
separately when optimizing the transmitted block.
