# Certify the ten-byte repeat witness

## Two runs

Take six zeroes followed by four ones. The winning
parse is a literal zero, a distance-one copy of length
five, a literal one and a distance-one copy of length
three. Both commands have positive literal counts.
Repeat value one is valid for each and preserves the
initial history.

[TenBytes](../RCompress/Formats/Zstd/Reverse/TenBytes.lean) uses a finite kernel reduction over all expansions
and all forward assignments. The certificate compares
the literal and sequence sizes via a proved equation
with the actual writer. Every explicit payload costs at
least ten bytes. Every tagged payload costs at least
nine, and equality forces the winning parse. The exposed
witness attains both bounds under the two pricing rules.

## Reproduce and transfer

[YTenStudy](../YTenStudy.lean) additionally compares each price with serialized
bytes. Of the 57 assignments across 22 parses, the
winning parse admits five. One of those reaches nine
bytes. Reproduce [YTen](Data/YTen.csv) with `lake exe YTenStudy | cmp - Research/Data/YTen.csv`.

The direct lower bound transfers any legal rebasing and
schedule to the maximal periodic program for the same
parse. Consequently the minimum issue count at the
nine-byte payload is the cost of executing that single
program. A different price can have a lower issue count.
The theorem leaves width symbolic for this reason.
