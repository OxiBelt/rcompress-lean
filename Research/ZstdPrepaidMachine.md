# A new suffix close with identical root prices

## Change a terminal interpretation

The transition machine now finishes by charging the
[all-literal completion](ZstdSuppliedPrefix.md) at its
own position. No token update depends on that choice.
[PrepaidMachine](../RCompress/Formats/Zstd/Joint/PrepaidMachine.lean) proves identical records by induction on token
streams. Hence row viability, which relies on those
records and legality rather than on the final charge,
is unchanged. The clipping proof still provides valid
entropy classes for each successor.

For a full expansion the prefix is empty. This restores
the original physical charge. For two aligned records
the all-literal part of the feasible order implies the
new terminal inequality by adding equal raw prefix charges.
These facts keep the ordinary circular search usable
without treating every suffix as a complete input.

## Changed rows

[ZPureStudy](../ZPureStudy.lean) compares 1,250 valid complete parses and 11,271
suffixes. All records and full prices agree. Auxiliary
prices change on 9,615 suffixes. The largest observed
increase is 120 scaled units on a 15-byte input.
Reproduce [ZPure](Data/ZPure.csv) with `lake exe ZPureStudy | cmp - Research/Data/ZPure.csv`. The comparison reports the
difference in charged completion semantics, not extra
bits transmitted at the root.
