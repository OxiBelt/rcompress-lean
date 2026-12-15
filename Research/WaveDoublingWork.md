# Skipping the longest universally resolved prefix

## A guaranteed omission

After r stages a descriptor has followed 2^r predecessors.
No one-based index at most 2^r can remain live. In [DoublingWork](../RCompress/Algorithms/Waves/DoublingWork.lean),
`trim` retains this initial region while updating the rest.
Keep old lane numbers for the suffix. Although the prefix no
longer needs to be **updated**, a suffix entry may still read
its resolved value. Physically discarding those descriptors
would invalidate the proof.

`equivalent` proves byte-for-byte descriptor equality for every
stage of the trimmed path. `sharp` shows that a larger universally
settled prefix is impossible by inspecting the very next cell of
a distance-one chain. The uniform quantifier ranges over legal
inputs. A decoder with actual distance information can often
freeze more.

## Costs

For n lanes and r updates, the trimmed update budget is

    sum over j < r of max(0,n−2^j).

When 2^r ≤ 2n this is nr+1−2^r. This covers the least worst-case
budget for every nonempty width. The number of still active
internal addresses in a distance-d run is max(0,n−2^j d)
before stage j+1. `budget` bounds all active lookups by the
trimmed updates and `attained` gives equality at distance one.

[WCostStudy](../WCostStudy.lean) compares trimmed and full tables at every intermediate
stage for 253 width and distance pairs. At n = 258 and d = 32,
1,032 dense updates reduce to 1,017 trimmed updates, of which
552 have internal addresses. At d = 257 a single update is
active but the data-independent rule would offer 257 lanes.
Reproduce [WCost](Data/WCost.csv) with `lake exe WCostStudy | cmp - Research/Data/WCost.csv`.

A list take and append can copy the retained prefix. The count
models descriptor updates, excluding such traversal, map creation
and copying. A port should separately cost any masks, shuffles,
loads, stores and predicate checks. Savings in lane operations
may leave the number of issued instructions unchanged.
