# Move a downward-closed test across pruning

Two pruning schedules can choose different representatives of the
same cost. The desired law concerns lists, including the identity of
the surviving representative. Let P be inherited by **every** weakly
better element. In particular tied representatives agree on P.

[DownwardSelection](../RCompress/Algorithms/Waves/DownwardSelection.lean) first commutes the filter with inserting one item. A retained
item cannot lose its blocker to the filter. A discarded item cannot
remove a retained incumbent. The incomparable case proceeds down the
list unchanged. Induction on the insertion sequence proves ordered
equality and a subsequence result. The theorem requires neither a
total order nor distinct input entries.

[JDownStudy](../JDownStudy.lean) enumerates words on four tagged items including a tied pair.
With the reversed threshold, a group containing scores zero and one
loses the one to the zero before the latter fails the filter. Four of
the sixteen two-item words already disagree. Reproduce [JDown](Data/JDown.csv) with
`lake exe JDownStudy | cmp - Research/Data/JDown.csv`.

Before moving a filter through another order, check the implication
in the better direction, including equality. Filtering by provenance
or a tag that is invisible to the preference may change the winner.
