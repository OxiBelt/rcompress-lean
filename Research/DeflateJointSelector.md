# A certified descending selector

## Connect abstract activations to real edges

[JointSelector](../RCompress/Formats/Deflate/JointSelector.lean) derives interval conditions from the existing indexed
graph. Each admissible interval has positive distance within
the effective window and includes every length from three to
its actual maximum, bounded by 258. The longest upper endpoint
defines the descending pass. The actual active distance list
at length n is characterized by the existence of a covering
span, as proved using the [activation identity](DeflateJointActivation.md).

Soundness follows by selecting only an existing distance.
For coverage, take any offered copy. Its active distance has
a final representative in the [price array](DeflateJointBuckets.md).
At sufficient history the [saturated comparison](DeflateJointSaturation.md)
proves the corresponding real token can replace the original
in every earlier context without increasing either cost. A
literal maps to itself. The result implements the [selector
contract](DirectFilteredTable.md) with a guard on the history
and width.

## Observations

[FSelectStudy](../FSelectStudy.lean) checks all admitted edges in 84 graph settings, using
the full coding and transfer comparator for each replacement.
Of 206,708 edge occurrences, 89,577 are retained by the bank
and 82,726 by the pairwise interval method. The bank outputs
more at 430 positions. Output count and construction work are
separate objectives. A single pass over an array can preserve
redundant alternatives, especially where the short and far
keys can have the same physical price. Reproduce [FSelect](Data/FSelect.csv)
with `lake exe FSelectStudy | cmp - Research/Data/FSelect.csv`.
