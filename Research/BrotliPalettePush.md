# Inserting a mask and emitting its rank together

[CombinedStep](../RCompress/Formats/Brotli/Snapshots/CombinedStep.lean) performs one linear lookup among the current distinct mask values. Use the index as the next output label on a hit or append. An insertion into a full table fails. The updated label stream equals the positions of all prior stamps in the new table, so no secondary search over the original sequence is necessary.

The comparison metric is the lesser of the lookup index plus one and the number of occupied entries. An unsuccessful lookup visits the occupied entries only. Track the counter for research or remove it in a later implementation once the work accounting is independently checked.

[MKPushStudy](../Experiments/MKPushStudy.lean) initializes buffers at every occupancy from zero to each of eight capacities through 64. It tries every known value and two absent values. Checks in [MKPush](Data/MKPush.csv) include the first index beyond current occupancy. Reproduce with `lake exe PaletteDiscoveryStudy MKPush | cmp - Research/Data/MKPush.csv`.
