# A valid 64-way mask-sharing example

[MaskCampaign](../RCompress/Formats/Shared/Masks/MaskCampaign.lean) proves validity of a serialized example and keeps all 64 address ranges intact. Each binding requests 2,048 base entries per length, enough to saturate every built-in population. All select one immutable word source. The separate construction calls for 6,914,048 logical mask bytes and the pooled construction for 108,032. The difference is 6,806,016 bytes or 850,752 entries.

The example deliberately maximizes repeated source identity. It makes no claim about typical dictionaries. Its 64-fold saving applies to this mask payload alone. An implementation should retain the source and transform data separately, keep the page views in binding order, and allocate the masks once per referenced word key. No wire bytes or reference IDs change.

[MHObjectStudy](../Experiments/MHObjectStudy.lean) tries five base lengths, all 64 binding origins, four transform ranks and both endpoint words at two physical table layouts. Charges 0 and 1,024 choose grouped inspection. Charge 16,320 exercises direct inspection. Each case in [MHObject](Data/MHObject.csv) checks the decoded bytes, the baseline interpreter and a limit short by one. Reproduce with `lake exe SharedReuseStudy MHObject | cmp - Research/Data/MHObject.csv`.
