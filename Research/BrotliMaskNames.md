# Sixty-five names for at most sixty-four bindings

[WordKeys](../RCompress/Formats/Shared/Masks/WordKeys.lean) gives the built-in words the index equal to the number of custom word lists. The internal total operation clamps larger indices to that last slot, which agrees with the baseline default lookup on unvalidated data. A valid binding never needs the clamp. This total helper does not broaden the file grammar.

An eight-bit index suffices, but a single 64-bit membership bitmap is one bit short when there are 64 custom tables and the built-in source is also addressable. Distinguish possible names from simultaneous references. A choice of transform group has no effect on word identity. Content equality across separate source names is deliberately outside this method.

[MHKeysStudy](../Experiments/MHKeysStudy.lean) examines all byte indices at each selected count, including the last custom entry, the built-in sentinel and every oversized value, in [MHKeys](Data/MHKeys.csv). Preserve the independent transform selector during every reattachment. Reproduce with `lake exe SharedPoolStudy MHKeys | cmp - Research/Data/MHKeys.csv`.
