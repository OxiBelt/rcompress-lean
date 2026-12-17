# Exact joint capacity for independent preset pairs

[JointMinimum](../RCompress/Formats/Zlib/Preset/JointMinimum.lean) allows a joint encoder to exploit arbitrary structure. If two saved values agree, each position must answer the entire finite query basis the same way. Thus the code lists are equal. Decode every number below 11^n to digits and replace the digits with their witness pairs. This embeds all ranks into the proposed state space.

The bound grants the vector length to the reader. It applies to independently selected pairs. A catalogue with repeated shared members, symmetry constraints or a known grouping can require fewer states. The subsequent one-sample group method exploits exactly such a restriction.

[NBJointStudy](../Experiments/NBJointStudy.lean) cycles the witness list from three offsets and checks every position. [NBJoint](Data/NBJoint.csv) includes unbounded natural ranks for the comparison at nineteen entries. Reproduce with `lake exe PresetRadixStudy NBJoint | cmp - Research/Data/NBJoint.csv`.
