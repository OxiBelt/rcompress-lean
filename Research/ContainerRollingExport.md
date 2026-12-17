# Produce identical archives and remaining credit

[RollingArchive](../RCompress/Formats/Container/Rolling/RollingArchive.lean) folds through matching resource states and checks both the live stream and the repeated metadata condition at export. The equality includes notes, hidden resources, stored offsets and remaining credit. Comparing visible data alone could miss a wrong dictionary source or incorrect metadata.

The sink is also meaningful on a caller-supplied parsed frame, but that alone does not validate its framing. [OERunStudy](../Experiments/OERunStudy.lean) uses three schedules, three key configurations and eight allowances on six frame shapes in [OERun](Data/OERun.csv). File claims require the additional structural checks. Reproduce with `lake exe ChannelUnionStudy OERun | cmp - Research/Data/OERun.csv`.
