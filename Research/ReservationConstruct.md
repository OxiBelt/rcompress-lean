# A bounded executable schedule for every ceiling

[UniformSchedule](../RCompress/Algorithms/Reservation/UniformSchedule.lean) keeps an ascending capacity and a reverse allocation list. If the next full step reaches the target, clip that last step to the ceiling and return. Otherwise keep the untruncated step and continue with the proved potential. Each recursive call consumes one unit of fuel and increases the capacity. The executable policy does not build the unused infinite extension.

[NMPathStudy](../Experiments/NMPathStudy.lean) exercises individual and simultaneous binding of held and transient limits. [NMPath](Data/NMPath.csv) includes event count and total writes. Its mathematical allocation sequence can be generated without allocating any of the represented byte arrays. The final horizon cost need not be least among all uniformly admissible constructions. Reproduce with `lake exe ReservationJointStudy NMPath | cmp - Research/Data/NMPath.csv`.
