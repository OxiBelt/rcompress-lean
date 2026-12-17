# Byte-identical policies under different training data

[PricedWriter](../RCompress/Formats/Shared/Search/Share/PricedWriter.lean) constructs the active set once per family and reuses the resulting class choice functions. The arbitrary-strategy refinement already proves that a cost decision cannot change the selected stream. This includes an incorrect prediction of later demand, although its cost may of course differ.

The four tariffs include uniform weights, two asymmetric models and a completely indifferent zero vector. [LZPayloadStudy](../Experiments/LZPayloadStudy.lean) keeps every workload, volume and selected activation in [LZPayload](Data/LZPayload.csv). Scalar minima can omit efficient tradeoffs when the feasible set is discrete. Reproduce with `lake exe BrotliFileStudy LZPayload | cmp - Research/Data/LZPayload.csv`.

The logical setup charge assumes a selection evaluated once for the complete family. Function-valued strategies serve as specifications. In a strict executable, store the chosen paths as data before any per-job or per-target traversal. Partial application alone does not force this scheduling property.
