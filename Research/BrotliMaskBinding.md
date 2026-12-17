# Sharing rows and preserving every occurrence

[StagedBindings](../RCompress/Formats/Shared/Masks/StagedBindings.lean) uses the binding position when asking the policy for a limit. Two byte-identical bindings may therefore carry different requests. Reduce those requests by word key and bind each page to its original transform selector. Equality with independent page construction establishes legality, and the projection theorem preserves both multiplicity and order.

The executable prepares a single pool before mapping it over the binding list. When porting, table identity must include the dictionary file and word name. A resolver cannot survive replacement of that dictionary without rebuilding the mapping. The extra capacity seen by a colder binding can only increase coverage under this immutable policy.

[MHMatchStudy](../Experiments/MHMatchStudy.lean) checks different reuse periods, transform selectors and caps. The slot comparison in [MHMatch](Data/MHMatch.csv) counts requested entries before pooling and initialized entries after pooling. It excludes descriptors, alignment and the original dictionaries. Reproduce with `lake exe SharedPoolStudy MHMatch | cmp - Research/Data/MHMatch.csv`.
