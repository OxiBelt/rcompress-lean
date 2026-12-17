# Factor the content machine from the framing profile

[PolicySeparation](../RCompress/Formats/Container/Profiles/PolicySeparation.lean) changes the convention and trailing-padding choice while keeping the resolver, checksum key, serialized dictionary rules and prefix ordering fixed. Inspecting the transition definition shows that those latter parameters alone govern reference selection, continuations and accumulated resources. Structural recursion then lifts equality through the complete list of positioned chunks.

[NKPolicyStudy](../Experiments/NKPolicyStudy.lean) examines raw data, ordinary compressed data, inserted padding, a central directory and a footer. [NKPolicy](Data/NKPolicy.csv) compares the exported records, completion flag and residual charge for every profile. This is the content layer passed a given list of entries. Outer admission still checks the framing rules. Reproduce with `lake exe ProfileConversionStudy NKPolicy | cmp - Research/Data/NKPolicy.csv`.
