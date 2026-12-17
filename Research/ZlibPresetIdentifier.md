# Separate the preset identifier from the active history

[PresetEnvelope](../RCompress/Formats/Zlib/Preset/PresetEnvelope.lean) factors the [RFC 1950](https://www.rfc-editor.org/rfc/rfc1950.html#section-2.2) wrapper through its independent grammar. The two header octets are known. The body costs eight bytes in addition to the raw payload. Both four-byte fields are checked, and an exact file has no extra suffix. FLEVEL changes and the two additional legal FCHECK choices do not alter this statement.

Retaining only a suffix for backreferences is allowed after checking the identifier. Recomputing DICTID from that suffix is a different operation and can reject the intended preset. The output integrity field excludes the preset.

[NAHeaderStudy](../Experiments/NAHeaderStudy.lean) places a nontrivial byte before one full window of identical bytes and exercises the farthest distance. Each valid FDICT header checks correct and shortened presets and insufficient output in [NAHeader](Data/NAHeader.csv). Reproduce with `lake exe PresetEquivalenceStudy NAHeader | cmp - Research/Data/NAHeader.csv`.
