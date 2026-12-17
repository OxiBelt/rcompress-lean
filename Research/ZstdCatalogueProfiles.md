# Explicit policies for reserved dictionary identifiers

[PublicProfiles](../RCompress/Formats/Zstd/Catalogue/PublicProfiles.lean) records the tension between [RFC 8878 §3.1.1.1.3](https://www.rfc-editor.org/rfc/rfc8878.html#section-3.1.1.1.3) and [§5](https://www.rfc-editor.org/rfc/rfc8878.html#section-5). For nonzero IDs the reserved bands are 1 through 32,767 and 2^31 through 2^32−1. Zero is the decoder's default-selection convention. A formatted dictionary itself cannot carry zero.

Local use permits explicit private arrangements. Assigned use requires the caller's exact source for a reserved number. Strict use excludes reserved numbers even with an assignment. Requiring byte-for-byte source identity is a conservative catalogue design decision. It can exclude distinct spellings with equivalent effects. The [IANA discussion in §7.4](https://www.rfc-editor.org/rfc/rfc8878.html#section-7.4) concerns association with a particular dictionary. This implementation does not establish an external registration or access any registry.

[Erratum 9223](https://www.rfc-editor.org/errata/eid9223) was held for document update in the recorded snapshot. Local availability can be studied separately from public distribution. Do not promote this proposal into a verified correction or infer distribution rights from a successful lookup. See also [§6](https://www.rfc-editor.org/rfc/rfc8878.html#section-6) for media-type guidance.

[NHScopeStudy](../Experiments/NHScopeStudy.lean) uses synthetic assignment functions in [NHScope](Data/NHScope.csv), including both sides of each reserved boundary. The values are test labels only. Reproduce with `lake exe CatalogueInstallStudy NHScope | cmp - Research/Data/NHScope.csv`.
