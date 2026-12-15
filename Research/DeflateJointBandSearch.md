# Joint DEFLATE search with a guarded length sweep

## Decision rule

Use the [compact activation scan](DeflateJointCompact.md) when
the effective history is at least 2w−2 at positive width w.
Otherwise use the [interval filter](DirectSpanFilter.md).
The first branch has a sharper price-class bound. The second
works without a saturation assumption. The guard expresses
applicability, not a prediction that either path wins in
native execution. All original methods remain available.

[JointBandSearch](../RCompress/Formats/Deflate/JointBandSearch.lean) composes the selector contract with the [joint workload](DirectPackedSearch.md)
and proves identical price sets at the same graph depth.
`byte_exact` projects the result through byte rounding on
complete graphs. `realized_compact` separately establishes
the actual bytes and task counts and both the conventional
fixed reader and logical direct replay. The caller must
supply enough visit depth for unrestricted coverage.

## Evidence

[FPolicyStudy](../FPolicyStudy.lean) compares 180 cases with an empty example, high literal
symbols, repeated and periodic data, a preset, and limits on
both sides of the threshold. The guard takes the bank path
78 times. All 251 bit pairs and 237 byte pairs match the
original solver on the chosen graph. Two bit-level witnesses
change under ties. Both sets of physical witnesses are
serialized and checked, giving 502 successful replay pairs.
Reproduce [FPolicy](Data/FPolicy.csv) with `lake exe FPolicyStudy | cmp - Research/Data/FPolicy.csv`.
