# Canonical representatives for unrestricted shifts

[CanonicalImage](../RCompress/Formats/Brotli/Scalars/CanonicalImage.lean) shifts the source by the period minus its phase. The pivot lands at zero, preserving every other group's relative residue. Even though there can be millions of possible displacements, the normalized byte string has the original length.

An index may cache this string and a phase for each source and mode. Comparing normalized words is linear in their length unless a separate indexing scheme is used. A digest may speed filtering but would require an exact equality check before accepting a collision.

[LSOrbitStudy](../LSOrbitStudy.lean) records the checks in [LSOrbit](Data/LSOrbit.csv). Reproduce with `lake exe LSOrbitStudy | cmp - Research/Data/LSOrbit.csv`.
