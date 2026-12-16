# A physical block frontier with both escapes

## Characterize what the block choices cover

The physical set includes any valid plain block, raw or
run-length, and any direct schedule of its supplied bytes.
It also includes all [compressed payloads](ZstdStoredSearch.md)
within the transmitted limit, including all admitted
dependency rewrites, shifted upward by three header bytes.
The issue measure counts output commitment only.

[AdmittedFrontier](../RCompress/Formats/Zstd/Joint/AdmittedFrontier.lean) proves both directions of the optimum at full search
depth. A compressed candidate at least as large as the
shortest plain alternative is covered by the plain block,
using [schedule reuse](WavePlainIssues.md). Otherwise
the scaled parser has a covering price with a payload
no larger. That price passes the strict filter and fits
the block. One final Pareto pass suffices. At restricted
depth the menu still covers the plain fallback and always
has at least one efficient action.

## Controls

[ZAdmittedStudy](../ZAdmittedStudy.lean) uses the complete product for every binary string
through seven bytes at widths two, four and eight. It adds
nine longer four-symbol periodic requests at lengths 11,
13 and 15, priced by complete token enumeration with the
verified direct planner. The 774 requests give 776 efficient
prices and eleven compressed choices. Both 13 and 15 bytes
at width eight have two efficient compressed prices.

The reference compares raw and repeated bytes separately
and uses direct quotient arithmetic for supplied output.
Reproduce [ZAdmitted](Data/ZAdmitted.csv) with `lake exe ZAdmittedStudy | cmp - Research/Data/ZAdmitted.csv`. Tiny sources often favor plain
blocks. No inference to other coding modes, block boundaries
or realistic throughput is made.
