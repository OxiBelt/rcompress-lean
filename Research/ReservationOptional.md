# All defined gzip flags under scheduled replay

[GrowthOptional](../RCompress/Algorithms/Reservation/GrowthOptional.lean) uses a fresh history per member and transfers the full header premise to the member theorem. A gzip optional flag can alter the bytes or the need to check a header checksum. It does not change the growth rule's distance semantics. In particular the optional header remains outside the history supplied to DEFLATE.

[NYMetadataStudy](../Experiments/NYMetadataStudy.lean) uses valid FEXTRA subfields and optional strings when indicated by the flags in [NYMetadata](Data/NYMetadata.csv). It tests a second member, rejects a final extra byte and alters a header byte under FHCRC. The check does not imply that every implementation applies identical subfield diagnostics. Reproduce with `lake exe ScheduledWrapStudy NYMetadata | cmp - Research/Data/NYMetadata.csv`.
