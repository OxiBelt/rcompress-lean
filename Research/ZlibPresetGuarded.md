# Exact rejection before candidate analysis

[GuardedRecovery](../RCompress/Formats/Zlib/Preset/GuardedRecovery.lean) first separates the output checksum, then parses all raw tokens, checks feasibility and invokes the deferred trial only on success. The early refusals are justified by the impossibility of any successful candidate in the original semantics. This includes files whose checksum or tail is not in the right place.

Parsing precedes the resource screen. The gate bounds later projection work but does not bound the original input length or number of parsed tokens. A user requiring a stricter input-memory policy must still budget that stage separately.

[NDRejectStudy](../Experiments/NDRejectStudy.lean) compares two refill widths with direct enumeration on prefixes and one-byte extensions of five examples. [NDReject](Data/NDReject.csv) includes an excessive-distance case and empty output. Reproduce with `lake exe ProjectResultStudy NDReject | cmp - Research/Data/NDReject.csv`.
