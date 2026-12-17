# Bound interval reads and reversals across a channel

[OverflowCharge](../RCompress/Formats/Container/Rolling/OverflowCharge.lean) adds one potential for queued payload and one for reversed elements. A transfer reads enough to cover the immediate committed slice and any new queue contents, less the old queue. A rear rotation can spend only elements put in reversed storage. The inequalities telescope across successful requests, including zero-byte claims.

The bound counts the two named operations. It excludes scanning and copying the requested list prefix, literal preview work, bit parsing and ring updates. [OEWorkStudy](../Experiments/OEWorkStudy.lean) varies the release quantum across five raw data blocks and an empty terminal marker in [OEWork](Data/OEWork.csv). Reproduce with `lake exe ChannelClaimStudy OEWork | cmp - Research/Data/OEWork.csv`.
