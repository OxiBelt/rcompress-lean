# Safe writes into the current coverage table

[InplaceStage](../RCompress/Formats/Brotli/Snapshots/Order/InplaceStage.lean) uses a bounded natural-number fold from index zero. The write predicate is exactly the current bit. At a set bit, the read partner has that bit clear, so it survives every prior update even though its numerical index is smaller. The destination itself has yet to be visited. The proof works on arbitrary arrays and arbitrary counter codecs for the touched entries.

Preservation of clear-bit positions is stronger than an argument based only on ascending addresses. It permits reusing a single logical array. The implementation should retain unique ownership while writing, avoid keeping a snapshot of every stage and separate successive bits with an ordering barrier. A language runtime can still copy arrays. Neither physical uniqueness nor race freedom of a particular backend follows from the functional proof.

[MOInplaceStudy](../Experiments/MOInplaceStudy.lean) explicitly replays every prefix and every position and distinguishes write opportunities from numerical changes in [MOInplace](Data/MOInplace.csv). Reproduce with `lake exe ZetaLayersStudy MOInplace | cmp - Research/Data/MOInplace.csv`.
