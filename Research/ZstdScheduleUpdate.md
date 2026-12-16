# Updating only the origins with a positive reuse gain

[ForwardWitness](../RCompress/Formats/Zstd/Templates/Schedule/ForwardWitness.lean) rewrites each active row with an extension of the old effective ticket, including the old common fallback. Leave inactive private entries in place. Lookups always compare a private entry with the current common one. A newly dominant common ticket can therefore improve all results without writing all rows.

Build all proposals from the same suffix state. Feeding an already updated ticket to another proposal could inadvertently use a block twice. Updating the common entry last or preserving a snapshot avoids that issue.

[KQStepStudy](../KQStepStudy.lean) checks that unchanged private entries remain byte-for-byte identical as Lean values in [KQStep](Data/KQStep.csv). Reproduce with `lake exe KQStepStudy | cmp - Research/Data/KQStep.csv`.
