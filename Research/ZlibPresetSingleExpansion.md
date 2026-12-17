# At most one final expansion

[SingleRecovery](../RCompress/Formats/Zlib/Preset/SingleRecovery.lean) composes the transfer criterion with the proven key-to-output map. The resulting implementation expands one key on a unique answer. Empty and ambiguous branches never call the final expander. A successful key cannot fail its reconstruction under the same budget.

The count covers final materialization. A checksum-only pass still interprets the token stream for each attempted history. It may inspect many intermediate values and has its own storage costs. A small set with one candidate or an early conflict can favor direct decoding.

[NDSelectStudy](../Experiments/NDSelectStudy.lean) includes eight repeated successful entries and mixtures with equal IDs but different valid outputs. [NDSelect](Data/NDSelect.csv) compares accepted occurrences, distinct results and final expansion counts. Reproduce with `lake exe ProjectResultStudy NDSelect | cmp - Research/Data/NDSelect.csv`.
