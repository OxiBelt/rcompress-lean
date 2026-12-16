# A lookup that no map-free source can preserve across contexts

[ChangedPriority](../RCompress/Formats/Brotli/Reference/ChangedPriority.lean) probes local ID 8,355,839. At context one, promoting the final binding makes this ID use the omission recipe. Its address drops to 10,453,081. At context zero the same ID uses identity and the three-byte result instead needs the final global slot at 536,871,001.

The impossibility proof quantifies over every map-free source. It concerns preserving the original lookup function at fixed addresses. Rewriting the commands or specializing for a certified subset of contexts remains possible. [LVSwitchStudy](../LVSwitchStudy.lean) tests the predicted cross-application failures separately from the proved lookup inequality in [LVSwitch](Data/LVSwitch.csv). Reproduce with `lake exe LVSwitchStudy | cmp - Research/Data/LVSwitch.csv`.
