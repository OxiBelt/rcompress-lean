# An empty message observes the identifier

[SmallestMessage](../RCompress/Formats/Zlib/Preset/SmallestMessage.lean) composes the proved minimum raw length with the four-byte DICTID and output checksum. A final fixed block containing only the end marker attains this bound at every window. The result is empty and imposes no demand on prior values, yet checking the declared dictionary is still essential.

The wire budget b in this series refers to raw capacity. The complete frame cap is b+10 and the suffix after CMF and FLG has cap b+8. Header validity and FDICT are premises. For a different header a different identifier policy can apply.

[NAShortStudy](../Experiments/NAShortStudy.lean) checks two different equal-ID presets, a different-ID dictionary and an absent dictionary. [NAShort](Data/NAShort.csv) includes all twelve-byte vectors as decimal octets. Reproduce with `lake exe PresetEquivalenceStudy NAShort | cmp - Research/Data/NAShort.csv`.
