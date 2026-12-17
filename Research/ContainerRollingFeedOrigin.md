# Preserve the source interval through a full feed

[SourceOrigin](../RCompress/Formats/Container/Rolling/SourceOrigin.lean) transports the one-step result through lexicographic recursion over the parser. An incomplete production leaves the same input origin and defers validation. A completed stream also stays readable until explicit delivery. This separation is what allows the caller to extract bytes that will be lost during the subsequent ring update.

[OECursorStudy](../Experiments/OECursorStudy.lean) exercises empty and nonempty packets around the first window and a larger second batch in [OECursor](Data/OECursor.csv). Input packet count and compressed content chunk count are independent. Reproduce with `lake exe ChannelSpanStudy OECursor | cmp - Research/Data/OECursor.csv`.
