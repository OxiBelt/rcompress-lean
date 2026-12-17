# When a page touches two label bytes

[PageFootprint](../RCompress/Formats/Brotli/Snapshots/Pages/PageFootprint.lean) first projects the header back to the actual slice and proves that moving its byte-aligned origin preserves the field span. Every local label is a label from the source row, so the earlier four-bit access theorem applies unchanged. A three-bit index can straddle. Four-bit indices remain nibble aligned within their page.

The header traffic assumes independent random requests without caching a decoded descriptor. A sequential scan could amortize it across each page. The table of representatives is a further access. Keep these traffic components separate from the stored directory size.

[MLProbeStudy](../Experiments/MLProbeStudy.lean) uses five periods and records the word count at each stride in [MLProbe](Data/MLProbe.csv). The zero column counts live positions on zero-width pages. Reproduce with `lake exe LabelPagesStudy MLProbe | cmp - Research/Data/MLProbe.csv`.
