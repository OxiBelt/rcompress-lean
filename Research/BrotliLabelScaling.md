# Scaling width prefixes to byte addresses

[RelativeOffset](../RCompress/Formats/Brotli/Snapshots/Pages/RelativeOffset.lean) uses the minimal-page theorem to show every predecessor of a live page has full length. For a full 8u-label page of width w the rounded byte expression reduces to uw exactly. Thus the sum of previous widths times u is a byte address, without any per-page rounding corrections.

The same calculation at the end of the last partial page could extend beyond the data. Its stored cumulative width still gives the true stride by differencing. Use the real word count for the final access check, and use the rounded final payload length for size accounting.

[MLSizeStudy](../Experiments/MLSizeStudy.lean) tests units from one through 32 at exact multiples and partial boundaries. The final overhang column in [MLSize](Data/MLSize.csv) retains cases where using the nominal end as a physical bound fails. Reproduce with `lake exe LabelEndpointsStudy MLSize | cmp - Research/Data/MLSize.csv`.
