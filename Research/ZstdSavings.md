# Exact byte steps in a Zstandard series

[PriceSeries](../RCompress/Formats/Zstd/PriceSeries.lean)
replaces the quadratic all-caps fallback with the ordered
[savings sweep](SeriesSweep.md). Under a common threshold
the [two-cap rule](ZstdSeriesBills.md) still applies.
`Archive.curve` and `Archive.bills` have precisely the
same members. The [emitter and credit proofs](ZstdArchive.md)
therefore apply to every point returned by either route.
One implementation visits test caps in a different order,
so use the reported peak when selecting a point.

## Price classification

[HeaderSteps](../RCompress/Formats/Zstd/HeaderSteps.lean)
shows that an effective local event can have only two origins.
Its threshold must be strictly above the row's least feasible
peak. Changes at or below the global floor are discarded.

* With size required, a smaller-window counted declaration
  switches to a segment at the exact content count. The count
  exceeds 1024. Both forms use the same size width, so skipping
  the descriptor saves exactly one byte.
* With size omission allowed, the smaller window can instead
  be a segment. The cheaper alternative is the grid header
  without size. Subtracting the extra window byte from the
  segment's size field leaves a positive saving of 1, 3 or 7.
  Counts below 256 give no positive saving. The jump occurs
  at the rounded demand and requires that the segment's count
  be below this grid window.

Dictionary ID and checksum are identical within the comparison.
The classification depends on the three base forms and canonical
widths. There is no claim about adding or removing checksums,
changing dictionary contents or permitting block edits.

## Tight cardinality

[AllSavings](../RCompress/Cost/AllSavings.lean) proves
that positive above-floor events with distinct thresholds
all survive. [RisingHeaders](../RCompress/Cost/RisingHeaders.lean)
takes counts 1025 through 1024+n with lower bounds 1024,
known size and the HTTP window limit. Each has one effective
event at its own count. This gives n+1 points for every n
up to 8,387,584. It rules out an unconditional constant-size
frontier at increasing caps. This result is about requests.
The companion construction realizes the requests on wire.

Run `lake exe ZTariffStudy` for the
[synthetic sizes](Data/ZTariff.csv). With 4,096 requests,
4,096 changes produced 4,097 points and the merge recurrence
charged 24,576 comparisons. The two endpoint header totals
are 28,672 and 32,768 bytes, at windows 5,120 and 1,024
respectively. The input counts stay within the two-byte
size field for that experiment.

For [corpus results](Data/ZTariffCorpus.csv), run
`.lake/build/bin/ZTariffStudy .research-cache/corpus/*.bin`
in a C-locale shell. The harness compares both algorithms
for all 20 groups. The reported sort tests are those of the
sweep even for a group eligible to use the linear shortcut.
For the 4,096-byte block-local encoder, declaring the count
yields ten live changes and eleven points. Preserving the
unknown sizes yields no changes and a single 66-byte header
bill. The columns `cheap_bytes` and `floor_peak` are distinct
extrema and may come from different frontier points.
