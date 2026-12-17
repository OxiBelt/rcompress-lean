# Static command resolution through packed rows

[WordResolution](../RCompress/Formats/Brotli/Snapshots/WordResolution.lean) separates first-unit editing, generic actions and whole-word edits. On a whole-word hit project the pair and execute against the original bytes. A miss uses direct scalar application. The table never substitutes representative payload for a source word. The transformation's lead and trail bytes remain outside that computation.

Resolve an ordinal by dividing by the row population and selecting the word by remainder. A zero population or nonexistent rank still fails. Walking the dictionary list subtracts logical capacities exactly as before, independent of the chosen cache size or layout.

[MKSourceStudy](../Experiments/MKSourceStudy.lean) uses two repeated dictionary types and a zero-transform source with rotating layout choices. It checks starts and ends of capacity intervals, near-cap indices and base lengths outside the static reference domain in [MKSource](Data/MKSource.csv). Reproduce with `lake exe PaletteLayoutsStudy MKSource | cmp - Research/Data/MKSource.csv`.
