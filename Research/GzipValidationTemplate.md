# Every indispensable probe on the chain template

The [trace bound](GzipValidationTradeoff.md) allows
the reader to follow different branches when answers
change. To understand that transition, first determine
the information available on the exact input where
a saving is desired. Fix l ≤ 251. Use the layout
with first length l and 255 more subfields containing
252 payload bytes each.

[ValidationTemplate](../RCompress/Formats/Gzip/ValidationTemplate.lean) defines sensitivity by a single-position
change preserving the input length and turning
acceptance into rejection. Such a position must be
read by every correct deterministic reader. Otherwise
the changed input would follow the identical trace.

## Witnesses

- Setting a second identifier byte to zero makes
  the identifier reserved.
- Extending the first payload by two bytes puts
  the next second identifier on a zero high byte.
- Shortening an interior payload to 251 bytes
  leaves a one-byte final fragment or a new record
  whose second identifier is zero.
- Raising an interior high byte to 255 requests
  more data than remains in the region.

Induction through the unchanged leading records
transports the interior witnesses to absolute
positions. The earlier forcing theorem supplies
the converse. Reading all 767 specified positions
suffices for this instance. The baseline pays
768, so any improvement spends exactly 767 and
cannot include the first high byte. This holds
regardless of the order chosen by the reader.

## Handoff and test

The shape makes late discrepancies important.
When the first high byte is changed to 255,
the entire chain becomes payload of one legal
record. The same interior corruption that would
reject the template can then leave the whole
region valid. Falling back without using earlier
answers can be particularly expensive.

[GTemplateStudy](../GTemplateStudy.lean) exercises all 767 mutations on ten template
lengths up to 65,535 bytes. All reject in the original
layout. Every interior mutation becomes acceptable
after the large initial jump. The largest observed
excess on the simple fallback is 767 probes. The
count concerns validation and excludes full header
checksum verification.

Replay [GTemplate](Data/GTemplate.csv) with `lake exe GTemplateStudy | cmp - Research/Data/GTemplate.csv`.
