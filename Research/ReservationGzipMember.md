# Exact gzip member and trailer parsing

[GrowthMember](../RCompress/Algorithms/Reservation/GrowthMember.lean) preserves the existing gzip header reader, processes the DEFLATE payload at a fresh 32,768-byte ceiling, then checks both CRC-32 and ISIZE. The [suffix result](ReservationRawStream.md) ensures no trailer bytes were consumed by payload decoding.

[NYGzipStudy](../Experiments/NYGzipStudy.lean) uses plain headers and all five defined flag bits in [NYGzip](Data/NYGzip.csv). It preserves a three-byte sentinel suffix, rejects every shorter prefix and flips one bit independently in each of the eight trailer bytes. This inherits the base header reader's handling of the optional extra payload. A stricter subfield convention remains a separate profile. Reproduce with `lake exe ScheduledWrapStudy NYGzip | cmp - Research/Data/NYGzip.csv`.
