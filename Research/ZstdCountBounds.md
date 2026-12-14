# Exact packed sizes and a sharp five-byte payload bound

## Certify the directory capacity

The [byte directory](ZstdFlatCounts.md) checks that its payload
fits the address space. Can that check fail for either standard
family? The answer is no. The following sizes, including partial
last bytes, are now theorems.

| Family | Directory | Data | Sum |
| --- | ---: | ---: | ---: |
| Full | 1,122 | 55,928 | 57,050 |
| Direct | 1,122 | 19,887 | 21,009 |

[BandPeak](../RCompress/Prefix/BandPeak.lean) proves that
increasing the budget can only increase or preserve each
completion count, and hence each cumulative price. Therefore
the last budget in every nonempty interval determines its
minimum stride. Use the [certified polynomial
recurrence](ZstdClasses.md) to look up just that endpoint.
[ExactPayload](../RCompress/Cost/ExactPayload.lean) proves the
flat data length equals the sum of the rounded band lengths
under these strides. This reduces the numerical check to
374 entries per family, including empty ones. The kernel
reduces this expression to the table above. The bounds on
the start offset and the stride byte then force the constructor
to return a directory and payload pair for both families.
The equations describe the generated arrays, without an
assumption that the construction succeeded.

## Five payload bytes are sufficient and sometimes necessary

For width d and slot i in a byte-aligned band the starting phase
equals `d × (i mod 8) mod 8`. At most eight positions per
band cover every case. Test only existing slots when a band
is shorter. [FiveBytes](../RCompress/Cost/FiveBytes.lean)
combines this periodicity with the endpoint stride theorem
to certify both layouts. The generic six-byte bound for an
arbitrary unaligned 36-bit field drops to five in these two
specific geometries.

* Full table, level 1, offered population 4. A 34-bit first
  field already spans five bytes.
* Direct table, level 2, offered population 6. The second
  29-bit field starts five bits into the byte and needs five.

The lower bound is on covering the addressed field in
contiguous bytes at its prescribed location. Cached windows,
arithmetic recomputation and different layouts can change
the access count. The three-byte directory request is extra.

## Reproduction and handoff

`lake exe ZPeakStudy` regenerates the [read-length
histogram](Data/ZPeak.csv) by visiting every stored field.
Of 25,615 full-table fields, 170 require five bytes. Of 9,870
direct fields, nine do. This is an unweighted census. Runtime
rank or inverse requests need not sample fields uniformly.
A future implementation can either dispatch on the required
interval or load an available wider window with a bounded
fallback at the end. The Lean prototype extracts exactly the
covering interval. The five-byte result grants no right to
read beyond the supplied data.
