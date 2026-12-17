# A thirteen-byte file with two valid outputs

[ExampleClasses](../RCompress/Formats/Zlib/Preset/ExampleClasses.lean) emits a single match at distance three and length three. The copy is the whole three-byte preset. Both the input dictionary identifier and the output checksum therefore agree for the two choices. At CINFO zero and flag byte 60 the complete wire is `08 3c 00 0b 00 05 03 22 00 00 0b 00 05`. Preset bytes 01 02 01 and 02 00 02 each decode to themselves. With only the wire and the checked output checksum there is no unique answer for this catalogue.

This concerns the [preset contract of RFC 1950](https://www.rfc-editor.org/rfc/rfc1950.html#section-2.3). A surrounding format can specify an exact dictionary or an unambiguous family. The example does not impose a new rejection rule on a decoder already given one particular dictionary.

[NAWireStudy](../Experiments/NAWireStudy.lean) emits [NAWire](Data/NAWire.csv). For each valid flag byte it provides both echo inputs and one more vector addressing the final allowed distance. Construct the preset by appending the indicated number of decimal byte 99 to the hexadecimal prefix. The following external check invokes only the system zlib codec for vector validation.

```bash
python3 -c '
import csv, sys, zlib
rows = list(csv.DictReader(sys.stdin))
print(zlib.ZLIB_RUNTIME_VERSION, len(rows))
for row in rows:
    preset = bytes.fromhex(row["prefixHex"]) + bytes([99]) * int(row["count99"])
    stream = zlib.decompressobj(zdict=preset)
    out = stream.decompress(bytes.fromhex(row["wireHex"])) + stream.flush()
    assert stream.eof and not stream.unused_data and out.hex() == row["expectedHex"], row
print("all reference outputs and boundaries matched")
' < Research/Data/NAWire.csv
```

The checked environment reported zlib 1.3.2 and 102 matches. The decoder model, equivalence proof and generators are independent Lean code. Reproduce with `lake exe PresetWitnessStudy NAWire | cmp - Research/Data/NAWire.csv`.
