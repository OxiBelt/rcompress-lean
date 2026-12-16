# A complete writer for a single nonempty static reference

[SharedStream](../RCompress/Formats/Brotli/Reference/SharedStream.lean) combines the legal window header, a final compressed block, the command and byte packing. For a budget below the output extent, uniqueness of the decoder at a common larger budget rules out a different shorter output. The theorem also permits a valid noncanonical length spelling of the same shared dictionary.

[LUEmitStudy](../LUEmitStudy.lean) uses existing custom and built-in fixtures and compares to Shared.One.emit. The last column of [LUEmit](Data/LUEmit.csv) records success under the deliberately short limit, so false is expected. The totals concern separate singleton payloads. They do not include the dictionary cost, nor predict a general compressor's ratio. Reproduce with `lake exe LUEmitStudy | cmp - Research/Data/LUEmit.csv`.
