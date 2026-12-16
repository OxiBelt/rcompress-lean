# An end-to-end writer for fixed regular cuts

[StreamBuilder](../RCompress/Formats/Zstd/Templates/Schedule/StreamBuilder.lean) clips the requested width w into 1 through 131,072. For a source of length N, take floor(max(N−1,0)/w) full slices before one final slice. Empty input therefore gives one legal empty block. The resulting frame length is at most six plus N plus three bytes per slice.

Run the planner backwards on this fixed partition and then emit forwards. The chosen price is an optimum for this partition only. The current reference materializes the source chunks and logs. A later bounded variant processes only a fixed batch before committing. Frame concatenation resets the entropy state.

[KQStreamStudy](../KQStreamStudy.lean) also appends a separately encoded one-byte frame in [KQStream](Data/KQStream.csv). Reproduce with `lake exe KQStreamStudy | cmp - Research/Data/KQStream.csv`.
