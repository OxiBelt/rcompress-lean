# Count merge comparisons and retained commands

## Charge the local work

[MergeMeasure](../RCompress/Formats/Zstd/Reverse/MergeMeasure.lean) attaches two counters to the right fold. Each
step inspects one original token and the folded head.
A distance comparison is charged only when both
are copies. A successful comparison removes exactly
one command. For T tokens and M original commands
the sum of distance comparisons and remaining commands
is bounded by max(T−1,0) + M.

This sum counts two kinds of work. It excludes token
classification, distance arithmetic, memory traffic,
traceback, literal encoding, FSE transitions and the
cost of the original parse. The executable model retains
an output list. Its proof counts operations rather than
bytes allocated by the runtime.

## A case against unconditional overhead

[UMeterStudy](../UMeterStudy.lean) compares uniform, alternating, literal-separated
and seven-copy runs. With 1,024 uniform copies the pass
keeps one command. Alternation requires the same 1,023
tests but keeps all commands. Seven-copy runs retain
147. Inserting a literal between each copy removes all
copy-to-copy distance tests while increasing token
traffic. Reproduce [UMeter](Data/UMeter.csv) with `lake exe UMeterStudy | cmp - Research/Data/UMeter.csv`.

For a future implementation consider maintaining the
last copy while constructing an already ordered parse.
When parse construction itself excludes the offending
boundary, an extra normalization pass would do
unnecessary work. Prove that structural invariant
before relying on it.
