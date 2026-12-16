# Find the last new question

Using the very last question as an adversarial pivot fails when
it was asked before. Choose the key whose first appearance comes
last among the distinct keys. Its preceding prefix omits that key.
The prefix and the pivot together contain every distinct key of
the full path.

[ProbeLast](../RCompress/Algorithms/Waves/ProbeLast.lean) proves existence by extending a finite sequence on the
right and retaining the old pivot when the new key already occurs.
Combine that decomposition with
[causality](LZProbeTranscript.md). If only the pivot answer
changes, the new execution still asks all the former distinct
questions. It may ask others as well.

[JLookStudy](../JLookStudy.lean) uses stable duplicate removal, finds the corresponding
prefix and checks both required set properties. Reproduce [JLook](Data/JLook.csv)
with `lake exe JLookStudy | cmp - Research/Data/JLook.csv`. Repetitions are permitted throughout. Distinct-key
accounting is why preserving first occurrences suffices.
