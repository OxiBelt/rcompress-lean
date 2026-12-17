# The exact contract for replacing a static lookup

[PreparedCopy](../RCompress/Formats/Brotli/Segmentation/PreparedCopy.lean) takes a resolver of three natural numbers returning optional bytes. Faithfulness is defined directly against ordered dictionary lookup. The decoder recomputes the available history after inserting literals, delegates the entire local and shared span to the existing interpreter, and subtracts the span plus one only on the static branch.

Static output length is checked after transformation. A stale page prepared for different sources would violate the faithfulness premise. Bind each resolver to exactly the source set from which it was compiled. The proof also handles a distance of zero, invalid lengths and exhausted output budgets. It leaves all recent-distance updates under the existing interpreter.

[MGIssueStudy](../Experiments/MGIssueStudy.lean) varies history sizes, windows, selector validity, distances at interval edges and output limits in [MGIssue](Data/MGIssue.csv). Compare complete history states when porting, since matching bytes alone cannot reveal every cache update error. Reproduce with `lake exe BrotliSnapshotsStudy MGIssue | cmp - Research/Data/MGIssue.csv`.
