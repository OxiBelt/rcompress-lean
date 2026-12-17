# A difference equation for each new column

[SnapshotDeltas](../RCompress/Formats/Brotli/Segmentation/SnapshotDeltas.lean) views the ragged rows as columns. Let C(i) be the number of lengths between 4 and 31 with a word at index i and F(i) the number of requests for that column across those lengths. The next bill adds C(i) slots and F(i) hits and subtracts F(i) misses. The proof splits each request into already covered, newly covered or still absent. Invalid row addresses never become hits.

Thus builds decrease on this step exactly when F(i) exceeds C(i). This is a local comparison. Stopping at a column with low demand could miss later heavily reused columns that pay for the whole prefix. The implementation retains an exact natural-number recurrence and avoids a signed subtraction of the two prices.

[MGChangeStudy](../Experiments/MGChangeStudy.lean) compares all updates through limit 2,050 on the built-in row depths in [MGChange](Data/MGChange.csv). It also checks the strict local change criterion. Reproduce with `lake exe BrotliCapStudy MGChange | cmp - Research/Data/MGChange.csv`.
