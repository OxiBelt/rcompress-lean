# A complete checkpoint for an aligned scanner

[FixedCheckpoint](../RCompress/Formats/Brotli/Scalars/FixedCheckpoint.lean) separates the saved state from the remaining two byte strings. The state function consumes equal-length prefixes at a source boundary. The continuation first unpacks the state and resumes the all-groups walk. It can return a Boolean or the full set.

The more restricted Works interface fixes both prefix lengths at four and both suffix lengths at three. The saving function cannot send any information to the finishing function except through its finite state. This restriction lets the upper and lower bounds address the same interface.

[LTStoredStudy](../LTStoredStudy.lean) records the checks in [LTStored](Data/LTStored.csv). Reproduce with `lake exe LTStoredStudy | cmp - Research/Data/LTStored.csv`.
