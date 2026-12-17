# Distinguish completed syntax from a closed channel

[ChannelEnd](../RCompress/Formats/Container/Rolling/ChannelEnd.lean) requires valid terminal fill and equality of the cumulative claim with the parser's produced count. Merely seeing a terminal state can leave undelivered data or invalid trailing bits. An empty compressed continuation can collect buffered bytes, but cannot make incorrect fill valid.

[OECloseStudy](../Experiments/OECloseStudy.lean) tests a stored payload, a two-literal alphabet, an invalid terminal byte and empty output in [OEClose](Data/OEClose.csv). Check the predicate only when a new compressed channel, another codec or the archive end requires closure. Reproduce with `lake exe ChannelClaimStudy OEClose | cmp - Research/Data/OEClose.csv`.
