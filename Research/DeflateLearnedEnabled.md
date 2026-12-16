# Decide possible token sizes from two alphabets

Check whether any of the 256 literal widths is positive. Separately
look for a distance band whose first value fits the cap and whose
symbol is enabled. For a copy, a length becomes available precisely
when the distance test succeeds and its length charge is positive.

[LearnedEnabled](../RCompress/Formats/Deflate/Learned/LearnedEnabled.lean) proves both directions against existence of a permitted token
with the given size. For the nontrivial direction replace any legal
distance by the base of its band. The base has the same symbol, is
no larger and is itself in range. One scan of the thirty starts
therefore suffices for all lengths. A port can compute these two
Boolean summaries before enumerating lengths.

[JReachStudy](../JReachStudy.lean) scans all 32,768 distances for comparison. A book trained
on a length-257 copy at distance 32,768 enables no sizes at cap
24,576. Raising it to 24,577 activates 31 lengths. Training examples
alone are an unsound proxy for the band extent. Reproduce [JReach](Data/JReach.csv)
with `lake exe JReachStudy | cmp - Research/Data/JReach.csv`. Availability depends on the fixed book and cap. The
position, dictionary content and hash-depth restrictions can rule
out further tokens.
