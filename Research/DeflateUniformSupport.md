# Bound a uniform literal segment by sixteen

[UniformSupport](../RCompress/Formats/Deflate/Coupled/UniformSupport.lean) uses two inequalities. Widths up to four occupy at least
2,048 of the 32,768 scaled slots per active symbol. Uniform
widths of at least five would require 32 or more positives
under the complete profile. A live end marker rules out zero
support. The latter case exceeds the command budget.

A separate interval lemma counts all positive entries between
the literal and end marker. The arithmetic gives i ≥ 241 even
if the literal vector has extra widths after the end marker.
[KCSolidStudy](../KCSolidStudy.lean) checks depths one through 15 and supports two through
33. [KCSolid](Data/KCSolid.csv) keeps incomplete and oversubscribed cases for contrast
with the acceptance criterion. Reproduce with `lake exe KCSolidStudy | cmp - Research/Data/KCSolid.csv`.
