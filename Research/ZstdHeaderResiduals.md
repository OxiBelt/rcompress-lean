# One silent class and the live rises

## Count residual prices after paying the current fee

The [unrestricted state lower bound](ZstdHeaderDistinction.md)
distinguishes counts using long future extensions. A backward
parser knows its remaining input. Within an h-step horizon two
counts are interchangeable, apart from their current fees,
when their fee difference remains constant.

[HeaderResiduals](../RCompress/Formats/Zstd/Joint/HeaderResiduals.lean) shows this happens exactly when the two opposing
[signed margins](ZstdHeaderMargins.md) sum to zero. The
constant difference persists after a common advance j when
the remaining budget drops to at most h−j. All stationary
counts share one residual. A moving count is a threshold
minus a distance in 1 through h. Enumerating these candidates
for B rises plus one settled representative costs 1+B·h
slots, including duplicates. The equality test itself needs
only the two scans of at most four samples each.

## How many are really distinct?

[ZResidualStudy](../ZResidualStudy.lean) checks every count through the cutoff for each
meter. It then compares the two-margin quotient on its
representatives with independently constructed vectors of
all future increments. At h=8 there are 25 candidate slots
but only nine literal and ten sequence classes. At h=128
the counts are 129 for raw, 130 for uniform and 130 for
sequences. Reproduce [ZResidual](Data/ZResidual.csv) with `lake exe ZResidualStudy | cmp - Research/Data/ZResidual.csv`.

For an input position i the conservative horizons are i
literals and floor(i/3) matches under a minimum length of
three. Merge only after accounting for current fees. This
argument concerns normalized header prices and does not
identify the token continuation or entropy state.
