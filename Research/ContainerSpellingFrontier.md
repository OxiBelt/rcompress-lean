# The exact placement frontier across metadata spellings

## From fixed gaps to an unrestricted metadata comparison

For a fixed list of writable source chunks with no pre-existing
directory or footer, consider every gap and every legal encoding
of an inserted directory and a final footer. [SpellingFrontier](../RCompress/Formats/Container/SpellingFrontier.lean) defines
`Alternative` over this domain. Its price uses the size of the
entire byte string, the folded packed pressure, and the actual
byte extent through directory completion. `Best` excludes any
strictly dominating alternative by that same definition.

`larger` embeds each individual canonical observation in the
expanded relation. `smaller` replaces any arbitrary spelling by
a [covering canonical choice](ContainerSpellingDominance.md).
Hence the two domains have exactly the same possible dominance
challenges. `frontier` gives both directions of price membership.
`covers` strengthens this to a weakly better plan for every
alternative, even a dominated one. The sum used in the existence
proof merely picks a minimal witness below an individual price.
It is never used to rank returned candidates.

## Checks and application

[MFrontStudy](../MFrontStudy.lean) varies index length width, pointer width, copy-length width,
repeated pointer width and footer group width independently over
one, two and nine groups. It tests zero and explicit size and adds
the canonical spelling to each gap. The count includes duplicates.
There are 8,766 attempts, 5,470 structural successes, and 20
nondominated attempts over the five inputs. Each workload's cost
set agrees exactly with the ordinary planner. The empty input has
no successful placement. Reproduce [MFront](Data/MFront.csv) with `lake exe MFrontStudy | cmp - Research/Data/MFront.csv`.

A future implementation may use the shorter calculation for this
specific objective. It returns a representative encoding for each
nondominated cost without enumerating every byte-level tie.
The admissible comparison is structural. It does not allow the
source chunks to change, omit an index, add post-footer bytes,
or vary the profile. A consumer requiring an exact reported file
size or other fixed fields must re-establish the replacement lemma
under that constraint. A resource interpretation that uses absolute
addresses requires a separate semantic argument.
