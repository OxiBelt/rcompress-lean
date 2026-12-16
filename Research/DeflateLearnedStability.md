# Preserve exact witness order at block closure

A price-set equality permits changes to token sequences, byte
representations and deterministic tie choices. [LearnedStability](../RCompress/Formats/Deflate/Learned/LearnedStability.lean) proves a list
equality for these two implementations. The early and late solvers
have the same graph, iteration order and row preference.

At the initial position use the
[suffix certificate](DeflateLearnedThreshold.md) to obtain a strict
price test. Every row closes under this additive tariff, and closure
adds exactly the fixed part of the block. The corresponding test on
the final price is downward-closed. Move it through final pruning
and optional closure, then transfer the result to the ring solver.

[JLawStudy](../JLawStudy.lean) varies allowance, depth, width, three history lengths and
four books on ten-byte inputs. It checks the entire returned lists.
Each successful block is packed, its length checked against the byte
ceiling and its output read back with the supplied history.
Reproduce [JLaw](Data/JLaw.csv) with `lake exe JLawStudy | cmp - Research/Data/JLaw.csv`.

A future deterministic writer can switch between these two algorithms
within the stated assumptions. Changing edge order or substituting a
different copy of equal cost needs a separate tie argument.
