# A 42-byte certificate against queue-first pruning

## A regression vector independent of large payloads

Use three empty whole raw resources. Each occupies four bytes. The
directory has a 20-byte payload and a single length byte. Every
candidate file has size 42. Query numbers count the resources
**after** the directory. The last two columns correspond to the
pressure objective after either direct selection or a prior
header-only filter.

| Query | Offset | Headers | Variable peak | Available | Direct | Filter first |
|---:|---:|---:|---:|---:|:---:|:---:|
| 3 | 5 | 12 | 14 | 26 | yes | yes |
| 2 | 9 | 8 | 10 | 30 | yes | yes |
| 1 | 13 | 8 | 8 | 34 | yes | no |
| 0 | 17 | 12 | 12 | 38 | no | no |

Query two ties query one on header volume and is available sooner.
That dominance disappears when charging simultaneous buffers.
The earlier gap has two future headers outstanding when the next
empty resource's two interrupted bytes arrive. The later gap
already reached its maximum of eight at the directory, and
executing the remaining resource never exceeds it.

## Proof and use

[PeakCounterexample](../RCompress/Formats/Container/PeakCounterexample.lean) proves the exact 21-byte span using a lower bound from the
fixed cost and an admissible self-consistent upper bound. The
single-cut and batch theorems identify the complete candidate list.
`prices` checks both selections in the kernel, while `resources`
uses the archive semantics to show that every placement unpacks to
the same list of empty byte strings with zero decoded credit. The
theorem does not identify the absolute positions of those results.

[MTrueStudy](../MTrueStudy.lean) records the actual wire hex, the byte-cut maxima and the
two decisions in [MTrue](Data/MTrue.csv). It also checks every split under both
footer conventions with the early admission guard. Reproduce with
`lake exe MTrueStudy | cmp - Research/Data/MTrue.csv`. For implementation testing, preserve these bytes and check
the selected query set. Do not merely compare the number of returned
points. This is a counterexample to pruning order, without any
claim of minimal wire length among all such examples.
