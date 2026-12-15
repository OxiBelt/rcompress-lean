# Exact greatest reductions over all body caps

## Result

For an externally imposed per-body cap C put B = min(C, 2^63−1).
The table gives the greatest possible differences between maxima
over the **same accepted archive**. Columns refer to differences
in the variable byte ledger at packet cuts. The middle column
holds active field treatment fixed.

| Effective cap B | Field gain | Streaming gain | Combined gain |
|---|---:|---:|---:|
| 0 to 2 | no archive | no archive | no archive |
| 3 to 7 | 9 | B−3 | B+6 |
| 8 or larger | 9 | B−1 | B+8 |

[SavingsEnvelope](../RCompress/Formats/Container/SavingsEnvelope.lean) defines `Attained` using actual extraction, allowing arbitrary
decoded credit and packetization. The independent `Greatest` relation
requires an attainable point covering *every* other attainable point.
`maximum_iff` proves the table, and `impossible` distinguishes an
infeasible cap from a zero gain. `upper` also proves that the
components telescope despite natural subtraction. The result does
not impose a common score across different workloads.

The extra jump at eight comes from the first legal directory.
Compare the [compact proof](ContainerSparsePeak.md) with the
[indexed construction](ContainerMaximumSavings.md). `tight`
supplies an actual witness using zero decoded credit at every
feasible cap. The byte constructor is for trusted bounded tests.
Use `maximum` on large abstract caps without constructing data.

## Evidence and handoff

[KBestStudy](../KBestStudy.lean) checks every cap up to 80, seven further materialized
boundaries and seven symbolic-scale inputs. For the materialized
cases it verifies the measured gains, exact decoding results,
and failure on reducing the cap by one. The seven large cases in
[KBest](Data/KBest.csv) execute only the scalar estimator. The bound saturates
at a combined 9,223,372,036,854,775,815 variable octets, which exceeds
a signed 64-bit range. Reproduce with `lake exe KBestStudy | cmp - Research/Data/KBest.csv`.

Compute the clamp before adding eight, and branch before subtracting.
The scalar estimator has constant operation count with bounded input
words. Avoid narrowing the complete mathematical archive length to
a 63-bit field. This extremal result does not bound absolute memory,
predict typical savings, or account for descriptors, fixed registers
and transient work. Those qualifications are especially important
for the many empty resources used to establish attainability.
