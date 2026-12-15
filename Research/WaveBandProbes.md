# Checked replay with token-only price probes

## Refine only the decision path

[BandProbes](../RCompress/Algorithms/Waves/BandProbes.lean) computes the mandatory limit once for the predicate and
uses the [token-only scan](WaveBandFolding.md) for each midpoint.
The surrounding bisection, class computation, fee comparison,
task selection and [admission](WaveCheckedChoice.md) are unchanged.
`query_eq` proves the same cap and probe count. `plan_eq`
includes the exact returned tasks. `exact` gives the independent
existence, validity, output-credit and byte contract.

The declared position cost counts the expanded byte length once
per query midpoint, with zero before a refused preflight. This is
an upper bound for probes with early outs. It excludes the final
path table, the output pass, token scans for the class bounds and
the per-mode work at each position. The width-only probe bound
gives the maximum credit multiplier in `cost`. For a fixed number
of identical scans `overall` isolates the simple break-even
inequality for per-byte versus per-run setup cost. Different
midpoints need not have the same number of runs.

The chosen plan still builds its own operand list and execution
still needs the selected addresses. The price-only part can
maintain bounded state and revisit the original tokens. An
irreversible input stream would need buffering or external
replay for repeated queries.

## Experiment

[WProbeStudy](../WProbeStudy.lean) uses seven token lists, five widths, multiple credits,
history allowances and prices. It checks all 4,480 decisions
against the expanded path, including 2,400 source refusals,
500 policy failures and 1,580 successful replays. The probe
count is 2,726 and the charged byte positions total 85,802.
Reproduce [WProbe](Data/WProbe.csv) with `lake exe WProbeStudy | cmp - Research/Data/WProbe.csv`. No modeled operation counts are
interpreted as native timings.
