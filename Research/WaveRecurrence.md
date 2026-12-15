# Exact weighted scheduling with one start per mode

## Recurrence

For prefix length e, let D(e) be the minimum price with no
constraint on the number of issues. D(0) is zero. With L(m,e)
the [earliest start](WaveLimits.md), try for each mode m

    D(L(m,e)) + fee(m)

provided L(m,e) < e and the predecessor is feasible. Unreachable
states are represented by absence, not a large integer. A price
can be zero. Each extension stores the running sum and a reversed
list of issued intervals. A successful input ends at D(n).

[WaveRecurrence](../RCompress/Algorithms/Waves/WaveRecurrence.lean) proves a local `Cert` contract for each prefix. Every stored
label has a valid reconstruction and every legal competitor is
covered at no greater cost. The [last-issue lemma](WavePrefix.md)
supplies completeness. `agrees` proves equality with the exhaustive
oracle for arbitrary menus including impossible ones. Tied plans
need not be identical. `decode` proves complete agreement with
the bounded token reader whenever the menu has a positive width.

## Cost boundary

Given L(m,e), there is at most one price lookup and extension per
mode per endpoint. With n bytes and M modes the price recurrence
uses O(nM) candidate work, an O(M) transient pool and n+1
retained prefix cells. Predecessor links can share tails. This
reference still computes each endpoint independently. Those
repeated ancestor and prefix evaluations are **outside** the
linear candidate count. Retain the distinction when comparing a
streaming refinement. The array reference and list traces are
executable Lean models.

## Checks

[WDPStudy](../WDPStudy.lean) exhausts ternary traces through five operations at five
fee functions, including a zero-price mode. All 1,820 small cases
match the oracle. It adds 960 longer synthetic trials and compares
a width-eight depth-three fallback, independent single-mode optima,
and the adaptive optimum. At price 3+2r on 65-byte inputs the
aggregate fees are 5,184, 3,526 and 2,979. Constant per-issue fees
produce no adaptive advantage. There are 485 strict adaptive
wins across all prices and inputs. These totals summarize repeated
problems, without pooling their frontiers. Reproduce [WDP](Data/WDP.csv) with
`lake exe WDPStudy | cmp - Research/Data/WDP.csv`. Mode prices are hypothetical.
