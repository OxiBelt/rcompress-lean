# Sharp constant-time ledger decisions

## Screen before resolving either state

[PendingBound](../RCompress/Formats/Zstd/Joint/PendingBound.lean) checks all packed literal cells in the independent
predefined-table quotient. Even if the lookup defaults, the
update is bounded by six. The final sequence has no update,
so its largest delayed fee is 16. A nonfinal sequence can owe
22. A raw suffix owes zero.

Reject unequal terminal status first. Equal states reduce to
a direct comparison of committed charges. Otherwise let X,Y
be the committed amounts and U,V their respective maximum
delayed fees. If X+U+2 ≤ Y, even the full future class penalty
fits at every prefix. If X > Y+V, even at zero the first state
cannot dominate. Return undecided otherwise. The guards are
constant in both horizon and table size, counting field tests
and arithmetic as unit operations.

## Tight cases and limits

`tight` gives 23 and 17 bit failures and equality cases for
the strict rejection guard. The delaying operand has 65,536
literals and a match class one above its counterpart. Its
resolved literal class also incurs the one-bit penalty.
These are adversaries for a universal ledger rule. No claim
of reachable paired parses is needed for this result.

[ZGateStudy](../ZGateStudy.lean) compares all guards with the [index](ZstdPendingIndex.md)
at zero, 17 and 131,072. At separation 16, 112 of 162 oriented
cases still require comparison. At separation 24 all cases are
settled. The synthetic distribution gives threshold coverage,
without estimating how often such cases occur on real inputs.
Reproduce [ZGate](Data/ZGate.csv) with `lake exe ZGateStudy | cmp - Research/Data/ZGate.csv`. Carry status and the last-sequence
flag alongside the committed charge to make these checks cheap.
