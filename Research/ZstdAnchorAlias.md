# Find the cheapest alias across an entire history envelope

## A one-request relaxation

Take the [five-entry envelope](RepeatStates.md) around
the move-to-front anchor (a,b,c). Allow the predecessor
to be chosen anew from this envelope for one request
at distance d. Positive literal count gives the familiar
priority order a, b, c. With zero preceding literals,
d = a or d = b admits value one. The d = a case uses
the member (a,a,a). Next test d = c for value two
and d+1 = a for value three. Fall back to d+3.

[AnchorAlias](../RCompress/Formats/Zstd/Reverse/AnchorAlias.lean) proves the formula is minimal, with a constructive
predecessor for every positive distance. The choice may
be unreachable from the particular prefix. Concatenating
the cheapest local values does not produce an encoder.

## Comparison cost and checks

This test needs the anchor and at most four distance
comparisons instead of expanding up to twenty aliases
across five histories. It trades away correlation between
successive choices. [YLocalStudy](../YLocalStudy.lean) compares it with the union
of every alias list for anchors over distances one to
six, requests one to seven and three literal counts.
The anchor alone gives a strictly larger minimum in
180 of 4,536 cases, all at zero literals. Reproduce
[YLocal](Data/YLocal.csv) with `lake exe YLocalStudy | cmp - Research/Data/YLocal.csv`.
