# Why no optimal payload uses mixed spellings

The [exhaustive tests](DeflateAliasOracle.md) found no
ties involving a mixture of 284 with offset 31 and
ordinary 285 for the same length 258. This absence is
necessary when **all data codebooks** can compete on
body bits and the parse is fixed.

## Tag the accepted spelling

[AliasTag](../RCompress/Formats/Deflate/AliasTag.lean)
adds a count k to the event grammar. Erasing the count
gives exactly the compatible bodies. Zero gives precisely
ordinary bodies. Let m be the number of 258-byte copies.
For widths x of 284 and y of 285, let C be the ordinary
body price including y for each of the m uses. When 285
is absent C is a pricing reference only.

Every accepted body B obeys

```text
0 ≤ k ≤ m
bits(B) + k × y = C + k × (x+5)
```

Positive k requires x positive. A count below m requires
y positive. [AliasExtreme](../RCompress/Algorithms/AliasExtreme.lean)
constructs the all-alternate transcript whenever x is
positive. All occurrences retain their actual length
and distance. Its pricing proxy trains with 257.

## Eliminate mixtures

Suppose k and y are both positive.

- When y < x+5 the available strict encoding with the
  original books costs strictly less.
- Otherwise switch every 258 to the alternate at no
  greater cost. The resulting histogram uses 256 and
  284 but never 285. It has at least two observed
  symbols, so the [strict support theorem](PrefixUnusedCost.md)
  applies. Removing unused 285 and retraining strictly
  improves the body. Distance training cannot increase
  its part of the bill.

[UnusedAlias](../RCompress/Cost/UnusedAlias.lean)
transfers the support bound to actual token prices.
[NoAliasMix](../RCompress/Cost/NoAliasMix.lean)
proves strict domination, even for equality of the two
immediate prices. Hence any global optimum that uses the
alternate must omit 285 and use the alternate for all m.
The result is stronger than existence of a uniform optimum.

## Fixed books give a different answer

With both forms used, the same-book minimum ties the
mixed body exactly when y = x+5. If either price is
strictly better, at least one occurrence uses the
more expensive code. [MixedAlias](../RCompress/Experiments/MixedAlias.lean)
realizes the tie with four literal widths 2 through 5,
end at six, 284 at one and 285 at six. This is a
complete and writable tree. The two-copy mixed example
is optimal with that book and strictly dominated once
the book can change.

`lake exe DOnlyStudy` writes the [test table](Data/DOnly.csv).
Of 2,032 spelling schedules 1,976 are mixed. Exactly 988
of those attain the fixed-book minimum. None attain the
global minimum. With literal counts 16, 8, 4, 2, another
32 length-257 matches and two length-258 matches, the
mixed plan costs 326 bits against 325. A one-bit strict
penalty is therefore possible.

## Use in an encoder

For payload training the alternate branch may exclude
285 completely. A decoder still needs to handle legal
mixtures under the opt-in policy. In a search that
charges for headers, the act of changing the data book
can increase the description length. The support argument
then supplies a lower bound on the change needed for an
exception. It cannot justify dropping every unused leaf
from a whole-wire search. Extra fields and rounding also
need separate accounting.
