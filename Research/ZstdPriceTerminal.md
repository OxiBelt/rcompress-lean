# Isolate the terminal exception interval

## Settle the known part

Values one through three all pay five update bits
before the terminal command. The only other possible
value at distance d is d+3. For that value four
update bits are needed when its logarithm lies in
six through eight, equivalently when d is between
61 and 508 inclusive. In all other cases a five-bit
payment plus the terminal price is exact.

[PriceTerminal](../RCompress/Formats/Zstd/Reverse/PriceTerminal.lean) makes the transformation independent of the
incoming anchor and literal count outside the exception
interval. A counterexample at distance 61 uses an
anchor with first slot 61 and another with no matching
distance. The difference between nonterminal and
terminal fees is respectively five and four.

[IMarkStudy](../IMarkStudy.lean) exhausts all distances in the modeled window,
testing matching and nonmatching histories at each.
The three exceptional offset code ranges contain
64, 128 and 256 distances. Reproduce [IMark](Data/IMark.csv) with
`lake exe IMarkStudy | cmp - Research/Data/IMark.csv`. This is a property of the predefined table,
which a different offset distribution need not share.
