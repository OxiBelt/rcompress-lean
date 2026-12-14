# Counting and indexing all Zstandard boundary languages

How much can a joint key improve on the
[56-bit direct fields](ZstdThreshold.md)? The following minima
are for a fixed-width key from which the accept or reject decision
of the single-code reader is determined for every input bit string.
They allow any computation on the key, including a lookup in a
shared table. They do not include the cost of that computation.
The keys need not recover the actual symbol.

| Allowed books | Distinct decisions over all bit inputs | Least bits |
| --- | ---: | ---: |
| All valid Zstandard wire books | 43,439,245,624 | 36 |
| Books representable with direct weight nibbles | 3,105,072,736 | 32 |

## Derivation and proof audit

Let `a_i` be the number of internal nodes at depth i, starting at
`a_0 = 1` and ending at `a_11 = 0`. Then

```text
0 ≤ a_i ≤ 2 a_(i−1)
leaves at i = 2 a_(i−1) − a_i
total leaves = 2 + a_1 + ... + a_10
```

These are the threshold values of the longer-first canonical reader.
The sum through depth ten after the root must be at most 254 for
a 256-slot alphabet. With direct weights there are at most 128
explicit slots plus the implied final weight, reducing the budget
to 127. Unused symbol slots do not require leaves. See
[RFC 8878 §4.2.1](https://www.rfc-editor.org/rfc/rfc8878#section-4.2.1).

* [OpenProfile](../RCompress/Prefix/OpenProfile.lean) proves
  necessity. [OpenWitness](../RCompress/Prefix/OpenWitness.lean)
  constructs the listed leaves for every legal path. It recovers
  the exact thresholds, proves Kraft equality, removes redundant
  deepest levels and uses the verified weight writer to produce
  an actual wire book in at most 108 description bytes.
* [OpenEquiv](../RCompress/Prefix/OpenEquiv.lean) proves equality
  of paths iff the actual one-symbol parsers have identical
  acceptance on *every* bit string. The witness for a difference
  can be as short as the first level where population differs.
* [ProfileRank](../RCompress/Prefix/ProfileRank.lean) defines
  `C(r,p,b)`, completions with r open populations left, p
  internal parents and remaining internal-node budget b.
  At r=0 there is exactly one completion. Otherwise sum
  `C(r−1,a,b−a)` over a from zero through `min(2p,b)`.
  Every path gets a unique dense index by summing the sizes of
  earlier child intervals. Recursive selection inverts it in
  both directions. This is a counting proof, without building
  the set of billions of paths.

## Certifying the integers

A plain branching evaluation is too large for the root counts.
Use polynomial coefficient packing. In a natural number store
budget b at digit b in base `R=2^80`. For each parent, summing
shifted words for children a, with shift `R^a`, simultaneously
updates all 255 budgets. Reduce modulo `R^255` at each step.
A prefix of more than b children needs no extra special case
because shifts above b contribute zero to this digit. At depth
zero initialize with the geometric series `(R^255−1)/(R−1)`.
Every partial coefficient with r steps remaining is at most
`255^r ≤ 255^10 < R`. The product and sum identities hold
modulo the word size. The no-carry theorem licenses observing
individual digits.

[CountDigits](../RCompress/Prefix/CountDigits.lean) proves shift,
addition and digit extraction. [CountSeries](../RCompress/Prefix/CountSeries.lean)
proves refinement of C, with a kernel computation at budget 254.
[CountLookup](../RCompress/Prefix/CountLookup.lean) proves
arbitrary budget lookup and the checked result at budget 127.
The equalities `Series.cardinal` and `Series.direct_count`
are kernel-checked, including their numerals. The packed words
are mathematical naturals up to 20,400 bits between steps.
They should not be treated as single native instructions.

[ProfileMinimum](../RCompress/Prefix/ProfileMinimum.lean)
turns the rank proof into a finite numbering. Any key that
preserves parser observations must inject this numbering
into its value space. Choosing a wire representative is local
to the lower-bound proof. Bit-vector encoding and inverse
ranking are constructive. [ProfileDirect](../RCompress/Prefix/ProfileDirect.lean)
establishes the corresponding upper and lower bounds for direct
nibbles. The restriction concerns representability. Some such
books may actually have been transmitted with FSE-coded weights.

## Execution, negative results and handoff

Use `lake exe ZProfileStudy` to regenerate the
[independent forward census](Data/ZProfiles.csv). It starts
with one root and pushes counts of prefixes forward by used
budget and open population, recording a direct count for each
depth as well. The backward definition and forward census are
cross-checked at small depths. All 115 ten-leaf-or-smaller
profiles passed direct rank inversion, wire generation, book
reading and distinct-key checks. At depth eleven the last
forward step visits 15,936 nonempty source states and 674,610
arcs. These are operation counts within that algorithm.

Use the recursive ranker as a small-instance oracle only. In
an early draft the global numbering triggered evaluation of the
full branching recurrence at module initialization. That run
was interrupted. The checked cardinal is now supplied as a
numeral with an equality proof. The large-word recurrence is
for certifying constants. For a practical codec study, cache
prefix counts for ranking, reject unused key values, then
compare setup and storage costs with the direct seven-byte row.
Neither the 36-bit nor the 32-bit result implies that storing
enumerative keys is a good default. A future implementation
must preserve symbol assignments separately for actual decoding.
