# Shortest distinguishing gzip completions

For a prefix x let its residual contain exactly the
tails y for which the independent header parser
consumes all of x followed by y. A live prefix is
incomplete by itself and has at least one such tail.
[HeaderPairBound](../RCompress/Formats/Gzip/HeaderPairBound.lean) considers preservation of this language.
Returning all original metadata would be a stronger
requirement.

## Enough distinct states for a lower bound

Use the [reachable prefixes](GzipHeaderCRCState.md)
with 16 bits of remaining extra data length, an
optional comment flag, a required name terminator
and all 32 CRC bits. Every point is live. Structural
differences or a change of checksum state give
different residuals. A separate nine-byte prefix
of a base header accepts a one-byte ending. None
of the product states can do that. Consequently
there are at least 2^49+1 distinct live residuals.
A fixed-width code that preserves the language
requires at least 50 bits. This establishes a lower
bound before counting the other parser phases.

## Shortest witness

A point with r pending extra bytes and comment bit b
needs at least r+3+b bytes. For different layouts use
the shorter completion, breaking ties in favor of
the point with more extra bytes. A nonzero final fill
byte prevents a misplaced terminator. For identical
layouts advance the XOR of the two registers through
the minimal data length. A nonzero low half separates
immediately. A low half of zero with a nonzero low
24 bits needs one additional name byte. Otherwise
two bytes suffice for distinct registers.

The jump has at most 17 levels. Constructing the
resulting suffix still costs its length. The proof
of `optimal` compares against every shorter string,
including completions using different fill and name
bytes. This can guide small regression tests for a
future checkpoint implementation without enumerating
all possible completions.

## Evidence

[GPairStudy](../GPairStudy.lean) builds 48 points and tries the union of their
three probes as a finite length oracle. Among 2,256
ordered unequal pairs, 2,112 differ in layout. For the
others the additional lengths zero, one and two occur
72, 48 and 24 times. Every selected suffix separates
and matches the best pool length. The independent
pool is narrower than the theorem's quantification.

Replay [GPair](Data/GPair.csv) with `lake exe GPairStudy | cmp - Research/Data/GPair.csv`.
