# Running compressed-domain checksum queries

The [demand compiler](ChecksumDemand.md) selects the least
closed set of checksum positions under given recovery rules.
This interpreter computes those values from tokens and an
optional history. It constructs no full output or bytewise
output index. A caller wanting the original bytes must still
produce them. A caller that already has the original bytes
can use simpler checksum folds.

## Store contract and scheduling

Let W be the permitted distance and L the maximum of one
and the copy length limit. A bank writes one state to an
absolute prefix position. A read at that position returns
the new value. Writes must preserve distinct positions
within a promised distance R. Reusing storage farther
away is permitted. `Wheel.bank` realizes the contract
with an array of R+1 elements indexed modulo R+1.
`Wheel.protect` proves distinct positions at distance
at most R map to distinct cells.

For a token beginning at B all reads lie in [B−W,B] with
natural subtraction. Every write lies in (B,B+L].
A direct implementation stores one result immediately after
each computation. Take R ≥ W+L to protect every live source,
including sources of later cuts of the same token.
`Bank.atCut` proves a single query using
[endpoint recovery](EndpointRecovery.md).
`apart` and `update` cover other locations and a whole
group of queries. `required` proves the pending positions at
each boundary stay in the appropriate window for requests
in the final window.

`Bank.verifies` uses induction on token expansion. The
initial assumption covers **only** the positions requested
by the script. The conclusion covers every supplied goal.
Earlier indices cannot affect the computation except through
the required set. `warmed` and `ready` establish the
precondition by scanning a supplied history once, starting at
the state for the empty string. If an application already has
the matching states, it can use the narrower precondition.

`Demand.run_iff` proves a precise end-to-end contract. The
interpreter succeeds with a given summary exactly when
there is a valid token expansion x within the output budget
and the summary contains |x|, the state on h and the state
on h ++ x. The endpoint is an absolute prefix index.
Length in the result excludes the preset.

For DEFLATE, R+1 = 32768 + 258 + 1 = 33027. A single
32-bit state per slot represents 132108 logical bytes if
packed. Two such words represent 264216 bytes. The Lean
pair representation, array element boxing and allocation
overhead can differ. These are **working checksum cells**
only. Also charge the input tokens, the reverse plan, the
execution list, the pending set, checksum tables and any
preset. The bank does not make the whole algorithm a
constant-space one-pass decoder.

## Checksum origins and fusion

For CRC, translate the difference between the all-ones
initial state and the state after h through |x| bytes and
XOR it with the combined state. `CRC.restore` proves the
result is the internal state on x alone. The common case
of equal origins skips the translation. Complement once
for the final CRC. For Adler use the
[preset correction](AdlerCopy.md). `crc_iff` and
`adler_iff` cover these conversions and joint length and
checksum results, including rejection on invalid input.

`bothUpdates` operates on two state components at the
same prefix. `bothModes` restores the residual only when
both modes can reconstruct it. Thus the combined width is
the smaller of the two. `pairRule`, `pairValid` and
`joint_iff` certify this construction. `fusion` proves
the fused result exists exactly when both standalone
runs return its components. The argument uses uniqueness
of independent byte expansion to identify their results.

Let A be the number of Adler jobs at width two and C the
CRC jobs at width four. For T tokens and N regenerated
bytes, `comparing` proves

    T ≤ C ≤ A ≤ N,  fused jobs = A.

The fused pass avoids C scheduled positions compared with
two independent plans. It evaluates CRC at A−C extra cuts.
A position now holds both states. The storage and arithmetic
comparison depends on whether both digests are wanted and
whether two single-word passes could reuse one allocation.

## Execution and evidence

For J queries the evaluator invokes J updates with at most
three bank reads each, plus initialization and the final
read. The CRC schedule uses the [packed table](CRCLayout.md)
at radius four and length limit 258. Longer requests take
the proven logarithmic fallback. The Adler update uses
the one-fold path for valid short copies. Together the
extra arithmetic is bounded per query for DEFLATE. This
is separate from the demand compiler's tree operations
and preparation costs.

`DuoStudy` checks 1188 wraparound traces, seven 65539-byte
histories and five invalid inputs. A growing byte array
provides the independent expansions. It varies W and L
including tiny rings, literals, overlapping copies and an
empty parse. The [synthetic table](Data/DuoSynthetic.csv)
includes the 516-token density contrast. In the three-byte
copy, distance-four case, the fused plan evaluates CRC
five extra times.

On the [Canterbury files](Data/DuoCorpus.csv), 2406488
standalone jobs become 1203506 paired jobs with 524 extra
CRC updates. For each file, both Adler modes and all three
CRC modes were checked against the original bytes, as was
the joint pass. GNU gzip 1.14 and pigz 2.8 independently
confirmed all 22 digest fields. These are checksum and work
comparisons only.

After [preparing the corpus](Corpus.md), replay with

```bash
set -euo pipefail
lake build DuoStudy
lake exe DuoStudy --oracle | grep '1188 ring traces, 7 long histories, 5 invalid streams'
lake exe DuoStudy | cmp - Research/Data/DuoSynthetic.csv
.lake/build/bin/DuoStudy .research-cache/corpus/*.bin | cmp - Research/Data/DuoCorpus.csv
set -euo pipefail
while IFS=, read -r name _ _ _ crc adler _
do
  if test "$name" = input; then continue; fi
  src=.research-cache/corpus/$name
  test "$(gzip -nc < "$src" | tail -c8 | od -An -N4 -tu4 --endian=little | tr -d ' ')" = "$crc"
  test "$(pigz -nzc < "$src" | tail -c4 | od -An -tu4 --endian=big | tr -d ' ')" = "$adler"
  echo "$name"
done < Research/Data/DuoCorpus.csv
```

## Handoff

Retain the complete member origin, exact preset binding
and precomputed tables. Allocate the working ring according
to the execution schedule. Validate the token plan under
the same limits as the numerical update and charge the
regenerated length even when no output buffer is allocated.
Keep separate reporting of malformed input and budget
refusal in an implementation that needs it. The proof
prototype returns an option for the combined admission
test. The position-count benefit is relevant when a
consumer needs checksums or summary statistics from
compressed tokens. For output delivery, compare to
computing checksums while materializing bytes.
