# The exact minimax cost of any validation gain

Fix a byte length n and restrict the gain and
loss measurements to valid structured gzip extra
regions of that length. The reader must still be
correct on **every** n-byte input, including failures.
The comparator reads the second identifier and two
length bytes per record. Work is the count of byte
queries with repeats.

[ValidationMinimax](../RCompress/Formats/Gzip/ValidationMinimax.lean) defines `Achievable n loss` by asking for a
deterministic reader with a strict saving on **at
least one** legal instance and at most the specified
excess over the comparator on every legal instance.
The theorem `minimax` proves the full equivalence

    Achievable n loss  iff  65,284 ≤ n < 65,536 and 765 ≤ loss.

The gain target is existential. The theorem does
not promise that an arbitrary caller-chosen layout
can be improved. The specificity of the target in
the [earlier game](GzipValidationReuse.md) is needed
only to construct a reader that attains the bound.

## Why every strategy pays

Suppose the allowance were at most 764. Prove that
the high length byte is always observed by strong
induction on the number of preceding records, with
all possible legal inputs in the induction statement.

An omission would permit the [replacement](GzipValidationSwitch.md)
at that record. The new legal input keeps the same
earlier records, makes the current high byte compulsory
and incurs at least 765 internal probes. By induction,
every earlier high byte is still observed on this
new input. The [exterior accounting](GzipValidationExterior.md)
now adds three probes per retained record on top
of those 765. That contradicts the allowance.

With all high bytes read, the ordinary three probes
per record form a lower bound on every successful
input. No strict gain is possible. For regions shorter
than 65,284 bytes the original certificate argument
already excludes a gain regardless of allowance.
Larger lengths cannot exceed the XLEN limit. The
answer-reuse reader proves the converse.

## Which choice to carry forward

[GMinimaxStudy](../GMinimaxStudy.lean) checks 1,530 rows. At 65,535 bytes the
target and its first-identifier variant cost 768
ordinary probes and 767 with reuse. A one-step jump
costs 765 ordinarily and 767 with reuse. A late
mismatch costs three ordinarily, 770 with full
restart and 768 with reuse. The dense comparison
case ties at 49,149 probes with reuse. There is no
uniform reason to replace ordinary jumps. The
minimax guarantee concerns byte probes and leaves
cache, vector and distribution-dependent costs open.

Replay [GMinimax](Data/GMinimax.csv) with `lake exe GMinimaxStudy | cmp - Research/Data/GMinimax.csv`.
