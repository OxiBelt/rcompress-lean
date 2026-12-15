# Sparse evaluation of the joint DEFLATE pricing key

In the [181-bit numbering](DeflatePackedJointPrices.md),
the contribution of a coordinate set to zero is a difference
of identical counts. No read is required to obtain that
difference. A test selects whether to issue the two reads.
[SparsePrices](../RCompress/Formats/Deflate/SparsePrices.lean)
proves the optimized and full rankings agree.

## Counting

If the vector has u nonzero coordinates, the schedule uses
exactly 2u table reads, each with a valid relative index.
Charge six potential units per nonzero. A coordinate of price w
can fall short of this charge by at most max(0,6−w). Thus the
potential is bounded by the consumed budget plus the sum of
these deficits. With p long zero runs the total deficit is at
most 135+5p, while the free budget is 318−18p. It follows that

    6u ≤ 453−13p,  u ≤ 75.

A checked 318-width input attains 75 nonzeros and 150 table
reads. It uses no long zero runs. This is a tight witness
for arbitrary bounded width words. The physical codebook
conditions can restrict the domain further. Similarly,
p ≤ 16 for actual maximal runs because a pair of long
zero runs needs an intervening nonzero.

## A sharp work threshold

Let R charge one table read and T charge one test. The
model omits all common work. The dense charge is
2(122+p)R, the sparse charge is 2uR+(122+p)T. The latter
never exceeds the former over this input domain exactly
when 122T ≤ 94R. The witness fixes necessity. The two
general bounds and T ≤ 2R give sufficiency. Reduced read
count alone therefore cannot justify unconditional use.

[DSparseStudy](../DSparseStudy.lean) checks equivalence and
bounds on the extremal input, 1,024 short inputs and 1,024
long modulated inputs at four price pairs. At R = 61 and
T = 47, the witness ties at 14,884. At equal positive
prices the witness favors dense evaluation, while all
modulated cases favor sparse evaluation. At R = 2 and
T = 3, 369 modulated inputs favor dense and 643 favor
sparse. Replay [the table](Data/DSparse.csv) with
`lake exe DSparseStudy | cmp - Research/Data/DSparse.csv`.

A future implementation can compare against the dense path
using its workload-specific support distribution. Keep the
selector cost separate and account for unpredictable tests
and memory locality. Sparse evaluation changes the number of
reads but retains the original indexing and backing table.
