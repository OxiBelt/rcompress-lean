# Exact shuffle depth and the sharp width limit

## Numerical form

Use one-based indices, with zero denoting a literal or a dependency
outside the issue. The parent of i on a backward distance d is
max(0,i−d), and a literal's parent is zero. Zero has parent zero.
The numerical problem does not encode the literal byte or external
address. The descriptor table still carries that information.

[WaveSeparation](../RCompress/Algorithms/Waves/WaveSeparation.lean) shows that the symbolic address after a walk is exactly this
iterated parent. `exact_iff` equates readiness of every table entry
with every numerical ancestor after 2^r steps being zero.
`finished` transfers the condition to the actual reader on an
admitted program. Satisfying the numerical test alone does not
validate an external address.

## Sharpness

On a uniform distance-d run of n bytes the k-th ancestor of i
is max(0,i−kd). The final lane is decisive, so an issue with
r forwarding stages suffices precisely when n ≤ 2^r d. For
d positive the least r is zero if n ≤ d, and otherwise

    1 + floor(log2(floor((n−1)/d))).

`constant` proves this is the exact boundary, including rejection
one step below a positive threshold. `worst` uses distance one and
one preset byte to prove necessity for a width guarantee covering
all admitted inputs. This lower bound is specific to the given
doubling algorithm and initialization. A periodic gather can
resolve a single match directly using a different descriptor.

## Checks and transfer

[WDepthStudy](../WDepthStudy.lean) checks the result with scalar byte execution and the
existing periodic copy, and also finds the first acceptable
exponent by enumeration. [WDepth](Data/WDepth.csv) includes values just below and
above powers of two times d. The direct column uses a lane
capacity of d without a further width cap. Its wave count and
the forwarding stage count have different units. A comparison
must charge gathering and building the tables. Reproduce with
`lake exe WDepthStudy | cmp - Research/Data/WDepth.csv`. For future code compute a bit length of the quotient in
the nontrivial branch. Avoid a potentially overflowing product
when checking a maximum-width case.
