# A common byte program for cross-token replay

## Question and prior art

Can a vector issue cross both token and match boundaries without
changing the wire? The earlier [mixed-wave result](MixedWaves.md)
minimizes work **within a match**. Its accounting restarts on the
next token. This study asks when two or more partial issues can
share lanes, how to account for dependency resolution, and how
an encoder can expose those opportunities.

[Massively-Parallel Lossless Data Decompression](https://arxiv.org/abs/1606.00519)
studies within-block parallelism and avoiding dependencies during
encoding. [Height-Bounded Lempel-Ziv Encodings](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ESA.2024.18)
study dependency height for direct access. [ACEAPEX](https://arxiv.org/abs/2606.04268)
explores resolving offsets at encoding time. A [later decoder study](https://arxiv.org/abs/2608.10188)
also discusses limitations of dependency-only explanations of
throughput. The model here uses the existing backward offsets and
an arbitrary ordered list of output windows. The research question
is local scheduling at fixed wire semantics. The formal development
is independent. No priority claim is made for pointer doubling,
dependency scheduling or LZ parsing.

## Validation and lowering

[ByteProgram](../RCompress/Algorithms/Waves/ByteProgram.lean) translates a literal to a constant and a length n match
to n consecutive uses of the same backward distance. Thus the
meaning of the program is independent of where an issue starts.
`accurate` follows from the independent [copy relation](Replay.md).
For any legal program and any operation, `cursor` identifies the
output byte using the original history and exactly the preceding
output prefix. It includes dictionary references and overlap.

`check` inspects only token information and numerical history
availability. It enforces the complete range, positive distance
and length, history availability and output credit. `preflight`
characterizes acceptance. `work` bounds the charged token checks
on arbitrary input by min(token count, credit+1). `capacity` bounds
the admitted program by the output budget and the configured maximum
token extent. `exact` is a two-sided comparison with the original
option-valued scalar reader. It is silent about which error a richer
interface reports first.

## Reproduction and transfer

[WOpStudy](../WOpStudy.lean) enumerates all lists through four tokens from a ten-symbol
alphabet under two profiles, three presets and five credits. It
compares preflight with decoding first and filtering by actual output
size. Over the 333,330 cases in [WOp](Data/WOp.csv) the checks visit 483,260
tokens and the accepted programs contain 79,993 operations. A separate
2^80-length match is rejected numerically. Reproduce with `lake exe WOpStudy | cmp - Research/Data/WOp.csv`.

The executable list reference materializes one operation per output
byte and repeatedly traverses history. This is a correctness oracle.
A bounded implementation should validate runs before expansion,
keep a cursor inside the current token, and generate only the next
window of descriptors. Include the cost of that translation in
any performance model. Use a separate admission policy if callers
require partial output before all tokens have been seen.

## Verification window

The hosted full build, fresh kernel replay and cumulative executable
checks share a 120-minute job limit on the LZ research branches.
Earlier runs of the smaller suite have taken more than one hour.
The additional time accommodates further proof modules and vector
comparisons. No validation stage is removed. This administrative
limit is independent of algorithm cost measurements.
