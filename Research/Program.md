# Research protocol

## Evidence

Classify each claim by the strongest evidence it actually has.

| Label | Required evidence |
|---|---|
| Theorem | A Lean declaration with audited dependencies, hypotheses and conclusion |
| Bound | A theorem about explicitly defined counts, with the parameter range |
| Model | A comparison under named cost rules and resource parameters |
| Experiment | Executable command, seed or input digest, settings and observed output |
| Hypothesis | A falsifiable prediction and the missing experiment or proof |

Keep unproved claims in prose. A negative result is a deliverable. Save a
minimal witness and a replay command, state which claim it invalidates
and describe any narrower surviving hypothesis. Do not report modeled
work, memory traffic or vector rounds as measured CPU speed.

## Working method

1. Define admissible outputs independently of the algorithm. For a stream,
   include consumed input, remaining bits, errors and finalization.
2. Build a transparent evaluator and an exhaustive small-instance oracle.
   Check both soundness and coverage before calling a search exact.
3. State an optimization, its assumptions and a way to falsify it.
   Compare against a baseline on the same inputs. Charge setup, search,
   tables, temporary storage, fallback and finalization.
4. Prove refinement, progress, resource bounds and any approximation
   guarantee. Use a separate theorem for extension to new state, such as
   entropy tables or repeated offsets.
5. Save the frontier for each workload and resource profile. Break equal
   cost ties deterministically only for displaying a witness. Report both
   code bits and complete wire bytes when a serializer exists.
6. Publish a handoff covering design, invariants, proofs, complexity,
   rejected alternatives, counterexamples, vectors and unresolved risks.
   Use a signed milestone commit after clean qualification.

For deterministic experiments start with all binary words through length
10. Extend with runs, periods, boundary lengths, changing distributions,
pseudo-random data and structured inputs. Record generation and evaluation
sets separately. Cache larger licensed inputs locally under
`.research-cache/` with a provenance and digest manifest. Keep reference
tool observations separate from Lean test results.

## Order of investigation

First study the coupled parse and copy problem. A position may admit many
matches of the same length. Can a decoder's allowed lane dependencies
safely shrink that search? Compare the result with periodic reconstruction
and with a fully enumerated parser. Test the assumptions on fixed and
dynamic DEFLATE coding, then on stateful Zstandard sequences. Address
block selection, entropy layouts, speculative execution, checksum fusion
and streaming as the format layers mature.

A logical retained-distance bound excludes physical allocation and index
space. A reduction in graph edges excludes the cost of finding those
edges. Keep these distinctions visible when evaluating a candidate.

## Prior work and handoff context

- [Senjak and Hofmann, An Implementation of Deflate in Coq](https://epub.ub.uni-muenchen.de/47349/)
  motivates a relational reading of the wire format.
- [lean-zip](https://github.com/kim-em/lean-zip) is prior work on Lean
  verification of compression. No codec dependency or implementation is
  imported from it.
- [Ferragina, Nitto and Venturini](https://arxiv.org/abs/0802.0835) and
  [Farruggia et al.](https://epubs.siam.org/doi/10.1137/1.9781611973402.115)
  provide baselines for bit-optimal and bicriteria LZ parsing.
- [Larmore and Hirschberg](https://ics.uci.edu/~dhirschb/pubs/LenLimHuff.pdf)
  provide a baseline for length-limited coding.
- The [reference architecture](https://github.com/OxiBelt/rcompress/blob/b84be7027132dab4e20be28d2d934dbc7276934fb40c052466aff623eda2ae87/docs/Architecture.md)
  calls for input-split invariance, bounded decoding and explicit errors.
  Its implementation is deliberately outside this work.
