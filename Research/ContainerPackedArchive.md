# Packed archive reading under both admission policies

## Refinement

[PackedArchive](../RCompress/Formats/Container/PackedArchive.lean) attaches the [packed chunk dispatcher](ContainerPackedDispatch.md)
to both ordinary and early-check archive read policies. A remaining
signature, header, length register, or live body determines the output
state exactly. `step_eq` covers every byte including mismatches.
`feed` generalizes to any packet prefix. In the early reader the check
fires at the old point and inspects the same obligations. The two
policies may disagree on how soon to reject but the final extraction
result is the same for all byte strings and cut patterns.

`accepted` characterizes success by the independent layout,
payload-cap, resource and finalization requirements. `compact`,
`complete` and `compressed` lift the three archive round trips to
arbitrary partitions at the full chunk cap. They retain the original
extent and decoded-credit hypotheses. The compressed case assumes a
Brotli stream of the specified output. A future port must retain the
chosen footer convention as an explicit parameter.

## Tests and limits

[JFileStudy](../JFileStudy.lean) constructs a raw three-byte resource with one directory before
or after it. It varies both footer conventions, every pair of actual and
copied field widths from one to nine, and directory field widths one and
nine. All copies describe the same numeric length. Only the nine equal
pairs per case reproduce valid bytes. Every cut checks guarded and
ordinary final results. It also compares live partial results with
a varying chunk cap and verifies refusal with insufficient output
credit.

[JFile](Data/JFile.csv) records 10,116 ordinary prefix refusals under these reduced caps
and zero additional early refusals. The geometric check can validate
a possible future row of another width. It cannot predict which width
the actual input will supply. The sample contains no overlapping
advertised records. Retain the later exact byte check. The state
refinement changes the representation, without reducing the number
of input bytes or promising a CPU speedup.

Reproduce with `lake exe JFileStudy | cmp - Research/Data/JFile.csv`.
