# Compute a source budget during full Brotli decoding

## General observation law

For any state type σ, take a pure update from state and site
to state. The starting state and update do not control
whether a reference is legal. Each event occurs after
literal insertion and recent-code resolution. Every valid
result is independent of failed speculative work.

[ObserveSites](../RCompress/Formats/Brotli/ObserveSites.lean)
threads the state through the terminating body evaluator.
Only the old history size, literal count and resolved
reference are needed to form a site. The
[body](../RCompress/Formats/Brotli/ObserveBody.lean),
[meta-block](../RCompress/Formats/Brotli/ObserveMeta.lean)
and [sequence](../RCompress/Formats/Brotli/ObserveSequence.lean)
proofs recover a left fold in consumption order. Erasing
the measurement recovers the original decoder.
[ObserveStream](../RCompress/Formats/Brotli/ObserveStream.lean)
checks windows, credit, padding and the exact suffix.
It proves the folded result for *every* source derivation.
[ObserveFold](../RCompress/Formats/Brotli/ObserveFold.lean)
then equates any directly fused update with recording the
whole reverse trace, reversing it, and folding it afterwards.
The intermediate trace is eliminated in the fused executable.

[InspectBudget](../RCompress/Formats/Brotli/InspectBudget.lean)
instantiates the fold with the [compact summary](BrotliSourceBudget.md).
The returned report has the original window and first alignment
mark for the [wire editor](BrotliKeepSuffix.md). It gives
exactly the original decoder's output or rejection on every
input. A successful report is equivalent to sufficient credit
and a trace certificate. The summary has a constant-size
representation under the stated dictionary limits. The
observer still uses the byte decoder with a full output
history. The experiment makes no total heap bound from
the size of its observer alone.

## Experiments

`lake exe BClipStudy` regenerates the
[38 constructed cases](Data/BClip.csv) including 2,404 prefix
and credit queries. The evaluator is compared to the byte
decoder and an explicit trace first folded without intermediate
compaction. The custom dictionary caught a fixture error.
The first four-byte word expands to six bytes after parentheses.
The four-byte declaration is retained as a negative test.
Cases include references crossing the dictionary boundary.
Those follow the [specified interpretation](SharedDictionary.md).

For the [22 reference files](Data/BClipCorpus.csv), use
Brotli 1.2.0 and [the corpus](Corpus.md). The dictionary
is the first 16,384 bytes of the Alice workload. This is
deliberately a repeated dictionary for the admission study.
Alice overlaps its own source, so this is unsuitable for
estimating compression quality on held-out data.

```bash
set -eo pipefail
export LC_ALL=C
mkdir -p .research-cache/clip-in
head -c 16384 .research-cache/corpus/alice29.txt.bin > .research-cache/clip-in/base.raw
for f in .research-cache/corpus/*.bin
do
  base=${f##*/}
  for q in 6 11
  do
    brotli -q "$q" -D .research-cache/clip-in/base.raw -c < "$f" > ".research-cache/clip-in/$base.$q.br"
    brotli -dc -D .research-cache/clip-in/base.raw < ".research-cache/clip-in/$base.$q.br" | cmp - "$f"
  done
done
(cd .research-cache/clip-in && sha256sum -c ../../Research/Data/BClipInputs.sha256)
.lake/build/bin/BClipStudy .research-cache/corpus/*.bin
```

All inputs used exponent 24. There were 450,267 history
references, 9,741 LZ dictionary references and 14,557
static references. At the existing declaration the explicit
LZ floors sum to 277,230 bytes. The actual minima sum to
316,001 bytes because static words also constrain the
suffix. Relying only on the explicit offsets would overstate
aggregate removable bytes by 38,771. Nineteen files retain
the entire suffix. Two PTT5 files need no prefix, and
`kennedy.xls` at quality six needs 4,705 bytes. This saves
44,447 of 360,448 logical bytes across independent pairs.
A single backing dictionary retained by all clients would
still need the full 16,384 bytes. This distinction matters
to any future selection policy.
