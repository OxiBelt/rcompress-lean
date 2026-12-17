# Independent fixed and dynamic ambiguity fixtures

[CatalogueControls](../RCompress/Formats/Zlib/Preset/CatalogueControls.lean) keeps the distinction between enlarging an allowed set and selecting a different intended dictionary. Adding candidates or granting more output can retain two witnessed valid outputs. It cannot resolve a previously observed conflict. A unique result or a failure can still change.

[NCCorpusStudy](../Experiments/NCCorpusStudy.lean) embeds independently generated wire octets. For each input it tests an empty catalogue, both singletons, both dictionaries together and one byte too little credit. The two outputs consist of repetitions of 01 02 01 and 02 00 02. The corresponding dictionaries prepend the single byte 54 hex to the respective triple. [NCCorpus](Data/NCCorpus.csv) records the actual outcomes. These are interoperability vectors and supply no timing evidence.

The following command generates and cross-checks the vectors with the system zlib. Different codec versions may choose other spellings. Every second decode at the recorded version consumed the entire input and returned the alternate sequence.

```bash
python3 -c '
import zlib
a = bytes.fromhex("010201")
b = bytes.fromhex("020002")
for n in (1,2,3,5,16,32,64,128,256,512,1024,2048,4096):
    c = zlib.compressobj(9, zdict=b"T"+a)
    src = c.compress(a*n) + c.flush()
    d = zlib.decompressobj(zdict=b"T"+b)
    try:
        recovered = d.decompress(src) + d.flush()
        outcome = "alternate" if recovered == b*n else "original" if recovered == a*n else "other"
        assert d.eof and not d.unused_data
    except zlib.error:
        outcome = "rejected"
    print(n, len(src), (src[6] >> 1) & 3, outcome, src.hex())
'
```

Reproduce with `lake exe CatalogueDecisionStudy NCCorpus | cmp - Research/Data/NCCorpus.csv`.
