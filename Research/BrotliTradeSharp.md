# Realizing all 53 Shared Brotli resource alternatives

The [abstract address example](BrotliTrade.md) leaves a
reachability question. Can any legal compressed file and
dictionary force every point on that frontier? The answer
is yes in the finite, unbounded-resource semantic model.

## Family

Choose n from 10 through 24 for ordinary syntax or through
62 for extended syntax. Let S(n) = 2^n−16. Set the source
exponent to 10 in the selected syntax. Use an LZ dictionary
of length S(n)−S(10), two custom four-byte words and one
identity transform. Fill the output with S(n) copies of
byte 65, using raw meta-blocks of at most 65,536 bytes.
Finish with a compressed block of four output bytes.

The last block has no insertion, copy length four and
distance S(n)+1. Its address is static word zero because
the accessible history and the dictionary together have
length S(n). It appends the four bytes of the first custom
word. For exponent j ≤ n the address condition forces the
retained dictionary to have size S(n)−S(j). Each larger
window through n reduces the retained suffix. Exponents
above n do not help, since at n no dictionary bytes are
needed for this reference. The custom tables stay present.

[TradeTables](../RCompress/Experiments/TradeTables.lean)
constructs a valid dictionary and checks the maximum
representable distance of the active tag for each n.
[TradeCommand](../RCompress/Experiments/TradeCommand.lean)
and [TradeWord](../RCompress/Experiments/TradeWord.lean)
prove the actual singleton coding header, extra bits,
command grammar and static copy. The largest distance
is 2^62−15. Its active tag is legal under the full
[RFC 9841 §6](https://www.rfc-editor.org/rfc/rfc9841#section-6)
profile. Small-integer decoder profiles may impose
additional restrictions.

[TradeFile](../RCompress/Experiments/TradeFile.lean)
derives a complete finite execution by strong induction on
the remaining raw length and connects it to the
[executable catalog](BrotliPaired.md).
[TradeSharp](../RCompress/Experiments/TradeSharp.lean)
proves that every exponent from 10 through n, and only
those exponents, appears with the stated suffix length.
At the endpoint the planner returns 15 or 53 entries
respectively. The proof quantifies over the standard data
bundle because the custom table shields the command from
variations in the supplied built-in data.

## Cost and execution boundary

The proof does not allocate the largest file. It reasons
over finite lists through their lengths and inductive
semantics. Both the dictionary and output in the extreme
extended case are of exabyte order. Do not materialize
these witnesses as a routine test. A port may set resource
limits independently and should allocate space for the
returned points according to the permitted exponents.

`lake exe BWideStudy` checks n = 10, 11, 14 and 17 for
both modes. The [eight rows](Data/BWide.csv) give 32
efficient pairs. Each is materialized, checked for exact
conservation and decoded under the actual serialized
custom dictionary. At n=17, two raw blocks are required.
The totals in each row count alternative files separately.

To permit a second decoder to check the same bit choices
with a supported dictionary API, the driver also generates
companions. They use the same raw LZ suffix and wire with
the built-in first word `time` in place of the custom
`abcd`. Both Lean and Brotli 1.2.0 decoded all 32 companion
vectors. This checks the code and address arithmetic.
Only Lean tests the custom dictionary serialization here.

```bash
set -eo pipefail
lake exe BWideStudy .lake/bwide
for f in .lake/bwide/*.br
do
  if test -s "${f%.br}.raw"; then
    brotli -dc -D "${f%.br}.raw" < "$f" | cmp - "${f%.br}.bin"
  else
    brotli -dc < "$f" | cmp - "${f%.br}.bin"
  fi
done
```
