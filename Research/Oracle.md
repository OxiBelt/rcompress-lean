# Handoff · Exhaustive LZ parsing

## Result

For a fixed history, input and `Limits`, `enumerate` in `RCompress.LZ`
returns every valid token stream. The declarative specification does not
mention the enumerator. `best` minimizes a caller-supplied natural-valued
price for the **whole** stream, even a price depending on previous offsets
or downstream tables. A price cannot make an invalid sequence valid. Use
a richer legality relation for formats with additional restrictions.

`oracle` computes a frontier of distinct `Cost` triples by all-pairs
comparison. It can include a bit-optimal parse that has more copy rounds
than a larger parse. `oracle_exact` identifies membership with Pareto
efficiency over the declarative semantics. `best_min` certifies the scalar
objective. `best_roundtrip` establishes losslessness independently of
the price.

## Enumeration argument

A valid first token fixes both the emitted prefix and the remaining
suffix (`expands_split`). Try the first literal and every candidate length
and distance through the configured limits and available data. Use scalar
replay to check the prefix. `mem_full` gives the local equivalence and
`distance_order` gives strictly increasing distances. Every nonempty edge
consumes at least one byte. Therefore a depth of input length suffices,
including with a nonempty preset dictionary. `mem_paths` proves the precise
fuel condition and `mem_enumerate` removes it. The all-literals fallback
proves the search is never empty.

The bound `enumerate_bound` is (1 + M W)ⁿ returned parses for n input bytes,
maximum copy length M and window W. This follows from `edges_bound` and
the recursion depth and is intentionally loose. The reference search
repeats suffixes and stores entire candidate lists. With P paths, storing
the paths needs at most nP token slots, excluding list and recursion
overhead. The frontier comparison is quadratic in distinct costs, plus
deduplication. This algorithm is intended for small instances only.

## Reproduction

Run `lake exe Survey`. `words_correct`, `words_length`, `words_nodup`
and `mem_boundedWords` establish the generator domain. Enumerate binary
byte words in increasing length and lexicographic order with empty history,
window 32768 and match lengths 3 through 258. Use 8 bits per literal and
12 per copy, without headers or alignment. This stylized price isolates
the parsing choice.

| Bytes | Words | Parses observed | Greedy losses | Maximum gap in bits |
|---:|---:|---:|---:|---:|
| 0 | 1 | 1 | 0 | 0 |
| 1 | 2 | 2 | 0 | 0 |
| 2 | 4 | 4 | 0 | 0 |
| 3 | 8 | 8 | 0 | 0 |
| 4 | 16 | 18 | 0 | 0 |
| 5 | 32 | 46 | 0 | 0 |
| 6 | 64 | 126 | 0 | 0 |
| 7 | 128 | 358 | 0 | 0 |
| 8 | 256 | 1052 | 0 | 0 |
| 9 | 512 | 3196 | 20 | 8 |
| 10 | 1024 | 9990 | 82 | 8 |

The first witness is the byte sequence **0 0 0 1 0 0 0 0 0**.
After four literals the longest parser copies three bytes from distance
four and emits two more literals. One extra literal instead enables a
distance-one copy of length four. `Experiments.trap_costs` proves the
60 versus 52 comparison by kernel reduction. `trap_lower` proves the
lower bound against **all** valid parses. Minimality of the witness length
within the tested domain and aggregate counts are experimental.

The practical handoff is a regression for any proposed lazy or bounded
parser. Use independent wire prices and include end-of-block bits before
generalizing. The longest search is exhaustive locally, so this loss does
not arise from failing to find a longer match at the current position.
The result supplies no universal regret bound for greedy parsing.
