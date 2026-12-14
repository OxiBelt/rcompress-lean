import RCompress.Formats.Shared.TrimExact

namespace RCompress.Shared.Selection
open Wire Brotli Resize Retention

structure Pair where
  dictionary : Bytes
  stream : Bytes
  deriving Repr, DecidableEq, BEq

/-- The unchecked emission step is only for the same two input
    buffers as the validated catalog. Use choose at the byte boundary. -/
def Catalog.write (q : Catalog) (dict xs : Bytes) (lanes j k : Nat) : Option Pair := do
  let patch ← File.cut dict k
  return ⟨patch.apply dict,q.report.annotate xs (q.window j) lanes⟩

def choose (s : Standard) (large : Bool) (limit : Nat) (dict xs : Bytes)
    (lanes j k : Nat) : Option Pair := do
  let q ← plan s large limit dict xs
  if (j,k) ∈ q.menu then q.write dict xs lanes j k else none

variable {s : Standard} {large : Bool} {limit lanes j k : Nat}
  {dict xs out : Bytes} {q : Catalog} {pair : Pair}

theorem emitted (read : plan s large limit dict xs = some q) (mem : (j,k) ∈ q.menu)
    (lanes : Nat) :
    ∃ pair, q.write dict xs lanes j k = some pair ∧
      pair.dictionary = (q.dictionary.trim k).put ∧
      pair.dictionary.length + (q.dictionary.lz.length-k) ≤ dict.length ∧
      pair.stream.length = q.report.price xs (q.window j) ∧
      decompress s large dict limit xs = some q.decoded ∧
      decompress s large pair.dictionary limit pair.stream = some q.decoded := by
  obtain ⟨wire,credit,cert⟩ := plan_iff.mp read
  have allow := (selected read mem).1
  obtain ⟨edit,got,_,smaller,size,yes,replay⟩ := trimmed_pair wire cert allow credit lanes
  have low : k ≤ q.dictionary.lz.length := by simpa [File.compile] using allow.2.2.1
  obtain ⟨_,patch,eq,_⟩ := File.exact_cut wire low
  rw [got] at patch
  cases patch
  refine ⟨⟨_,_⟩,?_,eq,smaller,size,yes,replay⟩
  rw [Catalog.write,got]
  rfl

theorem sound (hit : choose s large limit dict xs lanes j k = some pair) :
    ∃ out, Optimal s large limit dict xs out j k ∧
      decompress s large dict limit xs = some out ∧
      decompress s large pair.dictionary limit pair.stream = some out := by
  obtain ⟨q,read,more⟩ := Option.bind_eq_some_iff.mp hit
  split at more
  next enabled =>
    obtain ⟨_,ok,_,_,_,src,tgt⟩ := emitted read enabled lanes
    rw [more] at ok
    cases ok
    exact ⟨_,(selected read enabled).2,src,tgt⟩
  next => contradiction

theorem accepts :
    (choose s large limit dict xs lanes j k).isSome ↔ ∃ out, Optimal s large limit dict xs out j k := by
  rw [Option.isSome_iff_exists]
  constructor
  · rintro ⟨_,yes⟩
    obtain ⟨_,ok,_⟩ := sound yes
    exact ⟨_,ok⟩
  · rintro ⟨_,ok⟩
    obtain ⟨_,read,_,mem⟩ := Selection.exact.mpr ok
    obtain ⟨pair,eq,_⟩ := emitted read mem lanes
    refine ⟨pair,?_⟩
    simp [choose,read,mem,eq]

end RCompress.Shared.Selection
