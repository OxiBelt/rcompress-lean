import RCompress.Formats.Brotli.Scalars.ReductionBounds

namespace RCompress.Brotli.Scalars

inductive Method where
  | predict
  | cached
  | streamed
  | balanced
  deriving DecidableEq, BEq, Repr

def Method.lookup (m : Method) (every : Bool) (xs ys : Bytes) : Option Span :=
  match m with
  | .predict => replay every xs ys
  | .cached => (prepare every xs).find (prepare every ys)
  | .streamed => (Mask.scan every .any xs ys).toSpan
  | .balanced => (Mask.tree every xs ys).execute.toSpan

theorem identical (m : Method) (every : Bool) (xs ys : Bytes) :
    m.lookup every xs ys = inferShift every xs ys := by
  cases m with
  | predict => exact once ..
  | cached => exact query ..
  | streamed => exact Mask.same ..
  | balanced => rw [Method.lookup,Mask.parallel,Mask.same]

theorem dispatch (select : Bool → Bytes → Bytes → Method) (every : Bool) (xs ys : Bytes) :
    expand ((select every xs ys).lookup every xs ys) = brute every xs ys := by
  rw [identical,oracle]

theorem choice (m : Method) (p : Parameter) (every : Bool) (xs ys : Bytes) :
    p.val ∈ expand (m.lookup every xs ys) ↔ Rewrites every (displacement p) xs ys := by
  rw [identical,membership,grammar]

end RCompress.Brotli.Scalars
