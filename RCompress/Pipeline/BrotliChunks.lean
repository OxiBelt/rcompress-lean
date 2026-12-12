import RCompress.Pipeline.BrotliAdvance

namespace RCompress.Brotli.Resume

/-- Exercise the public resumption interface with bounded input
    deliveries. Width zero uses one delivery for the remaining input. -/
def deliver (width limit : Nat) (s : Cursor) (xs : Bytes) : Cursor :=
  if width = 0 ∨ xs = [] then fastFeed s limit xs
  else
    let state := fastFeed s limit (xs.take width)
    deliver width limit state (xs.drop width)
termination_by xs.length
decreasing_by
  have : xs ≠ [] := fun eq => (by apply (show ¬(width = 0 ∨ xs = []) by assumption);exact .inr eq)
  have := List.length_pos_iff.mpr this
  rw [List.length_drop];omega

theorem deliver_eq (width limit : Nat) (s : Cursor) (xs : Bytes) :
    deliver width limit s xs = s.feed limit xs := by
  rw [deliver]
  split
  · exact fastFeed_eq ..
  next more =>
    rw [deliver_eq,fastFeed_eq,← Cursor.feed_append,List.take_append_drop]
termination_by xs.length
decreasing_by
  have : xs ≠ [] := fun eq => (by apply (show ¬(width = 0 ∨ xs = []) by assumption);exact .inr eq)
  have := List.length_pos_iff.mpr this
  rw [List.length_drop];omega

def incremental (ctx : ContextTables) (src : Sources) (ext : Bool) (width limit : Nat) (xs : Bytes) :=
  (deliver width limit (start ctx src ext) xs).finish

theorem incremental_eq (ctx : ContextTables) (src : Sources) (ext : Bool)
    (width limit : Nat) (xs : Bytes) :
    incremental ctx src ext width limit xs = Brotli.decode ctx src ext limit xs := by
  rw [incremental,deliver_eq]
  exact decode_eq ..

end RCompress.Brotli.Resume
