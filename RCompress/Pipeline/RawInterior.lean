import RCompress.Pipeline.RawStream

namespace RCompress.Brotli.Rolling
open Wire

def left : State → Nat
  | .payload _ _ _ (.raw n) | .payload _ _ _ (.metadata n) => n
  | _ => 0

def Cursor.interior (c : Cursor) (k : Nat) (xs : Bytes) :=
  if c.suffix.isEmpty && xs.length < left c.state then
    some (Cursor.mk (shrink c.state xs) [] (resized c.live xs))
  else c.chunk k xs

theorem short_read (u : State) {xs : Bytes} (early : xs.length < left u) :
    read u (unpack xs) = none ∧ aligned u = true := by
  have eq (d : Nat) (small : xs.length < d) :
      (alignedLiteral (8-(unpack xs).length%8) d).run (unpack xs) = none := by
    have r := Raw.aligned (pad := []) d xs (by decide)
    rw [ite_eq_right (by omega : ¬(Raw.valid [] ∧ d ≤ xs.length))] at r
    exact r
  match u with
  | .payload _ _ _ (.metadata n) | .payload _ _ _ (.raw n) =>
    simp only [read,eq n early,Option.map_none];exact ⟨trivial,rfl⟩
  | .payload _ _ _ .done | .payload _ _ _ (.coded _) | .start .. | .head .. |
    .body .. | .done .. => simp [left] at early

theorem clears (c : Cursor) {d : Cursor} (got : clip c = some d)
    (on : aligned d.state) : d.suffix = [] := by
  rw [clip] at got
  split at got
  · dsimp only at got
    split at got <;> cases got;rfl
  next no => cases got;contradiction

theorem interior_eq (c : Cursor) (k : Nat) (xs : Bytes) : c.interior k xs = c.chunk k xs := by
  rw [Cursor.interior]
  split
  next yes =>
    obtain ⟨empty,short⟩ := Bool.and_eq_true_iff.mp yes
    obtain ⟨miss,on⟩ := short_read c.state (xs := xs) (of_decide_eq_true short)
    have ok : pump k c.state (unpack xs) c.live = ⟨c.state,unpack xs,c.live⟩ := by
      rw [pump];split
      · rfl
      next got => rw [miss] at got;contradiction
    have split : Raw.split (unpack xs) = ([],xs) := by
      simp [Raw.split,unpack_length,groups_unpack]
    rw [Cursor.chunk,← optimized,Cursor.receive,List.isEmpty_iff.mp empty,List.nil_append,ok]
    simp only [clip,on,↓reduceIte,split]
    rfl
  next => rfl

end RCompress.Brotli.Rolling
