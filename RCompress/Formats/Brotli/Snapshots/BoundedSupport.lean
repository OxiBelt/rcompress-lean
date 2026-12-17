import RCompress.Formats.Brotli.Snapshots.LocalLabels

namespace RCompress.Brotli.Snapshots
open Segment Segment.Lane

namespace Palette

/-- Store a new label once, spending one unit of capacity. Accesses
    to a known label remain free even with no remaining capacity. -/
def gather (left : Nat) (book : List UInt64) : List UInt64 → Option (List UInt64)
  | [] => some book
  | x::xs =>
    if x ∈ book then gather left book xs
    else if left = 0 then none
    else gather (left-1) (x::book) xs

def limited (cap : Nat) (vs : List UInt64) := gather cap [] vs

theorem success {left : Nat} {book vs out : List UInt64}
    (nodup : book.Nodup) (h : gather left book vs = some out) :
    out.Nodup ∧ out.length ≤ book.length+left ∧
    ∀ x, x ∈ out ↔ x ∈ book ∨ x ∈ vs := by
  induction vs generalizing left book with
  | nil => cases h; simp [nodup]
  | cons y ys ih =>
    rw [gather] at h
    split at h
    next mem =>
      obtain ⟨a,b,c⟩ := ih nodup h
      refine ⟨a,b,?_⟩
      intro x
      rw [c,List.mem_cons]
      grind
    next fresh =>
      split at h
      · contradiction
      next pos =>
        obtain ⟨a,b,c⟩ := ih (List.nodup_cons.mpr ⟨fresh,nodup⟩) h
        rw [List.length_cons] at b
        refine ⟨a,by omega,?_⟩
        intro x
        rw [c,List.mem_cons,List.mem_cons]
        grind

theorem bounded {cap : Nat} {vs book : List UInt64} (h : limited cap vs = some book) :
    Represents book vs ∧ book.length ≤ cap := by
  obtain ⟨a,b,c⟩ := success (List.nodup_nil (α := UInt64)) h
  exact ⟨⟨a,by simpa using c⟩,by simpa using b⟩

theorem readLabels {cap : Nat} {vs book : List UInt64}
    (h : limited cap vs = some book) (i : Nat) :
    (ranks book vs)[i]?.bind (fun k => book[k]?) = vs[i]? :=
  atIndex (bounded h).1 i

end Palette

end RCompress.Brotli.Snapshots
