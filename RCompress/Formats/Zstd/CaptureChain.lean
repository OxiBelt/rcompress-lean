import RCompress.Formats.Zstd.CapturePart

namespace RCompress.Zstd.Retarget.Fused
open LZ SplitReplay

structure Total where
  position : Nat
  digest : XXH.State
  need : Need
  outer : Nat

def advance (v : Total) (b : Block) (a : Buffer) (n : Need) : Total :=
  ⟨v.position+a.size,XXH.feed v.digest a.toList,v.need.join n,max v.outer (Projection.outer b)⟩

/-- A successful block commits a ring update only when another block
    follows. Hash its output and discard it before the next step. -/
def walk (src : Sources) (old : Tracks) (ring : Ring) (k : Nat) (v : Total) :
    List Block → Option Total
  | [] => some v
  | b :: bs => do
    let (a,next,n) ← step src old ring v.position k b
    let u := advance v b a n
    if bs.isEmpty then return u
    else walk src next (ring.bulk src.ceiling a) (k-a.size) u bs

theorem walk_cons (src : Sources) (old : Tracks) (ring : Ring) (k : Nat)
    (v : Total) (b : Block) (bs : List Block) :
    walk src old ring k v (b::bs) =
      (do let (a,next,n) ← step src old ring v.position k b
          walk src next (ring.bulk src.ceiling a) (k-a.size) (advance v b a n) bs) := by
  cases bs <;> rfl

variable {src : Sources} {ring : Ring} {h : Bytes}

theorem walk_eq (held : ring.Growing src.ceiling h) (old : Tracks) (k : Nat)
    (v : Total) (pos : v.position = h.length) (bs : List Block) :
    walk src old ring k v bs =
      (do let (out,_) ← blocks src.ctx old h k bs
          let x ← Projection.analyze (Projection.view old) h.length bs
          return ⟨h.length+out.length,XXH.feed v.digest out,
            v.need.join x.need,max v.outer (Projection.width bs)⟩) := by
  induction bs generalizing old ring h k v with
  | nil =>
    cases v
    simp [walk,blocks,Projection.analyze,Projection.width,XXH.feed] at *
    exact pos
  | cons b bs ih =>
    rw [walk_cons,pos,step_eq held,blocks,Projection.analyze,Projection.width]
    cases head : part src.ctx old h k b with
    | none => rfl
    | some pair =>
      obtain ⟨a,next⟩ := pair
      obtain ⟨x,found,⟨_,_,len,more⟩,_⟩ := Projection.single (part_iff.mp head).1
      have growing := held.bulk a.toArray
      rw [List.toList_toArray] at growing
      have count : (advance v b a.toArray x.need).position = (h ++ a).length := by
        simp [advance,pos]
      simp only [Option.bind_eq_bind,Option.bind_some,Option.pure_def,found,ih growing _ _ _ count,
        List.length_append,List.size_toArray,more,len]
      cases result : blocks src.ctx next (h ++ a) (k-a.length) bs with
      | none => rfl
      | some pair =>
        obtain ⟨out,t⟩ := pair
        cases Projection.analyze (Projection.view next) (h.length+a.length) bs <;>
          simp [Projection.add,Nat.max_assoc,Nat.add_assoc,Need.join_assoc,advance,XXH.feed_append]

end RCompress.Zstd.Retarget.Fused
