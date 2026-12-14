import RCompress.Formats.Zstd.HeaderSchedule
import RCompress.Formats.Zstd.CollectExact

namespace RCompress.Zstd.Retarget.Archive
open SeriesCost

abbrev Select := Header → Forms

def jobs (allow : Select) : List Piece → List Task
  | [] => []
  | .skip _ :: ps => jobs allow ps
  | .standard a :: ps => ⟨a.request,allow a.original⟩ :: jobs allow ps

/-- Copy a skippable frame untouched. Each standard frame consumes
    exactly one header and keeps every byte after its original header. -/
def render : List Piece → List RawHeader → Option Bytes
  | [],[] => some []
  | [],_::_ => none
  | .skip data :: ps,rs => (render ps rs).map (data ++ ·)
  | .standard _ :: _,[] => none
  | .standard a :: ps,r::rs => (render ps rs).map (a.emit r ++ ·)

def base (ps : List Piece) := (ps.map retained).sum

variable {p : Policy} {g : Goal} {xs out : Bytes} {ps : List Piece} {rs : List RawHeader}
  {allow : Select}

theorem assembled (collected : Collected p g ps xs out)
    (plan : Admits (jobs allow ps) rs) :
    ∃ ys fs, render ps rs = some ys ∧ ys.length = base ps + (bill fee rs).bytes ∧
      (xs ≠ [] → ys ≠ []) ∧ Series fs ys ∧
      ∀ rule, g.requires rule → Joined (FrameOutput (g.apply p rule)) fs out := by
  induction collected generalizing rs with
  | nil =>
    cases plan
    exact ⟨_,_,rfl,rfl,fun e => e,.empty,fun _ _ => .nil⟩
  | @cons x ps a b left right head _ ih =>
    cases head with
    | @skip _ tag payload wire =>
      obtain ⟨ys,fs,done,length,_,shape,sem⟩ := ih plan
      have ne : a ++ ys ≠ [] := List.ne_nil_of_length_pos
        (by have := wire.progress; rw [List.length_append]; omega)
      refine ⟨a++ys,.skip tag payload::fs,by simp [render,done],?_,fun _ => ne,
        .cons wire shape,fun rule req => .cons (.skip ..) (sem rule req)⟩
      simp [base] at length
      simp [base,retained,length,Nat.add_assoc]
    | @standard _ _ record known =>
      cases plan with
      | @cons _ _ r rs use clear tail =>
        obtain ⟨ys,fs,done,length,_,shape,sem⟩ := ih tail
        obtain ⟨z,body,tr,_,_,_,suffixEq,_,src,got⟩ := known
        obtain ⟨f,on,offer⟩ := use
        have emits : Delivers p g z body tr left (allow record.original) r :=
          ⟨clear,f,on,(Retarget.exact src got).mp offer⟩
        obtain ⟨wire,replay⟩ := emits.emit
        rw [← suffixEq] at wire
        have positive := wire.progress
        have ne : record.emit r ++ ys ≠ [] := List.ne_nil_of_length_pos
          (by rw [List.length_append,Plan.emit]; omega)
        refine ⟨record.emit r ++ ys,z.withHeader r :: fs,by simp [render,done],?_,
          fun _ => ne,.cons wire shape,fun rule req => .cons (replay rule req) (sem rule req)⟩
        unfold base at length ⊢
        simp only [List.length_append,Plan.emit,bill,plus,fee,List.map_cons,List.sum_cons,
          retained,length]
        omega

theorem preserves (collected : Collected p g ps xs out) (ne : xs ≠ [])
    (plan : Admits (jobs allow ps) rs) :
    ∃ ys, render ps rs = some ys ∧ ys.length = base ps + (bill fee rs).bytes ∧
      ∀ rule, g.requires rule → Stream (g.apply p rule) ys out := by
  obtain ⟨ys,fs,done,len,positive,wire,sem⟩ := assembled collected plan
  exact ⟨ys,done,len,fun rule req => ⟨positive ne,fs,wire,sem rule req⟩⟩

end RCompress.Zstd.Retarget.Archive
