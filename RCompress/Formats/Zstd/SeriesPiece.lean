import RCompress.Formats.Zstd.FrameFuel
import RCompress.Formats.Zstd.MoveChoice

namespace RCompress.Zstd.Retarget.Archive

inductive Piece where
  | standard (plan : Plan)
  | skip (wire : Bytes)

def Piece.count : Piece → Nat
  | .standard a => a.request.count
  | .skip _ => 0

inductive Accepted (p : Policy) (g : Goal) : Piece → Bytes → Bytes → Prop where
  | standard {xs out a} : Records p g xs out a → Accepted p g (.standard a) xs out
  | skip {xs tag payload} : FrameSpec (.skip tag payload) xs → Accepted p g (.skip xs) xs []

def item (p : Policy) (g : Goal) (k : Nat) (f : Frame) (xs : Bytes) : Option Piece :=
  match f with
  | .skip .. => some (.skip (keep f xs))
  | .standard h bs cs => do
    let q ← Dispatch.offer p g k ⟨h,bs,cs⟩
    return .standard ⟨h,q,keep f xs⟩

def first (p : Policy) (g : Goal) (upper k : Nat) (xs : Bytes) : Option (Piece × Bytes) := do
  let (f,rest) ← readWith upper xs
  let x ← item p g k f xs
  return (x,rest)

variable {p : Policy} {g : Goal} {xs out tail : Bytes} {x : Piece} {k upper : Nat}

theorem Accepted.output (ok : Accepted p g x xs out) : x.count = out.length := by
  cases ok with
  | skip => rfl
  | @standard _ _ a valid =>
    obtain ⟨z,_,_,_,_,_,_,_,sem,h⟩ := valid
    obtain ⟨q,e,sz,_⟩ := Retarget.complete sem g
    rw [h] at e
    cases e
    exact sz

theorem Accepted.frame (ok : Accepted p g x xs out) :
    ∃ f, FrameSpec f xs ∧ FrameOutput p f out := by
  cases ok with
  | skip spec => exact ⟨_,spec,.skip ..⟩
  | @standard _ _ a record =>
    obtain ⟨z,b,t,h,tag,eq,rest,_,⟨wire,tr,sem⟩,_⟩ := record
    exact ⟨_,has_tail.mpr ⟨a.keep,separate_iff.mpr
      ⟨h,b,t,tag,wire,tr,eq,rest⟩⟩,sem⟩

theorem item_sound {f : Frame} (shape : FrameSpec f xs)
    (got : item p g k f (xs ++ tail) = some x) :
    ∃ out, Accepted p g x xs out ∧ out.length ≤ k := by
  cases shape with
  | skip lo hi a b =>
    have spec := FrameSpec.skip lo hi a b
    rw [item,keep_skip spec] at got
    cases got
    exact ⟨_,.skip spec,Nat.zero_le _⟩
  | @standard h bs cs head body tr tag wire field =>
    rw [item,keep_standard tag wire field,Dispatch.offer_eq,Fused.offer_eq,SplitReplay.single_eq] at got
    obtain ⟨q,left,done⟩ := Option.bind_eq_some_iff.mp got
    obtain ⟨ys,decoded,price⟩ := Option.bind_eq_some_iff.mp left
    obtain ⟨run,le⟩ := (frame_exact p ..).mp decoded
    cases done
    exact ⟨ys,.standard ⟨⟨h,bs,cs⟩,body,tr,head,tag,List.append_assoc ..,rfl,rfl,
      ⟨wire,field,run⟩,price⟩,le⟩

theorem first_sound (budget : xs.length ≤ upper)
    (got : first p g upper k xs = some (x,tail)) :
    ∃ front out, Accepted p g x front out ∧ out.length ≤ k ∧ xs = front ++ tail := by
  rw [first,readWith_eq budget] at got
  obtain ⟨⟨f,rest⟩,frame,more⟩ := Option.bind_eq_some_iff.mp got
  obtain ⟨y,checked,done⟩ := Option.bind_eq_some_iff.mp more
  cases done
  obtain ⟨front,spec,rfl⟩ := frame_iff.mp frame
  obtain ⟨out,ok,le⟩ := item_sound spec checked
  exact ⟨front,out,ok,le,rfl⟩

theorem first_complete (ok : Accepted p g x xs out) (le : out.length ≤ k)
    (room : (xs ++ tail).length ≤ upper) : first p g upper k (xs ++ tail) = some (x,tail) := by
  rw [first,readWith_eq room]
  cases ok with
  | skip tag => simp [tag.read,item,keep_skip tag]
  | @standard _ _ a valid =>
    obtain ⟨z,b,t,h,tag,eq,rest,old,⟨wire,tr,sem⟩,price⟩ := valid
    have frame := FrameSpec.standard tag wire tr
    rw [eq,rest,← List.append_assoc h b t,frame.read]
    have run := (frame_exact p k z.frame _).mpr ⟨sem,le⟩
    cases z
    simp only at old
    simp only [Option.bind_eq_bind,Option.bind_some,item,Dispatch.offer_eq,Fused.offer_eq,
      SplitReplay.single_eq,run,price,Option.pure_def,keep_standard tag wire tr]
    rw [old,← rest]

end RCompress.Zstd.Retarget.Archive
