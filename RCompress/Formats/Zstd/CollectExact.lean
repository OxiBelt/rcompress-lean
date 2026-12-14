import RCompress.Formats.Zstd.WholeSeries

namespace RCompress.Zstd.Retarget.Archive

variable {p : Policy} {g : Goal} {xs out : Bytes} {k : Nat} {pieces : List Piece}

theorem collectable {fs : List Frame} (syntaxOk : Series fs xs)
    (sem : Joined (FrameOutput p) fs out) (g : Goal) :
    ∃ entries, Collected p g entries xs out := by
  induction syntaxOk generalizing out with
  | empty => cases sem; exact ⟨_,.nil⟩
  | cons first _ ih =>
    cases sem with
    | cons head tail =>
      obtain ⟨more,rest⟩ := ih tail
      cases first with
      | skip a b c d =>
        cases head
        exact ⟨_,.cons (.skip (.skip a b c d)) rest⟩
      | @standard h bs cs pre body tr tag blocks check =>
        let z : Packet := ⟨h,bs,cs⟩
        have ok : source p z body tr _ := ⟨blocks,check,head⟩
        obtain ⟨q,got,_⟩ := Retarget.complete ok g
        exact ⟨_,.cons (.standard (a := ⟨h,q,body ++ tr⟩)
          ⟨z,body,tr,pre,tag,List.append_assoc ..,rfl,rfl,ok,got⟩) rest⟩

theorem prepare_exact :
    (prepare p g k xs).isSome = true ↔ ∃ out, Stream p xs out ∧ out.length ≤ k := by
  rw [Option.isSome_iff_exists]
  constructor
  · rintro ⟨entries,got⟩
    obtain ⟨ne,ys,ok,le⟩ := prepare_iff.mp got
    exact ⟨ys,⟨ne,ok.shape.2⟩,le⟩
  · rintro ⟨ys,⟨ne,_,syntaxOk,sem⟩,le⟩
    obtain ⟨entries,ok⟩ := collectable syntaxOk sem g
    exact ⟨entries,prepare_iff.mpr ⟨ne,ys,ok,le⟩⟩

def retained : Piece → Nat
  | .skip bytes => bytes.length
  | .standard a => a.keep.length

theorem Collected.counts (ok : Collected p g pieces xs out) :
    (pieces.map Piece.count).sum = out.length ∧
    (pieces.map retained).sum ≤ xs.length := by
  induction ok with
  | nil => exact ⟨rfl,Nat.le_refl _⟩
  | @cons x ps a b left right first _ ih =>
    simp only [List.map_cons,List.sum_cons,first.output,ih.1,List.length_append]
    have le : retained x ≤ a.length := by
      cases first with
      | skip => exact Nat.le_refl _
      | @standard _ _ plan valid =>
        obtain ⟨_,_,_,header,_,eq,_⟩ := valid
        rw [eq,List.length_append,retained]
        omega
    exact ⟨trivial,Nat.add_le_add le ih.2⟩

theorem count_eq (p : Policy) (g : Goal) (k : Nat) (xs : Bytes) :
    (prepare p g k xs).map (fun pieces => (pieces.map Piece.count).sum) =
      (decode p k xs).map List.length := by
  apply Option.ext
  intro n
  rw [Option.map_eq_some_iff,Option.map_eq_some_iff]
  constructor
  · rintro ⟨plans,got,rfl⟩
    obtain ⟨ne,ys,ok,le⟩ := prepare_iff.mp got
    exact ⟨ys,(decode_iff p ..).mpr ⟨⟨ne,ok.shape.2⟩,le⟩,ok.counts.1.symm⟩
  · rintro ⟨ys,got,rfl⟩
    obtain ⟨⟨ne,_,syntaxOk,sem⟩,le⟩ := (decode_iff p ..).mp got
    obtain ⟨plans,ok⟩ := collectable syntaxOk sem g
    exact ⟨plans,prepare_iff.mpr ⟨ne,ys,ok,le⟩,ok.counts.1⟩

end RCompress.Zstd.Retarget.Archive
