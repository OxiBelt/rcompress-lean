import RCompress.Formats.Zstd.Group
import RCompress.Formats.Zstd.Section

namespace RCompress.Zstd.Group
open RCompress.Zstd.Seq

def tables (previous : Option Tables) (qs : List Sequence) : Option Tables :=
  if qs = [] then previous else some defaults

def optimize (enabled : Bool) (r : Repeats) (qs : List Sequence) :=
  if enabled then (rewrite r qs).getD qs else qs

def pack (qs : List Sequence) : Bytes :=
  if qs = [] then writeAmount 0 else (standard qs).getD []

variable {r t : Repeats} {h a xs : Bytes} {qs : List Sequence} {rule : WindowRule}

theorem positive (old : Option Tables) (ne : qs ≠ []) (maxCount : qs.length < 98048)
    (done : encodePayload defaults qs = some a) :
    standard qs = some (pack qs) ∧ Section old qs (some defaults) (pack qs) ∧
    pack qs = writeAmount qs.length ++ [0] ++ a := by
  have pos := List.length_pos_iff.mpr ne
  have yes : standard qs = some (writeAmount qs.length ++ [0] ++ a) := by
    simp [standard,pos,maxCount,done]
  simp only [pack,ite_eq_right ne,yes,Option.getD_some]
  exact ⟨trivial,standard_spec yes old,trivial⟩

theorem section_ok (enabled : Bool) (old : Option Tables)
    (run : Executes (ctx rule) r h a qs xs t) (small : xs.length ≤ 131072) :
    let new := optimize enabled r qs
    Executes (ctx rule) r h a new xs t ∧ new.length = qs.length ∧
    Section old new (tables old qs) (pack new) ∧ (pack new).length ≤ (pack qs).length ∧
    (new ≠ [] → standard new = some (pack new)) := by
  have maxCount : qs.length < 98048 := by have := count run;omega
  by_cases ne : qs = []
  · subst qs
    have opt : optimize enabled r [] = [] := by
      obtain ⟨_,alt,_,ok,_,same,_⟩ := rewrite_min run
      have length : alt.length = 0 := by simpa [withoutOffsets] using congrArg List.length same
      rw [List.length_eq_zero_iff.mp length] at ok
      cases enabled <;> simp [optimize,ok]
    rw [opt]
    exact ⟨run,rfl,.none (amount_spec (by decide : 0 < 98048)),Nat.le_refl _,by simp⟩
  · obtain ⟨alt,left,right,edit,valid,enc,base,_,le⟩ :=
      rewrite_wire (by decide : 131072 ≤ 2^29-4) rfl run ne
    obtain ⟨_,other,_,eq,_,same,_⟩ := rewrite_min run
    rw [edit] at eq
    cases eq
    have length : alt.length = qs.length := by
      simpa [withoutOffsets] using congrArg List.length same
    have nonempty : alt ≠ [] := List.length_pos_iff.mp (by rw [length];exact List.length_pos_iff.mpr ne)
    obtain ⟨py,sy,ey⟩ := positive old ne maxCount base
    cases enabled with
    | false =>
      simp only [optimize,Bool.false_eq_true,↓reduceIte,tables,ne]
      exact ⟨run,trivial,sy,Nat.le_refl _,fun _ => py⟩
    | true =>
      obtain ⟨px,sx,ex⟩ := positive old nonempty (by omega) enc
      simp only [optimize,↓reduceIte,edit,Option.getD_some,tables,ne]
      refine ⟨valid,length,sx,?_,fun _ => px⟩
      simp only [ex,ey,length,List.length_append]
      omega

end RCompress.Zstd.Group
