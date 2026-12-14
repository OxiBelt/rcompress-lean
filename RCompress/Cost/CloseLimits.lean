import RCompress.Formats.Deflate.CloseResult

namespace RCompress.Deflate.Allocate
open Collect

variable {level k cap limit : Nat} {bs x : Bytes} {fs : List Entry} {f : Entry}
    {es : List Segment} {r : Result}

theorem available (c : 0 < cap) (level : Nat) (hit : file k bs = some fs)
    (quota : mandatory (offers cap fs.dropLast) ≤ limit) :
    ∃ r, convert level k cap limit bs = some r := by
  obtain ⟨live,x,ok,_⟩ := file_iff.mp hit
  have valid : Inputs fs.dropLast := by
    have parts : Series (fs.dropLast++[fs.getLast (ok.nonempty live)]) x bs :=
      by rw [List.dropLast_concat_getLast];exact ok
    exact init parts
  obtain ⟨es,_,cert⟩ := realizes c valid (limit-mandatory (offers cap fs.dropLast))
  have last := List.dropLast_concat_getLast (ok.nonempty live)
  exact (complete c level).mpr ⟨_,_,_,_,by rw [last];exact hit,cert.valid,by rw [cert.used];omega⟩

theorem saving (ok : convert level k cap limit bs = some r) :
    ∃ fs f, file k bs = some (fs++[f]) ∧
      r.bundle.gzipBytes.length + 7*fs.length ≤ bs.length ∧
      r.bundle.zlibBytes.length + 7*fs.length+12 ≤ bs.length ∧
      (mandatory (offers cap fs)+Marginal.above 0 (costs (offers cap fs)) ≤ limit →
        r.bundle.gzipBytes.length + 13*fs.length ≤ bs.length ∧
        r.bundle.zlibBytes.length + 13*fs.length+12 ≤ bs.length) := by
  obtain ⟨xs,source,done⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨front,f,es,rfl,hit,rfl⟩ := layout.mp done
  obtain ⟨_,x,valid,_⟩ := file_iff.mp source
  obtain ⟨_,proof,_⟩ := accepted source hit level
  have enough := valid.cost
  have pos := lengths (init valid) hit
  have price : bytes (front++[f]) = bytes front + f.raw.length := by simp [bytes]
  rw [price,List.length_append,List.length_singleton] at enough
  refine ⟨front,f,source,?_⟩
  dsimp only
  rw [proof.sizeG,proof.sizeZ]
  simp only [wrap,List.length_append]
  exact ⟨by omega,by omega,fun cap => by have := pos.2 cap;omega⟩

end RCompress.Deflate.Allocate
