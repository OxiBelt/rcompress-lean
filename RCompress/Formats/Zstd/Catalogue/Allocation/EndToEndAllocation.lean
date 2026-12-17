import RCompress.Formats.Zstd.Catalogue.RegistrySeries
import RCompress.Formats.Zstd.Catalogue.Allocation.NegotiatedFiles
import RCompress.Formats.Zstd.Catalogue.Allocation.AssignmentOracle

namespace RCompress.Zstd.Catalogue.Allocation
open Relabel

variable {c : Contract} {es ds : List Entry} {pool : List Nat} {k : Nat}
  {xs ys : Bytes}

theorem validMenu {fs : List Frame} {a : Store c} (left : provision c es = .ok a)
    (u : pool.Nodup) (room : es.length ≤ (usable fs (es.map Entry.slot) pool).length) :
    Menu (es.map Entry.slot) (usable fs (es.map Entry.slot) pool) := by
  refine ⟨((provisionable ..).mp ⟨_,left⟩).1,?_,by rwa [List.length_map]⟩
  rw [usable];split
  · exact u.sublist List.filter_sublist
  · exact u

def FeasibleFile (c : Contract) (es : List Entry) (pool : List Nat) (k : Nat) (xs : Bytes) :=
  c.scope = .localUse ∧ pool.Nodup ∧ FiniteIds pool ∧ xs ≠ [] ∧
    ∃ a fs, ∃ out : Bytes, provision c es = .ok a ∧ Series fs xs ∧
    Joined (FrameOutput a.settings) fs out ∧ out.length ≤ k ∧
    ∃ f, Legal fs (es.map Entry.slot) pool f

theorem existsIff :
    (∃ ds ys, bundle c es pool k xs = some (ds,ys)) ↔ FeasibleFile c es pool k xs := by
  constructor
  · rintro ⟨_,_,got⟩
    obtain ⟨scope,u,h,n,a,fs,out,b,left,wire,room,run,le,_,_⟩ := packageIff.mp got
    have menu := validMenu left u room
    exact ⟨scope,u,h,n,a,fs,out,left,wire,run,le,_,(allocation menu).1⟩
  · rintro ⟨scope,u,h,n,a,fs,out,left,wire,run,le,f,legal⟩
    have room : es.length ≤ (usable fs (es.map Entry.slot) pool).length := by
      have enough := Nat.le_of_not_gt (fun small => impossible small legal)
      simpa using enough
    have menu := validMenu left u room
    obtain ⟨b,ys,hit⟩ := possibleRoute scope left wire n run (allocation menu).1 h
    exact ⟨_,ys,packageIff.mpr ⟨scope,u,h,n,a,fs,out,b,left,wire,room,run,le,rfl,hit⟩⟩

theorem receiver (hit : bundle c es pool k xs = some (ds,ys)) :
    Valid c ds ∧
    (∀ (credit : Nat) (src dst : List Bytes), src.flatten = xs → dst.flatten = ys →
      decodeWith c es credit src = decodeWith c ds credit dst) ∧
    ∃ a fs, provision c es = .ok a ∧ Series fs xs ∧
      ∀ f, Legal fs (es.map Entry.slot) pool f → ∀ q zs,
        remap a es f xs = some (q,zs) → ys.length ≤ zs.length := by
  obtain ⟨scope,u,h,n,a,fs,out,b,left,wire,room,run,_,rfl,result⟩ := packageIff.mp hit
  have right := (remapIff.mp result).1
  refine ⟨(provisionable ..).mp ⟨_,right⟩,?_,a,fs,left,wire,?_⟩
  · intro credit src dst old new
    simp only [decodeWith,left,right,Except.toOption,Option.bind_eq_bind,Option.bind_some,
      Incremental.file_eq,old,new,exactResponse result]
  · intro f alt q zs other
    have menu := validMenu left u room
    exact (compareBytes wire (remapIff.mp result).2 (remapIff.mp other).2).mpr
      ((allocation menu).2 _ alt)

end RCompress.Zstd.Catalogue.Allocation
