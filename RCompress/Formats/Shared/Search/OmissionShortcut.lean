import RCompress.Formats.Shared.Search.DualSearch
import RCompress.Formats.Shared.Search.UniqueCoreLength

namespace RCompress.Shared.Search
open Brotli Brotli.Scalars

namespace Length

/-- If every word vanishes, the first usable base slot is index
    zero for every rank. The preparation reads no word contents. -/
def collapsed (size : Nat) (rows : List Row) :=
  if size = 0 then none else reduce rows (fun r => some (size*r.2))

theorem collapseSpec {b : Bank} {n : Nat} (ok : b.Uniform n)
    {f : Family} (empty : f.extent n = 0) (rs : List Row) :
    Minimum (collapsed b.size rs) (Produces b f rs []) := by
  have vanishes (i : Nat) (lt : i < b.size) (p : Parameter) :
      (f.op p).run (b.word i) = [] :=
    List.length_eq_zero_iff.mp (by rw [Family.effectLength,ok i lt,empty])
  intro k
  rw [collapsed]
  by_cases z : b.size = 0
  · simp [z,Produces]
  rw [ite_eq_right z,reduce_iff]
  constructor
  · rintro ⟨⟨p,r⟩,mem,small⟩
    have pos : 0 < b.size := by omega
    refine ⟨_,⟨0,pos,p,r,mem,vanishes _ pos p,rfl⟩,?_⟩
    rw [Bank.id,Nat.zero_add]
    exact yes.mp small
  · rintro ⟨id,⟨i,_,p,r,mem,_,rfl⟩,le⟩
    exact ⟨(p,r),mem,yes.mpr (Nat.le_trans (Nat.le_add_left ..) le)⟩

theorem collapseEqual {b : Bank} {n : Nat} (ok : b.Uniform n) {j : Job}
    (empty : j.shape.family.extent n = 0) (side : Side) :
    collapsed b.size j.rows = (arrange side b j).run [] :=
  (collapseSpec ok empty j.rows).same (arrangeSpec side b j [])

theorem pureAffixes {b : Bank} {n : Nat} (ok : b.Uniform n) {j : Job}
    (empty : j.shape.family.extent n = 0) (out : Bytes) :
    Minimum (if out = j.shape.lead ++ j.shape.trail then collapsed b.size j.rows else none)
      (j.accepts b out) := by
  have expansion (i : Nat) (lo : i < b.size) (p : Parameter) :
      (j.shape.atParam p).run (b.word i) = j.shape.lead ++ j.shape.trail := by
    have vanish : (j.shape.family.op p).run (b.word i) = [] :=
      List.length_eq_zero_iff.mp (by rw [Family.effectLength,ok i lo,empty])
    simp [Class.atParam,Transform.run,vanish]
  intro k
  split
  next hit =>
    rw [collapseSpec ok empty j.rows k]
    constructor
    · rintro ⟨id,⟨i,lo,p,r,row,_,eq⟩,le⟩
      exact ⟨_,⟨i,lo,p,r,row,(expansion i lo p).trans hit.symm,eq⟩,le⟩
    · rintro ⟨id,⟨i,lo,p,r,row,_,eq⟩,le⟩
      exact ⟨_,⟨i,lo,p,r,row,List.length_eq_zero_iff.mp
        (by rw [Family.effectLength,ok i lo,empty]),eq⟩,le⟩
  next miss =>
    refine iff_of_false no ?_
    rintro ⟨_,⟨i,lo,p,_,_,produces,_⟩,_⟩
    exact miss (produces.symm.trans (expansion i lo p))

end Length

end RCompress.Shared.Search
