import RCompress.Formats.Brotli.Reference.ContextCharge
import RCompress.Formats.Brotli.Reference.EarliestFloor

namespace RCompress.Brotli.Singleton
open Wire Encode

namespace Boundary
open Shared Shared.Routing

namespace Context

variable {file : Shared.File} {large : Bool} {s : Standard}
  {n id : Nat} {out word : Bytes}

/-- Local and LZ copies are unaffected. For a static copy the context
    must be the one for which we specialized the dictionary. -/
theorem execution (s : Standard) (ok : file.Valid large) (e : Environment)
    (h : History) (v : Reference) (active : v.context < 64) (k : Nat) :
    copy {e with sources := (trim file v.context).compile s} h v k =
    copy {e with sources := file.compile s} h v k := by
  have eq : ((trim file v.context).compile s).lz = (file.compile s).lz := rfl
  simp only [copy,eq,agree s ok active]

theorem hit (ok : file.Valid large) :
    SourceHit s large (trim file 0) n id out ↔ SourceHit s large file n id out := by
  have eq := agree s ok (by decide : 0 < 64) 0
  constructor
  · rintro ⟨_,lo,hi,ds,order,got⟩
    exact ⟨ok,lo,hi,ds,eq.symm.trans order,got⟩
  · rintro ⟨_,lo,hi,ds,order,got⟩
    exact ⟨legal ok 0,lo,hi,ds,eq.trans order,got⟩

theorem spelling (ok : file.Valid large) :
    Spelling s large (trim file 0) n id out word ↔ Spelling s large file n id out word := by
  rw [Spelling,Spelling,hit ok]
  rfl

theorem beyond (ok : file.Valid large) :
    Beyond s large (trim file 0) n id out ↔ Beyond s large file n id out :=
  ⟨fun h => ⟨(hit ok).mp h.toSourceHit,h.far⟩,fun h => ⟨(hit ok).mpr h.toSourceHit,h.far⟩⟩

theorem required (ok : file.Valid large) :
    Required s large (trim file 0) n id out ↔ Required s large file n id out :=
  ⟨fun h => ⟨(beyond ok).mp h.toBeyond,fun j hj => h.unique j ((hit ok).mpr hj)⟩,
    fun h => ⟨(beyond ok).mpr h.toBeyond,fun j hj => h.unique j ((hit ok).mp hj)⟩⟩

end Context

end Boundary

end RCompress.Brotli.Singleton
