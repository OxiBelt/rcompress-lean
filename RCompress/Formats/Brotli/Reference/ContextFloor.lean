import RCompress.Formats.Brotli.Reference.OneContext

namespace RCompress.Brotli.Singleton
open Wire Encode

namespace Boundary
open Shared Shared.Routing

namespace Context

variable {s : Standard} {file : Shared.File} {large : Bool}
  {n id : Nat} {out raw : Bytes}

theorem reachPrice (h : Beyond s large file n id out)
    (wire : Shared.File.WireWord large file raw) :
    firstSize + surcharge file.tables.map ≤ raw.length := by
  obtain ⟨_,w,p⟩ := remove wire 0
  rw [p]
  exact Nat.add_le_add_right (fileMinimum ((beyond h.valid).mpr h) w) _

theorem exactReach (h : Beyond s large file n id out)
    (wire : Shared.File.WireWord large file raw)
    (eq : raw.length = firstSize + surcharge file.tables.map) :
    file.lz.length = 2097241 ∧ wordCost file.tables = 131100 ∧
    recipeCost file.tables = 769 ∧ bindingCost file.tables = 130+surcharge file.tables.map ∧
      id = 534773759 := by
  obtain ⟨_,w,p⟩ := remove wire 0
  obtain ⟨a,b,c,d,e⟩ := priceAtFloor ((beyond h.valid).mpr h) w
    (Nat.add_right_cancel (p.symm.trans eq))
  exact ⟨a,b,c,by rw [bill h.valid 0,d],e⟩

theorem forcedPrice (h : Required s large file n id out)
    (wire : Shared.File.WireWord large file raw) :
    exclusiveSize + surcharge file.tables.map ≤ raw.length := by
  obtain ⟨_,w,p⟩ := remove wire 0
  rw [p]
  exact Nat.add_le_add_right (minimumRequired ((required h.valid).mpr h) w) _

theorem cheaper (h : Beyond s large file n id out)
    (wire : Shared.File.WireWord large file raw)
    (small : raw.length < exclusiveSize + surcharge file.tables.map)
    (pos : 0 < out.length) :
    ∃ j < id, Spelling s large file n j out (encode file n j out.length) ∧
      (choose (address file j)).window.large = false ∧
      (encode file n j out.length).length ≤ 13 := by
  obtain ⟨_,w,p⟩ := remove wire 0
  obtain ⟨j,lt,word,old,len⟩ := aliasWord ((beyond h.valid).mpr h) w (by omega) pos
  exact ⟨j,lt,(spelling h.valid).mp word,old,len⟩

end Context

end Boundary

end RCompress.Brotli.Singleton
