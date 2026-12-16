import RCompress.Formats.Brotli.Reference.SharpContext

namespace RCompress.Brotli.Singleton
open Wire Encode

namespace Boundary
open Shared Shared.Routing

namespace Example

open Boundary.Context

def frontID := fullCapacity-1
def ordinaryWire : Bytes := [66,0,0,59,4,64,8,18,160,3,224,7]

theorem changeOrder (s : Standard) :
    ((mapped true).compile s).order 1 =
      some (dict true :: List.replicate 63 (dict false)) := by
  have e : (mapped true).tables.dictionaries s =
      List.replicate 63 (dict false) ++ [dict true] := order true s
  rw [Shared.File.compile,Sources.order]
  simp only [e]
  rfl

theorem frontHit (s : Standard) (large : Bool) :
    SourceHit s large (trim (mapped true) 1) 4 frontID wanted := by
  refine ⟨Context.legal (mappedValid true large) 1,by decide,by decide,dict true :: List.replicate 63 (dict false),?_,.first
    (Dictionary.get_iff.mp (terminal true))⟩
  rw [agree s (mappedValid true large) (by decide),changeOrder]

theorem frontWire :
    address (trim (mapped true) 1) frontID = 10453081 ∧
      encode (trim (mapped true) 1) 4 frontID wanted.length = ordinaryWire := by
  have dist : address (trim (mapped true) 1) frontID = 10453081 := by
    rw [address,show (trim (mapped true) 1).lz.length = 2097241 from lz true]
    rfl
  rw [encode,dist]
  decide +kernel

theorem frontDecode (s : Standard) (large : Bool) :
    Shared.decompress s large (trim (mapped true) 1).put 3 ordinaryWire = some wanted := by
  rw [← frontWire.2]
  exact roundtrip (frontHit s large) (by decide) (by decide)

def probe (sources : Sources) (ctx : Nat) :=
  (sources.order ctx).bind (fun ds => lookup 4 ds frontID)

theorem separates (s : Standard) :
    probe ((mapped true).compile s) 0 = some special ∧
    probe ((mapped true).compile s) 1 = some wanted := by
  have e : ((mapped true).compile s).order 0 = some (repeated true 63) := by
    rw [← agree s (mappedValid true false) (by decide) 0,mappedZero,start]
  constructor
  · rw [probe,e,Option.bind_some,lookup_iff]
    exact Static.first (Dictionary.get_iff.mp (terminal false))
  · rw [probe,changeOrder,Option.bind_some,lookup_iff]
    exact Static.first (Dictionary.get_iff.mp (terminal true))

theorem impossible (s : Standard) (src : Sources) (free : src.contexts = none) :
    ¬ ∀ ctx < 64, probe src ctx = probe ((mapped true).compile s) ctx := by
  intro h
  have a := (h 0 (by decide)).trans (separates s).1
  have b := (h 1 (by decide)).trans (separates s).2
  have same : probe src 0 = probe src 1 := by simp [probe,Sources.order,free]
  have bad := a.symm.trans (same.trans b)
  contradiction

end Example

end Boundary

end RCompress.Brotli.Singleton
