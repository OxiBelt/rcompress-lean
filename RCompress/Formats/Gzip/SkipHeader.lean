import RCompress.Formats.Gzip.SkipFields

namespace RCompress.Gzip.Skip
open Wire

def core :=
  base.bind fun info =>
    (extra (info.flags.toNat.testBit 2) info.crc).bind fun a =>
      (text (info.flags.toNat.testBit 3) a).bind fun b =>
        text (info.flags.toNat.testBit 4) b

def stamped (h : Header) := fold (seed h.base) h.core

variable {xs rest : Bytes} {s : Stamp}

theorem core_ok : core.read xs = some (s,rest) ↔
    ∃ h : Header, h.Valid ∧ xs = h.core++rest ∧ s = stamped h := by
  simp only [core,Scanner.bind_iff,base_ok,extra_ok,text_ok]
  constructor
  · rintro ⟨_,_,⟨b,valid,rfl,rfl⟩,_,_,⟨v,extra,rfl,rfl⟩,_,_,⟨n,name,rfl,rfl⟩,c,comment,rfl,rfl⟩
    exact ⟨⟨b,v,n,c⟩,⟨valid,extra,name,comment⟩,by simp [init,Header.core,Base.flag],
      by simp [init,stamped,Header.core,append,Base.flag]⟩
  · rintro ⟨⟨b,v,n,c⟩,⟨valid,ex,nm,cm⟩,rfl,rfl⟩
    let r₃ := textBytes (b.flag 4) c ++ rest
    let r₂ := textBytes (b.flag 3) n ++ r₃
    let r₁ := extraBytes (b.flag 2) v ++ r₂
    refine ⟨init b,r₁,⟨b,valid,by simp [Header.core,r₁,r₂,r₃],rfl⟩,_,r₂,⟨v,ex,rfl,rfl⟩,
      _,r₃,⟨n,nm,rfl,rfl⟩,c,cm,rfl,?_⟩
    simp [init,stamped,Header.core,append,Base.flag]

def trailer : Stamp → Scanner (Scanner.Shelf 2) Unit
  | none => Scanner.stop (some ())
  | some sum => Scanner.expect 2 (little 2 ((sum ^^^ CRC.init).toNat % 65536))

theorem trailer_ok (h : Header) :
    (trailer (stamped h)).read xs = some ((),rest) ↔ xs = h.trailer++rest := by
  rw [Header.trailer,CRC.digest4_eq,stamped,compute,seed]
  split
  next yes =>
    dsimp only [Option.map,trailer,CRC.digest]
    exact Scanner.expect_iff (by simp)
  next => simp [trailer,Scanner.read_stop]

def scanner := core.bind trailer

theorem exact : scanner.read xs = some ((),rest) ↔
    ∃ h : Header, h.Valid ∧ xs = h.bytes++rest := by
  rw [scanner,Scanner.bind_iff]
  constructor
  · rintro ⟨s,tail,read,got⟩
    obtain ⟨h,ok,rfl,rfl⟩ := core_ok.mp read
    rw [trailer_ok] at got
    exact ⟨h,ok,by rw [got,Header.bytes,List.append_assoc]⟩
  · rintro ⟨h,valid,rfl⟩
    exact ⟨_,h.trailer++rest,core_ok.mpr ⟨h,valid,List.append_assoc ..,rfl⟩,
      (trailer_ok h).mpr rfl⟩

theorem same (xs : Bytes) :
    scanner.read xs = (readHeader xs).map (fun v => ((),v.2)) := by
  apply Option.ext
  rintro ⟨⟨⟩,r⟩
  rw [exact,Option.map_eq_some_iff]
  simp [read_iff]

end RCompress.Gzip.Skip
