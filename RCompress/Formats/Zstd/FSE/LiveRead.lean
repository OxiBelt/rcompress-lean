import RCompress.Formats.Zstd.FSE.LiveBuild
import RCompress.Formats.Zstd.FSE.LiveExact

namespace RCompress.Zstd.FSE.Compact

def readTable := applyTable fused

theorem stages (logMax slots : Nat) (xs : Bytes) :
    readTable logMax slots xs = parse logMax slots xs := by
  simp only [readTable,parse,applyTable,Option.bind_eq_bind]
  cases Wire.readLow 4 (Wire.unpack xs) with
  | none => rfl
  | some pair =>
    obtain ⟨i,r⟩ := pair
    dsimp only [Option.bind_some];split
    next log =>
      cases hit : scan (2^(i+5)) 0 [] slots r with
      | none => rfl
      | some pair =>
        obtain ⟨es,rest⟩ := pair
        obtain ⟨ps,_,_,ok,_,rfl⟩ := sound hit
        dsimp only [Option.bind_some,List.reverse_nil,List.nil_append]
        split
        next positive =>
          have multiple : FSE.multiple ps := by rwa [activeCount] at positive
          rw [fusedBuild (by omega) ok.fits multiple,builds (by omega) ok.fits]
        next => rfl
    next => rfl

theorem equal (logMax slots : Nat) (xs : Bytes) :
    readTable logMax slots xs = (readDescription logMax slots xs).map
      (fun (d,r) => (build d.log d.weights,r)) :=
  (stages ..).trans (parse_eq ..)

theorem exact {logMax slots : Nat} {xs tail : Bytes} {t : Table} :
    readTable logMax slots xs = some (t,tail) ↔
      ∃ d front, DescriptionSpec logMax slots d front ∧ xs = front++tail ∧
      t = build d.log d.weights := by
  rw [equal,Option.map_eq_some_iff]
  constructor
  · rintro ⟨⟨d,r⟩,hit,e⟩
    cases e
    obtain ⟨_,form,eq⟩ := description_iff.mp hit
    exact ⟨d,_,form,eq,rfl⟩
  · rintro ⟨d,_,ok,rfl,rfl⟩
    exact ⟨_,ok.read tail,rfl⟩

end RCompress.Zstd.FSE.Compact
