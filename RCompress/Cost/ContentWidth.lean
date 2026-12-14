import RCompress.Cost.ReferenceWidth
import RCompress.Formats.Container.Header

namespace RCompress.Container.Access
open Wire ByteGrammar

theorem extra_width {k : Kind} (ok : k.Valid) : k.extra.length ≤ 34 := by
  cases k with
  | data p f =>
    change f.Valid p at ok
    cases f with
    | mk hidden crc =>
      cases crc with
      | none => simp [Kind.extra,Flags.put]
      | some bytes =>
        have eq := (ok.2 bytes rfl).2
        simp [Kind.extra,Flags.put,eq]
  | repeated b => simp [Kind.extra]
  | _ => simp [Kind.extra]

theorem header_width {h : Header} {xs : Bytes} (ok : Header.parser.accepts h xs) :
    2 ≤ xs.length ∧ xs.length ≤ 590 := by
  refine ⟨(Header.valid ok).2.2,?_⟩
  obtain ⟨_,_,_,⟨_,rfl⟩,⟨_,_,_,code,sub,rfl⟩,rfl⟩ := ok
  obtain ⟨_,kind,rfl⟩ := bind_pure.mp sub
  obtain ⟨legal,_,rfl⟩ := Kind.valid kind
  have := extra_width legal
  have := codec_width code
  simp;omega

end RCompress.Container.Access
