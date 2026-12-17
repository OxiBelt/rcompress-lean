import RCompress.Formats.Container.Profiles.ConvertedArchive
import RCompress.Formats.Container.PacketCredit

namespace RCompress.Container.Profiles
open RCompress.Container.Stream

variable {p : Policy} {s : Brotli.Standard} {a : Archive} {xs : Bytes}
  {before after : List Bytes} {cost top : Nat}

theorem capped (p : Policy) (s : Brotli.Standard) (k cap : Nat)
    (agree : after.flatten = convert before.flatten) :
    Extraction.decode (switched p) s k cap after = Extraction.decode p s k cap before := by
  rw [Extraction.decode,Extraction.decode,Extraction.driver,Extraction.driver,Sink.limited,
    Sink.limited,agree,switched]
  change ((Container.inspect (reverseProfile p.profile) (convert before.flatten)).bind _) = _
  rw [inspectFlip]
  cases Container.inspect p.profile before.flatten with
  | none => rfl
  | some f =>
    simp only [Option.map_some,Option.bind_some,Extraction.process,executeEq,
      (unchangedPositions f).1]
    rfl

theorem invoiceForward (bill : Extraction.Invoice p s xs a cost top) :
    Extraction.Invoice (switched p) s (convert xs) a cost top := by
  obtain ⟨⟨f,t,wire,run,done,rfl⟩,g,other,rfl⟩ := bill
  exact ⟨⟨change f,t,structureIff.mpr wire,runIff.mpr run,done,rfl⟩,
    change g,structureIff.mpr other,rfl⟩

theorem invoiceIff :
    Extraction.Invoice (switched p) s (convert xs) a cost top ↔
    Extraction.Invoice p s xs a cost top := by
  exact ⟨fun ok => by simpa only [undo,twice] using invoiceForward ok,invoiceForward⟩

end RCompress.Container.Profiles
