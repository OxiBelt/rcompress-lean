import RCompress.Formats.Container.Rolling.RollingArchive

import RCompress.Formats.Container.PacketCredit

namespace RCompress.Container.Rolling
open RCompress.Brotli RCompress.Brotli.Growth
open RCompress.LZ.Reservation.Scheduled RCompress.Wire
open Container.Stream

/-- Consume framing packets as supplied and retain the union of the
    active channel's committed debt and history. -/
def decode (strategy : Strategy) (p : Policy) (s : Standard) (k cap : Nat)
    (parts : List Bytes) :=
  ((reader strategy p s k).checked p.profile).packets cap parts

def archive (strategy : Strategy) (p : Policy) (s : Standard) (k : Nat)
    (parts : List Bytes) := (Rolling.decode strategy p s k full parts).map Prod.fst

theorem same (strategy : Strategy) (p : Policy) (s : Standard) (k cap : Nat)
    (parts : List Bytes) :
    Rolling.decode strategy p s k cap parts = Extraction.decode p s k cap parts := by
  rw [Rolling.decode,Extraction.decode,Extraction.driver,Sink.limited,Sink.limited]
  simp only [Rolling.process]

variable {p : Policy} {s : Standard} {k cap j : Nat} {a : Archive} {parts : List Bytes}

theorem exact (strategy : Strategy) :
    Rolling.archive strategy p s k parts = some a ↔ Represents p s k parts.flatten a := by
  rw [Rolling.archive,same,← Extraction.prescribed,Extraction.archive]

theorem price (strategy : Strategy) :
    Rolling.decode strategy p s k cap parts = some (a,j) ↔
      ∃ total peak, Extraction.Invoice p s parts.flatten a total peak ∧
        total+j = k ∧ peak ≤ cap := by
  rw [same,Extraction.price]

theorem independent (x y : Strategy) {next : List Bytes} (eq : parts.flatten = next.flatten) :
    Rolling.decode x p s k cap parts = Rolling.decode y p s k cap next := by
  rw [same,same];exact Extraction.resegment eq

theorem safe {strategy : Strategy} (hit : Rolling.decode strategy p s k cap parts = some (a,j)) :
    Represents p s k parts.flatten a ∧ a.volume ≤ k ∧ a.visible.flatten.length ≤ k := by
  rw [same] at hit
  exact Extraction.limit_safe hit

end RCompress.Container.Rolling
