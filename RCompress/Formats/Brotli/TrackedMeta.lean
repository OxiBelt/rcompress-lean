import RCompress.Core.JoinPadding
import RCompress.Formats.Brotli.AddressCoding
import RCompress.Formats.Brotli.Stream

namespace RCompress.Brotli.Resize
open Wire FirstPad

def alignedKind : Kind → Option Nat
  | .raw _ | .metadata _ => some 0
  | _ => none

inductive Content (e : Environment) (pos : Nat) (h : History) :
    Kind → History → Bits → List Site → Prop where
  | empty : Content e pos h .done h [] []
  | skip {n raw bits} : (alignedLiteral pos n).accepts raw bits →
      Content e pos h (.metadata n) h bits []
  | literals {n raw bits} : (alignedLiteral pos n).accepts raw bits →
      Content e pos h (.raw n) (h.put raw) bits []
  | commands {n result bits ss} : CompressedTrace e h n result bits ss →
      Content e pos h (.coded n) result bits ss

inductive Piece (e : Environment) (pos : Nat) (h : History) :
    Bool → History → Bits → List Site → Option Nat → Prop where
  | block {tag pre next data ss} : header.accepts tag pre →
    Content e (pos+pre.length) h tag.kind next data ss →
    Piece e pos h tag.last next (pre++data) ss (shift pre.length (alignedKind tag.kind))

variable {e : Environment} {p w : Nat} {h out : History} {body : Bits}
  {ss : List Site} {kind : Kind} {endBit : Bool} {mark : Option Nat}

theorem Content.erase (seen : Content e p h kind out body ss) :
    Payload e p h kind out body := by
  cases seen with
  | empty => exact .empty
  | skip ok => exact .skip ok
  | literals ok => exact .literals ok
  | commands ok => exact .commands ok.erase

theorem Content.fit (seen : Content e p h kind out body ss) :
    Fits p body (alignedKind kind) := by
  cases seen with
  | empty | commands => trivial
  | @skip n raw bits ok | @literals n raw bits ok =>
    exact ⟨[],unpack raw,rfl,ok.2⟩

theorem Content.move (seen : Content e p h kind out body ss)
    (stable : Stable e.sources.lz.size e.window w ss) (q : Nat) :
    Content (resize e w) q h kind out (adjust p q (alignedKind kind) body) ss := by
  have fix {n raw bits} (ok : (alignedLiteral p n).accepts raw bits) :
      (alignedLiteral q n).accepts raw (adjust p q (some 0) bits) := by
    refine ⟨ok.1,?_⟩
    rw [ok.2]
    exact earlier p q [] (unpack raw)
  cases seen with
  | empty => exact .empty
  | skip ok => exact .skip (fix ok)
  | literals ok => exact .literals (fix ok)
  | commands ok => exact .commands (ok.transfer stable)

theorem Piece.erase (seen : Piece e p h endBit out body ss mark) :
    MetaBlock e p h endBit out body := by
  cases seen with
  | block tag content => exact .block tag content.erase

theorem Piece.fit (seen : Piece e p h endBit out body ss mark) : Fits p body mark := by
  cases seen with
  | block tag content => exact prepend _ content.fit

theorem Piece.move (seen : Piece e p h endBit out body ss mark)
    (stable : Stable e.sources.lz.size e.window w ss) (q : Nat) :
    MetaBlock (resize e w) q h endBit out (adjust p q mark body) := by
  cases seen with
  | block tag content =>
    rw [behind]
    exact .block tag (content.move stable _).erase

end RCompress.Brotli.Resize
