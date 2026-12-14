import RCompress.Formats.Brotli.BodyBridge
import RCompress.Formats.Brotli.Stream

namespace RCompress.Brotli.Bridge
open Wire Resize

/-- Separate phase-sensitive literal bytes, the coding-header edit
    and the immutable command suffix. The raw header is retained. -/
inductive Section where
  | empty
  | aligned (data : Bytes)
  | coded (p : Transfer) (commands : Bits)

structure Row where
  tag : Bits
  data : Section

def Section.bits (b : Bool) (pos : Nat) : Section → Bits
  | .empty => []
  | .aligned xs => List.replicate (padding pos) false ++ unpack xs
  | .coded p cmd => p.wire b ++ cmd

def Row.bits (b : Bool) (pos : Nat) (r : Row) :=
  r.tag ++ r.data.bits b (pos+r.tag.length)

inductive Accepts (e : Environment) (h : History) :
    Kind → History → Section → List Site → Prop where
  | empty : Accepts e h .done h .empty []
  | skip {n} {xs : Bytes} : xs.length = n → Accepts e h (.metadata n) h (.aligned xs) []
  | raw {n} {xs : Bytes} : xs.length = n → Accepts e h (.raw n) (h.put xs) (.aligned xs) []
  | coded {n p out cmd ss} : Readable p e.large →
      Traced e (p.coder e.large) p.base.categories h n out cmd ss →
      Accepts e h (.coded n) out (.coded p cmd) ss

inductive Block (e : Environment) (h : History) :
    Bool → History → Row → List Site → Prop where
  | part {head a next sec ss} : header.accepts head a → Accepts e h head.kind next sec ss →
      Block e h head.last next ⟨a,sec⟩ ss

variable {e : Environment} {h out : History} {k : Kind} {sec : Section} {ss : List Site}
  {row : Row} {last : Bool} {w : Nat} {bs : Bits}

theorem Accepts.erase (ok : Accepts e h k out sec ss) (pos : Nat) :
    Payload e pos h k out (sec.bits e.large pos) := by
  cases ok with
  | empty => exact .empty
  | skip size => exact .skip ⟨size,rfl⟩
  | raw size => exact .literals ⟨size,rfl⟩
  | coded read tr => exact .commands ⟨_,_,_,_,(checked read).2.1,tr.erase,rfl⟩

theorem Accepts.move (ok : Accepts e h k out sec ss)
    (same : Stable e.sources.lz.size e.window w ss) (b : Bool) :
    Accepts (reframe e w b) h k out sec ss := by
  cases ok with
  | empty => exact .empty
  | skip size => exact .skip size
  | raw size => exact .raw size
  | coded read tr => exact .coded (read_both read b) (trace_move (checked read).1 tr same b)

theorem Block.erase (ok : Block e h last out row ss) (pos : Nat) :
    MetaBlock e pos h last out (row.bits e.large pos) := by
  cases ok with | part pre data => exact .block pre (data.erase _)

theorem Block.move (ok : Block e h last out row ss)
    (same : Stable e.sources.lz.size e.window w ss) (b : Bool) :
    Block (reframe e w b) h last out row ss := by
  cases ok with | part pre data => exact .part pre (data.move same b)

theorem Block.bounded (ok : Block e h last out row ss) : bound ss ≤ out.bytes.size := by
  cases ok with
  | @part head _ _ _ _ _ data =>
    generalize head.kind = kind at data
    cases data with
    | empty | skip | raw => exact Nat.zero_le _
    | coded _ tr => exact tr.bounded

/-- Original wire relation narrowed *only* by immutable support.
    The definition contains no target spelling or transducer. -/
def Compatible (e : Environment) (pos : Nat) (h : History) :
    Kind → History → Bits → Prop
  | .coded n, out, xs => ∃ s c a b, (coding e.large).accepts (s,c) a ∧
      FitsOrdinary c ∧ Body e c s h n out b ∧ xs = a ++ b
  | kind, out, xs => Payload e pos h kind out xs

variable {pos : Nat}

theorem ordinary (read : Payload e pos h k out bs) (mode : e.large = false) :
    Compatible e pos h k out bs := by
  cases k with
  | coded n =>
    cases read with
    | commands yes =>
      obtain ⟨s,c,a,b,pre,body,eq⟩ := yes
      have small := pre
      rw [mode] at small
      exact ⟨_,_,_,_,pre,ordinary_fit small,body,eq⟩
  | _ => exact read

theorem compatible_iff :
    Compatible e pos h k out bs ↔ ∃ sec ss, Accepts e h k out sec ss ∧ bs = sec.bits e.large pos := by
  constructor
  · intro ok
    cases k with
    | coded n =>
      obtain ⟨s,c,_,_,head,small,run,rfl⟩ := ok
      obtain ⟨p,read,rfl,eq⟩ := load_control head small
      rw [Transfer.state] at eq
      cases eq
      obtain ⟨_,tr⟩ := add_sites run
      exact ⟨_,_,.coded read tr,rfl⟩
    | done =>
      change Payload e pos h .done out bs at ok
      cases ok;exact ⟨_,_,.empty,rfl⟩
    | raw n =>
      change Payload e pos h (.raw n) out bs at ok
      cases ok with | literals data => exact ⟨_,_,.raw data.1,data.2⟩
    | metadata n =>
      change Payload e pos h (.metadata n) out bs at ok
      cases ok with | skip data => exact ⟨_,_,.skip data.1,data.2⟩
  · rintro ⟨sec,_,yes,rfl⟩
    cases yes with
    | empty => exact Payload.empty
    | skip size => exact Payload.skip ⟨size,rfl⟩
    | raw size => exact Payload.literals ⟨size,rfl⟩
    | coded ok tr =>
      obtain ⟨_,pre,small⟩ := checked ok
      exact ⟨_,_,_,_,pre,small,tr.erase,rfl⟩

end RCompress.Brotli.Bridge
