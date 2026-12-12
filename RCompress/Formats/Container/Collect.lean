import RCompress.Formats.Container.Assembly
import RCompress.Formats.Container.Metadata

namespace RCompress.Container

structure Draft where
  start : Nat
  hidden : Bool
  reversed : List Bytes
  deriving BEq, Repr

def Draft.bytes (d : Draft) := d.reversed.reverse.flatten

def Draft.push (d : Draft) (xs : Bytes) := {d with reversed := xs :: d.reversed}

theorem Draft.push_bytes (d : Draft) (xs : Bytes) : (d.push xs).bytes = d.bytes ++ xs := by
  simp [bytes,push]

def Draft.finish (d : Draft) (c : Content) : Resource :=
  ⟨d.start,c.offset,d.hidden,(d.push c.plain).bytes⟩

def Content.whole (c : Content) (flags : Flags) : Resource :=
  ⟨c.offset,c.offset,flags.hidden,c.plain⟩

structure Note where
  offset : Nat
  kind : Kind
  fields : List MetaField
  deriving BEq, Repr

structure Collection where
  bank : Bank := {}
  active : Option Draft := none
  notes : List Note := []
  deriving BEq, Repr, Inhabited

namespace Collection

def remember (s : Collection) (c : Content) :=
  {s with bank.chunks := c :: s.bank.chunks}

def annotate (s : Collection) (c : Content) (fields : List MetaField) :=
  {s.remember c with notes := ⟨c.offset,c.header.kind,fields⟩::s.notes}

def beginPart (s : Collection) (c : Content) (f : Flags) :=
  {s.remember c with active := some ⟨c.offset,f.hidden,[c.plain]⟩}

def extend (s : Collection) (c : Content) (d : Draft) :=
  {s.remember c with active := some (d.push c.plain)}

def complete (s : Collection) (c : Content) (r : Resource) :=
  {s.remember c with active := none,bank.resources := r::s.bank.resources}

inductive Accepts (key : HashKey) (s : Collection) (c : Content) : Collection → Prop where
  | note {role fields} : c.header.kind.role = some role → Metadata.Word role fields c.plain →
      Accepts key s c (s.annotate c fields)
  | whole {flags} : c.header.kind = .data .whole flags → s.active = none →
      Matches key flags.checksum c.plain →
      Accepts key s c (s.complete c (c.whole flags))
  | first {flags} : c.header.kind = .data .first flags → s.active = none →
      Accepts key s c (s.beginPart c flags)
  | middle {flags d} : c.header.kind = .data .middle flags → s.active = some d →
      Accepts key s c (s.extend c d)
  | last {flags d} : c.header.kind = .data .last flags → s.active = some d →
      Matches key flags.checksum (d.bytes ++ c.plain) →
      Accepts key s c (s.complete c ⟨d.start,c.offset,d.hidden,d.bytes ++ c.plain⟩)

def add (key : HashKey) (s : Collection) (c : Content) : Option Collection := do
  match c.header.kind.role with
  | some role =>
    let fields ← Metadata.parse role c.plain
    return s.annotate c fields
  | none =>
    match c.header.kind,s.active with
    | .data .whole flags, none =>
      if matchesHash key flags.checksum c.plain then some (s.complete c (c.whole flags))
      else none
    | .data .first flags, none => some (s.beginPart c flags)
    | .data .middle _, some d => some (s.extend c d)
    | .data .last flags, some d =>
      let out := d.finish c
      if matchesHash key flags.checksum out.plain then some (s.complete c out)
      else none
    | _,_ => none

variable {key : HashKey} {s t : Collection} {c : Content}

theorem add_iff : add key s c = some t ↔ Accepts key s c t := by
  constructor
  · intro got
    rw [add] at got
    split at got
    next role eq =>
      obtain ⟨_,parsed,done⟩ := Option.bind_eq_some_iff.mp got
      cases done
      exact .note eq (Metadata.parse_iff.mp parsed)
    next =>
      split at got
      next flags kind idle =>
        split at got
        next test => cases got;exact .whole kind idle ((matches_iff ..).mp test)
        next => contradiction
      next flags kind idle => cases got;exact .first kind idle
      next flags d kind active => cases got;exact .middle kind active
      next flags d kind active =>
        simp only [Draft.finish,Draft.push_bytes] at got
        split at got
        next hash => cases got;exact .last kind active ((matches_iff ..).mp hash)
        next => contradiction
      next => contradiction
  · intro valid
    cases valid with
    | note role metaOk => simp [add,role,Metadata.parse_iff.mpr metaOk]
    | first kind idle => simp [add,kind,Kind.role,idle]
    | middle kind active => simp [add,kind,Kind.role,active]
    | whole kind idle accepted => simp [add,kind,Kind.role,idle,(matches_iff ..).mpr accepted]
    | last kind active accepted =>
      simp [add,kind,Kind.role,active,Draft.finish,Draft.push_bytes,(matches_iff ..).mpr accepted]

theorem Accepts.history (ok : Accepts key s c t) :
    t.bank.chunks = c::s.bank.chunks := by cases ok <;> rfl

theorem Accepts.new_resource (ok : Accepts key s c t) {r : Resource}
    (new : r ∈ t.bank.resources) (fresh : r ∉ s.bank.resources) :
    r.stop = c.offset ∧ ∃ part flags, c.header.kind = .data part flags ∧
      part.ends = true ∧ Matches key flags.checksum r.plain := by
  cases ok with
  | note | first | middle => exact False.elim (fresh new)
  | whole kind _ h | last kind _ h =>
    obtain rfl := (List.mem_cons.mp new).resolve_right fresh
    exact ⟨rfl,_,_,kind,rfl,h⟩

def volume (s : Collection) :=
  (s.bank.resources.map (fun r => r.plain.length)).sum +
    (s.active.map (fun d => d.bytes.length)).getD 0

def mass (cs : List Content) := (cs.map (fun c => c.plain.length)).sum

theorem Accepts.budget (ok : Accepts key s c t) : t.volume ≤ s.volume + c.plain.length := by
  cases ok with
  | note => exact Nat.le_add_right ..
  | first _ h =>
    simp [volume,beginPart,remember,h,Draft.bytes]
  | middle _ h =>
    simp [volume,extend,remember,h,Draft.push_bytes,Nat.add_assoc]
  | whole _ h =>
    simp [volume,complete,remember,h,Content.whole,Nat.add_comm]
  | last _ h =>
    simp [volume,complete,remember,h];omega

def ready (s : Collection) := s.active.isNone

def visible (s : Collection) :=
  (s.bank.resources.reverse.filter fun r => !r.hidden).map Resource.plain

end Collection
end RCompress.Container
