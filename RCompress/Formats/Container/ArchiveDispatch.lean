import RCompress.Formats.Container.PayloadDispatch
import RCompress.Formats.Container.PacketRetention
import RCompress.Formats.Container.TileSeparation

namespace RCompress.Container.Stream.Route

/-- Layout control excluding the row queue. It can stay live while rows are released. -/
inductive Control where
  | compact (k : ProfileOrder.Code false)
  | extended (k : ProfileOrder.Code true) (tail : Tail)
  deriving BEq, Repr

def detach : LayoutState → Control
  | .compact k => .compact k
  | .extended k t _ => .extended k t

def attach : Control → Debt → LayoutState
  | .compact k,_ => .compact k
  | .extended k t,d => .extended k t d

theorem inverse (z : LayoutState) : attach (detach z) z.pending = z := by cases z <;> rfl

def directoryChunk (i n : Nat) (field : Bytes) (d : Directory) : Located :=
  ⟨i,⟨field,n,.directory d⟩⟩

def marker : Directory := ⟨0,[]⟩

def keep (z : LayoutState) := if z.dead then none else some z

def updated (p : Profile) (a : Control) (q : Debt) : LayoutState :=
  match a with
  | .compact x => .compact (ProfileOrder.next false x .other)
  | .extended x t =>
    .extended (ProfileOrder.next true x .other) (Tail.step p t (directoryChunk 0 0 [] marker)) q

theorem marked (p : Profile) (z : LayoutState) (i n : Nat) (field : Bytes) (d : Directory) :
    LayoutState.step p z (directoryChunk i n field d) =
      updated p (detach z) (z.pending.announce i d) := by
  cases z with
  | compact => rfl
  | extended k tail q =>
    cases tail with
    | mk foot echo => cases foot <;> rfl

theorem directory_eq (p : Profile) (z : LayoutState) (i n : Nat) (field : Bytes)
    (d : Directory) :
    (Match.alive (z.pending.announce i d)).bind (fun debt => keep (updated p (detach z) debt)) =
      LayoutState.attempt p z (directoryChunk i n field d) := by
  change _ = keep (LayoutState.step p z _)
  rw [marked]
  cases z with
  | compact x => rfl
  | extended x t q =>
    cases h : (LayoutState.pending (.extended x t q)).announce i d with
    | mismatch =>
      simp [keep,updated,detach,Match.alive,LayoutState.dead,LayoutState.failed]
    | due | prior => rfl

end RCompress.Container.Stream.Route

namespace RCompress.Container.Stream.Route
open Wire

abbrev MachineState := LayoutState × Extraction.State

def commit (p : Policy) (s : Brotli.Standard) (k i n : Nat) (field : Bytes)
    (z : Control) (m : Extraction.State) : Action → Option MachineState
  | .plain q v => (Extraction.driver p s k).push (attach z q,m) ⟨i,⟨field,n,v⟩⟩
  | .directory q => do
    let layout ← keep (updated p.profile z q)
    let next ← transition p s m.1 m.2 i (.directory marker)
    return (layout,next)

theorem effect (p : Policy) (s : Brotli.Standard) (k i n : Nat) (field : Bytes)
    (z : LayoutState) (m : Extraction.State) (v : Piece) :
    (applyTo z.pending i v).bind (commit p s k i n field (detach z) m) =
      (Extraction.driver p s k).push (z,m) ⟨i,⟨field,n,v⟩⟩ := by
  cases v with
  | padding | footer | content =>
    rw [applyTo,Option.bind_some,commit,inverse]
  | directory d =>
    let done := fun t : LayoutState => (transition p s m.1 m.2 i (.directory marker)).bind
      (fun next => some (t,next))
    have old : (Extraction.driver p s k).push (z,m) ⟨i,⟨field,n,.directory d⟩⟩ =
        (LayoutState.attempt p.profile z (directoryChunk i n field d)).bind done := rfl
    rw [old,← directory_eq,Option.bind_assoc,applyTo]
    cases Match.alive (z.pending.announce i d) <;> rfl

def applyBody (p : Policy) (s : Brotli.Standard) (k i n : Nat) (field : Bytes)
    (z : MachineState) (raw : Bytes) : Option MachineState :=
  (reader.finish (.initial i z.1.pending) raw).bind (commit p s k i n field (detach z.1) z.2)

theorem fusion (p : Policy) (s : Brotli.Standard) (k i n : Nat) (field : Bytes)
    (z : MachineState) (raw : Bytes) :
    applyBody p s k i n field z raw =
      (Piece.parse raw).bind (fun v =>
        (Extraction.driver p s k).push z ⟨i,⟨field,n,v⟩⟩) := by
  rw [applyBody,same,Option.bind_assoc]
  cases Piece.parse raw with
  | none => rfl
  | some v => exact effect p s k i n field z.1 z.2 v

end RCompress.Container.Stream.Route

namespace RCompress.Container.Stream.Route
open Wire
open Wire.Varint.Stream (Result)

abbrev Position := Cursor MachineState
abbrev Phase := Scanner.Both Reg Result (Segment.Pending Body)

def deliver (p : Policy) (s : Brotli.Standard) (k : Nat) (z : Position) (len : Result)
    (a : Action) : Option Position :=
  (commit p s k z.1 len.1 len.2 (detach z.2.1) z.2.2 a).map
    (fun state => (z.1+(len.2.length+len.1),state))

def segment (p : Policy) (s : Brotli.Standard) (k cap : Nat) (z : Position) (len : Result) :
    Scanner (Segment.Pending Body) Position :=
  if len.1 ≤ cap then
    (Segment.scanner reader (.initial z.1 z.2.1.pending) len.1).filterMap (deliver p s k z len)
  else Scanner.stop none

def scan (p : Policy) (s : Brotli.Standard) (k cap : Nat) (z : Position) :
    Scanner Phase Position :=
  Varint.Stream.Word.scanner.bind (segment p s k cap z)

def accept (p : Policy) (s : Brotli.Standard) (k cap : Nat) (z : Position) (ch : Chunk) :=
  if ch.payloadSize ≤ cap then advance (Extraction.driver p s k).push z ch else none

variable {p : Policy} {s : Brotli.Standard} {k cap : Nat} {z out : Position}
    {len : Result} {xs tail : Bytes}

theorem delivered (p : Policy) (s : Brotli.Standard) (k : Nat)
    (z : Position) (len : Result) (v : Piece) :
    (applyTo z.2.1.pending z.1 v).bind (deliver p s k z len) =
      advance (Extraction.driver p s k).push z ⟨len.2,len.1,v⟩ := by
  have h := effect p s k z.1 len.1 len.2 z.2.1 z.2.2 v
  unfold advance
  rw [← h]
  cases applyTo z.2.1.pending z.1 v <;> rfl

theorem segment_iff :
    (segment p s k cap z len).read xs = some (out,tail) ↔
      ∃ raw v, xs = raw++tail ∧ List.length raw = len.1 ∧ Piece.Word v raw ∧
        accept p s k cap z ⟨len.2,len.1,v⟩ = some out := by
  unfold segment
  split
  next fits =>
    rw [Scanner.filter_iff]
    constructor
    · rintro ⟨a,got,done⟩
      obtain ⟨raw,sz,rfl,v,valid,ok⟩ := delimited.mp got
      exact ⟨raw,v,rfl,sz,valid,by
        rw [accept,ite_eq_left fits,← delivered,ok];exact done⟩
    · rintro ⟨raw,v,rfl,sz,valid,ok⟩
      rw [accept,ite_eq_left fits,← delivered] at ok
      obtain ⟨a,hit,done⟩ := Option.bind_eq_some_iff.mp ok
      exact ⟨a,delimited.mpr ⟨_,sz,rfl,_,valid,hit⟩,done⟩
  next no => simp [Scanner.read_stop,accept,no]

theorem positive (p : Policy) (s : Brotli.Standard) (k cap : Nat) :
    Recurrence.Positive (scan p s k cap) := fun _ => ⟨_,rfl⟩

theorem models (p : Policy) (s : Brotli.Standard) (k cap : Nat) :
    Recurrence.Models (scan p s k cap) Chunk.parser (accept p s k cap) := by
  intro z xs out tail
  rw [scan,Scanner.bind_iff]
  constructor
  · rintro ⟨⟨n,field⟩,remaining,head,rest⟩
    obtain ⟨first,rfl⟩ := Varint.Stream.Word.read_iff.mp head
    obtain ⟨raw,v,rfl,sz,valid,done⟩ := segment_iff.mp rest
    exact ⟨⟨field,n,v⟩,field++raw,Chunk.parser_iff.mpr
      ⟨first,_,valid,sz,rfl⟩,(List.append_assoc ..).symm,done⟩
  · rintro ⟨ch,bytes,word,rfl,done⟩
    obtain ⟨header,raw,v,sz,rfl⟩ := Chunk.parser_iff.mp word
    exact ⟨(ch.payloadSize,ch.lengthField),raw++tail,Varint.Stream.Word.read_iff.mpr
      ⟨header,List.append_assoc ..⟩,segment_iff.mpr ⟨_,_,rfl,sz,v,done⟩⟩

end RCompress.Container.Stream.Route

namespace RCompress.Container.Stream.Route
open Wire

variable {p : Policy} {s : Brotli.Standard} {k cap : Nat}

theorem positions (cs : List Chunk) (z t : Position) :
    cs.foldlM (accept p s k cap) z = some t ↔ Admitted cap cs ∧
      cs.foldlM (advance (Extraction.driver p s k).push) z = some t := by
  induction cs generalizing z with
  | nil => simp [Admitted]
  | cons ch cs ih =>
    rw [List.foldlM_cons,List.foldlM_cons,accept,Admitted,List.forall_mem_cons]
    split
    next fits =>
      simp only [fits,true_and,Option.bind_eq_bind,Option.bind_eq_some_iff,ih,Admitted]
      constructor
      · rintro ⟨u,first,good,done⟩;exact ⟨good,_,first,done⟩
      · rintro ⟨good,u,first,done⟩;exact ⟨_,first,good,done⟩
    next bad => simp [bad]

theorem repeated (p : Policy) (s : Brotli.Standard) (k cap i : Nat) (q : MachineState)
    (xs : Bytes) :
    Recurrence.run (scan p s k cap) (i,q) xs = send cap (Extraction.driver p s k).push i q xs := by
  have start : (Stream.chunk cap).start = .need (.inl 1) := rfl
  apply Option.ext
  intro t
  rw [Recurrence.series (positive p s k cap) Chunk.positive (models p s k cap)]
  change _ ↔ Words.run (Stream.chunk cap) (advance (Extraction.driver p s k).push) (i,q) xs = _
  rw [Words.series start (words cap)]
  simp only [positions,Admitted]

end RCompress.Container.Stream.Route
