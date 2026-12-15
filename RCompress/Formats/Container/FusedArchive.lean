import RCompress.Formats.Container.ArchiveDispatch
import RCompress.Experiments.DirectoryInputs

namespace RCompress.Container.Stream.Fused
open Wire Route
open Wire.Varint.Stream (Result)

/-- No pre-directory layout or original debt is carried alongside an active body. -/
inductive State where
  | boundary (q : Position)
  | length (q : Position) (reg : Reg)
  | body (i : Nat) (control : Control) (run : Extraction.State) (len : Result)
      (partialBody : Segment.Pending Body)
  | invalid

abbrev Model := Recurrence.Mode Route.Phase Position

def erase (cap : Nat) : Model → State
  | .boundary q => .boundary q
  | .inside q (.inl a) => .length q a
  | .inside q (.inr (len,v)) =>
    if len.1 ≤ cap then .body q.1 (detach q.2.1) q.2.2 len v else .invalid

def output (p : Policy) (s : Brotli.Standard) (k i : Nat) (z : Control)
    (m : Extraction.State) (len : Result) : Gate (Segment.Pending Body) Action → Option State
  | .need u => some (.body i z m len u)
  | .reject => none
  | .accept a => (commit p s k i len.1 len.2 z m a).map
      (fun t => .boundary (i+(len.2.length+len.1),t))

def beginAt (p : Policy) (s : Brotli.Standard) (k cap : Nat) (q : Position) :
    Gate Reg Result → Option State
  | .need reg => some (.length q reg)
  | .reject => none
  | .accept len =>
    if len.1 ≤ cap then
      output p s k q.1 (detach q.2.1) q.2.2 len
        (Segment.gate reader (.initial q.1 q.2.1.pending) len.1)
    else none

def step (p : Policy) (s : Brotli.Standard) (k cap : Nat) : State → UInt8 → Option State
  | .boundary q,b => beginAt p s k cap q (Varint.Stream.Word.scanner.next 1 b)
  | .length q r,b => beginAt p s k cap q (Varint.Stream.Word.scanner.next r b)
  | .body i z m len u,b => output p s k i z m len (Segment.next reader u b)
  | .invalid,_ => none

def consumer (p : Policy) (s : Brotli.Standard) (k cap : Nat) : Consumer State Position where
  step := step p s k cap
  close state := match state with
    | .boundary q => some q
    | _ => none

end RCompress.Container.Stream.Fused

namespace RCompress.Container.Stream.Fused
open Wire Route
open Wire.Varint.Stream (Result)

variable (p : Policy) (s : Brotli.Standard) (k cap : Nat)

theorem right (q : Position) (len : Result) (ok : len.1 ≤ cap)
    (g : Gate (Segment.Pending Body) Action) :
    output p s k q.1 (detach q.2.1) q.2.2 len g =
      (Recurrence.update q (Scanner.right (σ := Reg) len
        (Scanner.filterGate (deliver p s k q len) g))).map (erase cap) := by
  cases g with
  | reject => rfl
  | need u => simp [output,Scanner.filterGate,Scanner.right,Recurrence.update,erase,ok]
  | accept a =>
    rw [output,Scanner.filterGate,deliver]
    cases commit p s k q.1 len.1 len.2 (detach q.2.1) q.2.2 a <;> rfl

theorem left (q : Position) (g : Gate Reg Result) :
    beginAt p s k cap q g =
      (Recurrence.update q (Scanner.left (segment p s k cap q) g)).map (erase cap) := by
  cases g with
  | need | reject => rfl
  | accept len =>
    rw [beginAt,Scanner.left,segment]
    split
    next yes => exact right p s k cap q len yes _
    next => rfl

theorem transition (z : Model) (b : UInt8) :
    step p s k cap (erase cap z) b =
    ((Recurrence.consume (Route.scan p s k cap)).step z b).map (erase cap) := by
  cases z with
  | boundary q => exact left p s k cap q (Varint.Stream.Word.scanner.next 1 b)
  | inside q st =>
    rcases st with r|⟨len,t⟩
    · exact left p s k cap q (Varint.Stream.Word.scanner.next r b)
    · change step p s k cap _ b =
        (Recurrence.update q (Scanner.right (σ := Reg) len
          ((segment p s k cap q len).next t b))).map (erase cap)
      rw [erase,segment]
      split
      next yes => exact right p s k cap q len yes (Segment.next reader t b)
      next => rfl

end RCompress.Container.Stream.Fused

namespace RCompress.Container.Stream.Fused
open Wire Route

variable (p : Policy) (s : Brotli.Standard) (k cap : Nat)

theorem offers (q : Model) (xs : Bytes) :
    (consumer p s k cap).offer (erase cap q) xs =
      ((Recurrence.consume (Route.scan p s k cap)).offer q xs).map (erase cap) := by
  induction xs generalizing q with
  | nil => rfl
  | cons b xs ih =>
    rw [Consumer.offer,List.foldlM_cons,Consumer.offer,List.foldlM_cons]
    change ((step p s k cap (erase cap q) b).bind _) = _
    rw [transition]
    cases hit : (Recurrence.consume (Route.scan p s k cap)).step q b with
    | none => rfl
    | some t => exact ih _

theorem closed (q : Model) :
    (consumer p s k cap).close (erase cap q) =
      (Recurrence.consume (Route.scan p s k cap)).close q := by
  cases q with
  | boundary => rfl
  | inside q mode =>
    rcases mode with reg|⟨len,x⟩
    · rfl
    · rw [erase];split <;> rfl

theorem one (q : Position) (xs : Bytes) :
    (consumer p s k cap).finish (.boundary q) xs =
      send cap (Extraction.driver p s k).push q.1 q.2 xs := by
  rw [← repeated,Recurrence.run,Consumer.finish,Consumer.finish]
  change ((consumer p s k cap).offer (erase cap (.boundary q)) xs).bind _ = _
  rw [offers]
  cases (Recurrence.consume (Route.scan p s k cap)).offer (.boundary q) xs with
  | none => rfl
  | some t => exact closed p s k cap t

inductive Packet where
  | header (remaining : Bytes)
  | active (current : State)

def driver : Consumer Packet (Archive × Nat) where
  step q b := match q with
    | .header (h::rest) => if h = b then some (.header rest) else none
    | .header [] =>
      if b.toNat%4 = 0 then
        ((Extraction.driver p s k).beginFrame b).map (fun z => .active (.boundary (5,z)))
      else none
    | .active x => (step p s k cap x b).map .active
  close q := match q with
    | .header _ => none
    | .active x =>
      ((consumer p s k cap).close x).bind fun (i,t) => (Extraction.driver p s k).close i t

def decode (parts : List Bytes) :=
  (driver p s k cap).endPackets (.header Frame.signature) parts

end RCompress.Container.Stream.Fused

namespace RCompress.Container.Stream.Fused
open Wire

variable (p : Policy) (s : Brotli.Standard) (k cap : Nat)

theorem packets (z : State) (xs : Bytes) :
    (driver p s k cap).finish (.active z) xs =
      ((consumer p s k cap).finish z xs).bind fun (i,t) => (Extraction.driver p s k).close i t := by
  induction xs generalizing z with
  | nil => rfl
  | cons b xs ih =>
    rw [Consumer.first,Consumer.first]
    change ((step p s k cap z b).map Packet.active).bind _ =
      ((step p s k cap z b).bind _).bind _
    cases step p s k cap z b with
    | none => rfl
    | some t => exact ih _

theorem header (rest xs : Bytes) :
    (driver p s k cap).finish (.header rest) xs =
      ((Extraction.driver p s k).consumer cap).finish (.header rest) xs := by
  induction rest generalizing xs with
  | nil =>
    cases xs with
    | nil => rfl
    | cons b xs =>
      rw [Consumer.first,Consumer.first]
      simp only [driver,Sink.consumer]
      split
      · cases (Extraction.driver p s k).beginFrame b with
        | none => rfl
        | some t =>
          change (driver p s k cap).finish (.active (.boundary (5,t))) xs =
            ((Extraction.driver p s k).consumer cap).finish (.words (.boundary (5,t))) xs
          rw [packets,one,Sink.words]
          rfl
      · rfl
  | cons b rest ih =>
    cases xs with
    | nil => rfl
    | cons x xs =>
      rw [Consumer.first,Consumer.first]
      simp only [driver,Sink.consumer]
      split
      · exact ih _
      · rfl

theorem exact (parts : List Bytes) :
    decode p s k cap parts = Extraction.decode p s k cap parts := by
  rw [decode,Extraction.decode,Sink.packets,Consumer.regroup,Consumer.regroup,header]

theorem accepted {parts : List Bytes} {a : Archive} {j : Nat} :
    decode p s k cap parts = some (a,j) ↔
      ∃ f t, Structure p.profile f parts.flatten ∧ Admitted cap f.chunks ∧
        Run p s {} k f.entries t j ∧ t.Final ∧ t.exported = a := by
  rw [exact,Extraction.accepted]

theorem all (parts : List Bytes) :
    (decode p s k full parts).map Prod.fst = extract p s k parts.flatten := by
  rw [exact]
  exact Extraction.exact ..

end RCompress.Container.Stream.Fused
