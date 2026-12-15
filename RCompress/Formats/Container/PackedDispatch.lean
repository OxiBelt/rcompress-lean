import RCompress.Formats.Container.FusedArchive
import RCompress.Formats.Container.VarintRelay

namespace RCompress.Container.Stream.Packed
open Wire Route
open Wire.Varint.Stream
open Wire.Varint.Stream.Terminal (Cell)

inductive State where
  | boundary (q : Position)
  | length (q : Position) (reg : Reg)
  | body (i : Nat) (control : Control) (run : Extraction.State)
      (code : Cell) (active : Segment.Pending Body)
  | invalid

def save : Fused.State → State
  | .boundary q => .boundary q
  | .length q r => .length q r
  | .body i c m (n,bs) active => .body i c m (Terminal.encode bs.length n) active
  | .invalid => .invalid

def Ready : Fused.State → Prop
  | .boundary _ => True
  | .length _ r => Word.admissible r
  | .body _ _ _ (n,a) _ => Varint.field.accepts n a
  | .invalid => False

def Same (old : Option Fused.State) (now : Option State) :=
  now = old.map save ∧ ∀ z, old = some z → Ready z

/-- Body continuation keeps the completed word. Only the commit path
    can require the length spelling itself. -/
def output (p : Policy) (s : Brotli.Standard) (k i : Nat) (z : Control)
    (m : Extraction.State) (q : Cell) : Gate (Segment.Pending Body) Action → Option State
  | .need u => some (.body i z m q u)
  | .reject => none
  | .accept a =>
    let len := Terminal.read q
    (commit p s k i len.1 len.2 z m a).map
      (fun t => .boundary (i+(len.2.length+len.1),t))

def place (p : Policy) (s : Brotli.Standard) (k cap : Nat) (u : Position)
    (q : Cell) : Option State :=
  if q = 0 then none
  else if Relay.slot q then some (.length u (Relay.inner q))
  else
    let n := (Terminal.magnitude q).toNat
    if n ≤ cap then
      output p s k u.1 (detach u.2.1) u.2.2 q
        (Segment.gate reader (.initial u.1 u.2.1.pending) n)
    else none

def step (p : Policy) (s : Brotli.Standard) (k cap : Nat) : State → UInt8 → Option State
  | .boundary u,b => place p s k cap u (Relay.transfer 1 b)
  | .length u r,b => place p s k cap u (Relay.transfer r b)
  | .body i c m q a,b => output p s k i c m q (Segment.next reader a b)
  | .invalid,_ => none

end RCompress.Container.Stream.Packed

namespace RCompress.Container.Stream.Packed
open Wire Route
open Wire.Varint.Stream

variable (p : Policy) (s : Brotli.Standard) (k cap : Nat)

theorem mirror (i : Nat) (c : Control) (m : Extraction.State) {n : Nat} {a : Bytes}
    (ok : Varint.field.accepts n a) (g : Gate (Segment.Pending Body) Action) :
    Same (Fused.output p s k i c m (n,a) g)
      (output p s k i c m (Terminal.encode a.length n) g) := by
  cases g with
  | reject => exact ⟨rfl,by simp [Fused.output]⟩
  | need => exact ⟨rfl,fun _ e => by cases e; exact ok⟩
  | accept x =>
    rw [Fused.output,output,Terminal.recover ok]
    dsimp only
    cases commit p s k i n a c m x with
    | none => exact ⟨rfl,by simp⟩
    | some => exact ⟨rfl,fun _ e => by cases e;trivial⟩

theorem chosen {t : Relay.Status} (u : Position) (ok : Relay.Legal t) :
    Same (Fused.beginAt p s k cap u (Word.project t))
      (place p s k cap u (Relay.pack t)) := by
  cases t with
  | reject => exact ⟨rfl,by simp [Word.project,Fused.beginAt]⟩
  | need a =>
    obtain ⟨nz,h,pos⟩ := Relay.hot (Word.save a)
    rw [place,Relay.pack,ite_eq_right nz,ite_eq_left h,pos]
    exact ⟨rfl,fun _ e => by cases e; exact (Word.admissible_iff _).mpr ⟨a,ok,rfl⟩⟩
  | accept pair =>
    obtain ⟨n,a⟩ := pair
    change Varint.field.accepts n a at ok
    obtain ⟨nz,no⟩ := Relay.cold (Terminal.admitted ok)
    rw [place,Relay.pack,ite_eq_right nz,no,ite_eq_right (by decide),Terminal.remove ok.2 ok.1.bounds.2,
      Word.project,Fused.beginAt]
    dsimp only
    split
    · exact mirror p s k _ _ _ ok _
    · exact ⟨rfl,by simp⟩

end RCompress.Container.Stream.Packed

namespace RCompress.Container.Stream.Packed
open Wire Route
open Wire.Varint.Stream

variable (p : Policy) (s : Brotli.Standard) (k cap : Nat)

theorem header (u : Position) {r : Reg} (h : Word.admissible r) (b : UInt8) :
    Same (Fused.beginAt p s k cap u (Word.scanner.next r b))
      (place p s k cap u (Relay.transfer r b)) := by
  obtain ⟨a,ok,rfl⟩ := (Word.admissible_iff _).mp h
  have same : Word.scanner.next (Word.save a) b = Word.project (Varint.Stream.step a b) := by
    change Word.step _ _ = _
    rw [Word.step_eq ok,Varint.Stream.step]
    split
    · rfl
    · split <;> rfl
  have ⟨eq,ready⟩ := Relay.move ok b
  rw [same,eq]
  exact chosen p s k cap _ ready

theorem transition {z : Fused.State} (ok : Ready z) (b : UInt8) :
    Same (Fused.step p s k cap z b) (step p s k cap (save z) b) := by
  cases z with
  | invalid => contradiction
  | boundary u => exact header p s k cap u (r := 1) (by decide) b
  | length u r => exact header p s k cap u ok b
  | body i c m len active =>
    obtain ⟨n,a⟩ := len
    exact mirror p s k i c m (n := n) (a := a) ok _

def consumer : Consumer State Position where
  step := step p s k cap
  close state := match state with
    | .boundary u => some u
    | _ => none

theorem offers {z : Fused.State} (ok : Ready z) (xs : Bytes) :
    Same ((Fused.consumer p s k cap).offer z xs)
      ((consumer p s k cap).offer (save z) xs) := by
  induction xs generalizing z with
  | nil => exact ⟨rfl,fun _ h => by cases h;exact ok⟩
  | cons b bs ih =>
    rw [Consumer.offer,List.foldlM_cons,Consumer.offer,List.foldlM_cons]
    have ⟨eq,ready⟩ := transition p s k cap ok b
    change Same ((Fused.step p s k cap z b).bind _) ((step p s k cap (save z) b).bind _)
    rw [eq]
    cases h : Fused.step p s k cap z b with
    | none => exact ⟨rfl,by simp⟩
    | some x => exact ih (ready _ h)

theorem finish (u : Position) (xs : Bytes) :
    (consumer p s k cap).finish (.boundary u) xs =
      send cap (Extraction.driver p s k).push u.1 u.2 xs := by
  rw [← Fused.one,Consumer.finish,Consumer.finish]
  have eq := (offers p s k cap (z := .boundary u) trivial xs).1
  rw [save] at eq
  rw [eq]
  cases (Fused.consumer p s k cap).offer (.boundary u) xs with
  | none => rfl
  | some x =>
    cases x with
    | body i c m len t => cases len;rfl
    | _ => rfl

end RCompress.Container.Stream.Packed
