import RCompress.Formats.Container.PackedPeak

namespace RCompress.Container.Stream.Pressure.Buffered
open Wire Route Varint.Stream

abbrev State (cap : Nat) := Delivery cap MachineState

def header (count : Bool) (field : Bytes) : Nat := if count then field.length else 0

/-- Turning off the field charge isolates what a hypothetical buffer
    with a fixed field register would cost on the same trajectory. -/
def bytes (count : Bool) {cap : Nat} : Phase cap → Nat
  | .inl _ => 0
  | .inr ((_,field),p) => header count field + p.rev.length

def live (count : Bool) {cap : Nat} : State cap → Nat
  | .boundary u => owed u
  | .inside u t => owed u + bytes count t

theorem agrees {cap : Nat} (z : State cap) : live true z = raw (.words z) := by
  rcases z with _|⟨_,(_|⟨⟨_,_⟩,_⟩)⟩ <;> rfl

def delta (count : Bool) (c : Chunk) :=
  if c.payloadSize = 0 then 0 else header count c.lengthField + (c.payloadSize-1)

def price (count : Bool) (past future : Nat) (c : Chunk) :=
  max (past + delta count c) future

variable (p : Policy) (s : Brotli.Standard) (k cap : Nat) (u : Position) (count : Bool)

abbrev reader := delivery cap (Extraction.driver p s k).push

def entered (x : Result) : Option (State cap) :=
  Words.dispatch (advance (Extraction.driver p s k).push) u
    (Scanner.right x (body cap x).start)

theorem gate : Occupancy.LengthGate (reader p s k cap) (live count) (.boundary u)
    (fun r => .inside u (.inl r)) (entered p s k cap u) := by
  refine ⟨fun _ => rfl,fun _ => rfl,?_,?_⟩
  · intro xs b ok hi len
    change Words.dispatch _ u (Scanner.left (body cap) (Word.step (Word.save xs) b)) = _
    rw [Word.step_eq ok,ite_eq_right (by omega),ite_eq_left len]
    rfl
  · intro xs b ok lo
    change Words.dispatch _ u (Scanner.left (body cap) (Word.step (Word.save xs) b)) = _
    rw [Word.step_eq ok,ite_eq_left lo]
    rfl

def pocket (x : Result) (n : Nat) (rev : Bytes) (room : n+rev.length < cap) : State cap :=
  .inside u (.inr (x,⟨n,rev,room⟩))

theorem opened (f : Bytes) (n : Nat) (fit : n+1 ≤ cap) :
    entered p s k cap u (n+1,f) =
      some (pocket cap u (n+1,f) n [] (by simp;omega)) := by
  rw [entered,body,dite_eq_left fit]
  rfl

theorem progress (x : Result) (fit : x.1 ≤ cap) (n : Nat) (rev : Bytes)
    (room : n+1+rev.length < cap) (b : UInt8) :
    (reader p s k cap).step (pocket cap u x (n+1) rev room) b =
      some (pocket cap u x n (b::rev) (by rw [List.length_cons];omega)) := by
  change Words.dispatch _ u (Scanner.right x ((body cap x).next ⟨n+1,rev,room⟩ b)) = _
  rw [body,dite_eq_left fit]
  rfl

end RCompress.Container.Stream.Pressure.Buffered

namespace RCompress.Container.Stream.Pressure.Buffered
open Wire Route Varint.Stream

variable (p : Policy) (s : Brotli.Standard) (k cap : Nat) (u : Position) (count : Bool)

theorem peak (x : Result) (fit : x.1 ≤ cap) (b : UInt8) (bs rev : Bytes)
    (room : bs.length+rev.length < cap) :
    Occupancy.before (reader p s k cap) (live count)
      (pocket cap u x bs.length rev room) (b::bs) =
        owed u + (header count x.2 + (rev.length+bs.length)) := by
  rcases x with ⟨n,f⟩
  induction bs generalizing rev b with
  | nil => rw [Occupancy.last];rfl
  | cons y bs ih =>
    erw [Occupancy.before,progress p s k cap u (n,f) fit bs.length rev room b]
    have room' : bs.length+(b::rev).length < cap := by
      rw [List.length_cons] at room
      rw [List.length_cons];omega
    dsimp only
    rw [ih y (b::rev) room']
    simp only [live,pocket,bytes,List.length_cons];omega

theorem field {c : Chunk} {xs : Bytes} (word : c.Word xs) (safe : c.payloadSize ≤ cap) :
    Occupancy.before (reader p s k cap) (live count) (.boundary u) xs =
      owed u + delta count c := by
  obtain ⟨len,data,_,size,rfl⟩ := word
  cases data with
  | nil =>
    have empty : c.payloadSize = 0 := size.symm
    have cost := (gate p s k cap u count).field len [] 0 (fun _ => rfl) (by simp)
    rw [cost,live,delta,ite_eq_left empty,Nat.max_zero,Nat.add_zero]
  | cons b bs =>
    rw [List.length_cons] at size
    have pos : c.payloadSize ≠ 0 := by omega
    have fieldCost (n : Nat) (safe : n ≤ cap)
        (word : Varint.field.accepts n c.lengthField) (size : bs.length+1 = n) :
        Occupancy.before (reader p s k cap) (live count) (.boundary u) (c.lengthField++b::bs) =
          owed u + (header count c.lengthField + bs.length) := by
      subst n
      let pushed := owed u + (header count c.lengthField + bs.length)
      have ready : ∃ q, entered p s k cap u (bs.length+1,c.lengthField) = some q ∧
          Occupancy.before (reader p s k cap) (live count) q (b::bs) = pushed := by
        refine ⟨_,opened p s k cap u _ _ safe,?_⟩
        have h := peak p s k cap u count (bs.length+1,c.lengthField) safe b bs [] (by simp;omega)
        simpa only [List.length_nil,Nat.zero_add] using h
      rw [(gate p s k cap u count).field word _ pushed (by simp) (fun _ => ready)]
      exact Nat.max_eq_right (Nat.le_add_right ..)
    rw [fieldCost _ safe len size,delta,ite_eq_right pos,← size,Nat.add_sub_cancel]

end RCompress.Container.Stream.Pressure.Buffered

namespace RCompress.Container.Stream.Pressure.Buffered
open Wire Route

variable {p : Policy} {s : Brotli.Standard} {k cap : Nat} {u v : Position} {c : Chunk} {xs : Bytes}

theorem complete (count : Bool) (word : c.Word xs) (fit : c.payloadSize ≤ cap)
    (run : advance (Extraction.driver p s k).push u c = some v) :
    (reader p s k cap).offer (.boundary u) xs = some (.boundary v) ∧
    Occupancy.peak (reader p s k cap) (live count) (.boundary u) xs =
      price count (owed u) (owed v) c := by
  have done : (reader p s k cap).finish (.boundary u) xs = some v := one word fit run
  obtain ⟨r,trace,endAt⟩ := Option.bind_eq_some_iff.mp done
  cases r with
  | boundary z =>
    cases endAt
    rw [Occupancy.endpoint _ _ trace,field p s k cap u count word fit]
    exact ⟨trace,rfl⟩
  | inside => contradiction

theorem normal (c : Chunk) :
    delta false c = c.payloadSize-1 ∧ extra c ≤ delta false c ∧
    delta false c ≤ delta true c ∧ delta true c ≤ delta false c + c.lengthField.length := by
  cases h : c.value <;> by_cases e : c.payloadSize = 0 <;>
    simp [extra,delta,header,h,e] <;> omega

theorem comparison (past future : Nat) (c : Chunk) :
    localPeak past future c ≤ price false past future c ∧
    price false past future c ≤ price true past future c ∧
    price true past future c ≤ price false past future c + c.lengthField.length := by
  have h := normal c
  unfold localPeak price
  omega

theorem strict (count : Bool) (past future : Nat) (c : Chunk) :
    localPeak past future c < price count past future c ↔
      extra c < delta count c ∧ future < past + delta count c := by
  unfold localPeak price;omega

end RCompress.Container.Stream.Pressure.Buffered
