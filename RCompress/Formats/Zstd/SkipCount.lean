import RCompress.Core.Relay
import RCompress.Core.ShelfNumber
import RCompress.Formats.Zstd.Frames

namespace RCompress.Zstd.Skip
open Wire

def maximum := 4294967295

def discard (n : Nat) (le : n ≤ maximum) : Gate (Fin maximum) Unit :=
  if h : n = 0 then .accept () else .need ⟨n-1,by omega⟩

def countdown : Relay (Fin maximum) Nat Unit where
  enter n := if h : n ≤ maximum then discard n h else .reject
  next n _ := discard n.val (Nat.le_of_lt n.isLt)

def drop (n : Nat) (xs : Bytes) : Option (Unit × Bytes) :=
  if n ≤ xs.length then some ((),xs.drop n) else none

theorem countdown_eq (n : Nat) (le : n ≤ maximum) (xs : Bytes) :
    countdown.read n xs = drop n xs := by
  have core (m : Nat) (bound : m ≤ maximum) (ys : Bytes) :
      (countdown.scanner n).fromState (discard m bound) ys = drop m ys := by
    induction m generalizing ys with
    | zero => simp [discard,Scanner.accept_eq,drop]
    | succ m ih =>
      cases ys with
      | nil => rfl
      | cons b bs =>
        change (countdown.scanner n).fromState (discard m (by omega)) bs = drop (m+1) (b::bs)
        rw [ih];simp [drop]
  rw [Relay.read,Scanner.read]
  change (countdown.scanner n).fromState (countdown.enter n) xs = _
  rw [show countdown.enter n = discard n le by simp [countdown,le]]
  exact core n le xs

def sizeReader : Scanner (Scanner.Shelf 4) Nat :=
  Scanner.fixed 4 (fun bytes => some (value (unpack bytes)))

theorem little_eq (n : Nat) :
    (Scanner.fixed n (fun bs => some (value (unpack bs)))).read = readLittle n := by
  funext xs
  rw [Scanner.read_fixed,readLittle,cut,List.length_take]
  by_cases room : n ≤ xs.length
  · rw [ite_eq_left room,ite_eq_left (Nat.min_eq_left room)];rfl
  · rw [ite_eq_right room,ite_eq_right (by omega : ¬ min n xs.length = n)];rfl

abbrev State := Scanner.Shelf 4 ⊕ Fin maximum

def machine : Scanner State Unit := ((Relay.fromScanner sizeReader).seq countdown).scanner ()

def read (xs : Bytes) : Option (Unit × Bytes) := do
  let (n,body) ← readLittle 4 xs
  drop n body

theorem exact : machine.read = read := by
  funext xs
  change ((Relay.fromScanner sizeReader).seq countdown).read () xs = _
  rw [Relay.read_seq,read]
  have size : (Relay.fromScanner sizeReader).read () = readLittle 4 := little_eq _
  rw [size]
  cases eq : readLittle 4 xs with
  | none => rfl
  | some value =>
    obtain ⟨n,body⟩ := value
    obtain ⟨small,_⟩ := readLittle_iff.mp eq
    exact countdown_eq n (by unfold maximum;omega) body

theorem drop_iff {xs rest : Bytes} {n : Nat} :
    drop n xs = some ((),rest) ↔ ∃ bs : Bytes, bs.length = n ∧ xs = bs++rest := by
  rw [drop]
  constructor
  · intro e
    split at e
    · cases e;exact ⟨_,List.length_take_of_le (by assumption),(List.take_append_drop _ _).symm⟩
    · contradiction
  · rintro ⟨bs,rfl,rfl⟩;simp

end RCompress.Zstd.Skip
