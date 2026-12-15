import RCompress.Formats.Container.ActionScan
import RCompress.Formats.Container.Store

namespace RCompress.Container.Stream.Route
open Wire

inductive Action where
  | plain (q : Debt) (v : Piece)
  | directory (q : Debt)
  deriving BEq, Repr, DecidableEq

def applyTo (q : Debt) (i : Nat) : Piece → Option Action
  | .directory d => (Match.alive (q.announce i d)).map .directory
  | .padding n => some (.plain q (.padding n))
  | .footer f => some (.plain q (.footer f))
  | .content h a b => some (.plain q (.content h a b))

inductive Body where
  | initial (i : Nat) (debt : Debt)
  | zeros (debt : Debt) (n : Nat)
  | special (state : Match.Progress)
  | other (debt : Debt) (rev : Bytes)

def beginAt (q : Debt) (i : Nat) (b : UInt8) : Option Body :=
  if b = 0 then some (.zeros q 1)
  else if b = 9 then (Match.beginAt q).map (fun t => .special (Match.openDir i t))
  else some (.other q [b])

def reader : Consumer Body Action where
  step s b := match s with
    | .initial i q => beginAt q i b
    | .zeros q n => if b = 0 then some (.zeros q (n+1)) else none
    | .special z => (Match.stream.step z b).map .special
    | .other q rev => some (.other q (b::rev))
  close s := match s with
    | .initial _ q => some (.plain q (.padding 0))
    | .zeros q n => some (.plain q (.padding n))
    | .special z => (Match.stream.close z).map .directory
    | .other q rev => (Piece.parse rev.reverse).map (.plain q)

theorem pad (q : Debt) (n : Nat) (xs : Bytes) :
    reader.finish (.zeros q n) xs =
      if xs.all (· == 0) then some (.plain q (.padding (xs.length+n))) else none := by
  induction xs generalizing n with
  | nil => simp; rfl
  | cons b xs ih =>
    rw [Consumer.first]
    change (if b = 0 then some (Body.zeros q (n+1)) else none).bind _ = _
    by_cases eq : b = 0
    · simp [eq,ih,Nat.add_right_comm,Nat.add_assoc]
    · simp [eq]

theorem ordinary (q : Debt) (rev xs : Bytes) :
    reader.finish (.other q rev) xs = (Piece.parse (rev.reverse++xs)).map (.plain q) := by
  induction xs generalizing rev with
  | nil => rw [List.append_nil];rfl
  | cons b xs ih =>
    rw [Consumer.first,← List.singleton_append,← List.append_assoc,← List.reverse_cons]
    exact ih _

theorem special (z : Match.Progress) (xs : Bytes) :
    reader.finish (.special z) xs = (Match.stream.finish z xs).map .directory := by
  induction xs generalizing z with
  | nil => rfl
  | cons b xs ih =>
    rw [Consumer.first,Consumer.first]
    change ((Match.stream.step z b).map Body.special).bind _ = _
    cases hit : Match.stream.step z b with
    | none => rfl
    | some next => exact ih _

end RCompress.Container.Stream.Route

namespace RCompress.Container.Stream.Route
open Wire

theorem directory (q : Debt) (i : Nat) (xs : Bytes) :
    reader.finish (.initial i q) (9::xs) =
      ((Directory.parse xs).bind (fun d => Match.alive (q.announce i d))).map Action.directory := by
  have eq := Match.packet q i [xs]
  simp only [Match.directory,Consumer.regroup,List.flatten_cons,List.flatten_nil,List.append_nil] at eq
  rw [← eq,Consumer.first]
  change ((Match.beginAt q).map (fun t => Body.special (Match.openDir i t))).bind _ = _
  cases Match.beginAt q with
  | none => rfl
  | some t => exact special _ _

theorem same (q : Debt) (i : Nat) (xs : Bytes) :
    reader.finish (.initial i q) xs = (Piece.parse xs).bind (applyTo q i) := by
  cases xs with
  | nil => rfl
  | cons b xs =>
    by_cases zero : b = 0
    · subst b
      rw [Consumer.first,Piece.parse]
      change (some (Body.zeros q 1)).bind _ = _
      rw [Option.bind_some,pad]
      simp only [↓reduceIte]
      split <;> rfl
    by_cases index : b = 9
    · subst b
      rw [directory,Piece.parse]
      simp only [↓reduceIte,show (9 : UInt8) ≠ 0 by decide]
      cases Directory.parse xs <;> rfl
    · rw [Consumer.first]
      change (beginAt q i b).bind _ = _
      rw [beginAt,ite_eq_right zero,ite_eq_right index,Option.bind_some,ordinary,
        List.reverse_singleton,List.singleton_append,Piece.parse,
        ite_eq_right zero,ite_eq_right index]
      split
      · cases Footer.parse xs <;> rfl
      · cases Header.parser.capture.run (b::xs) <;> rfl

theorem exact {q : Debt} {i : Nat} {xs : Bytes} {out : Action} :
    reader.finish (.initial i q) xs = some out ↔
      ∃ v, Piece.Word v xs ∧ applyTo q i v = some out := by
  rw [same,Option.bind_eq_some_iff]
  simp only [Piece.parse_iff]

theorem delimited {q : Debt} {i size : Nat} {xs tail : Bytes} {out : Action} :
    (Segment.scanner reader (.initial i q) size).read xs = some (out,tail) ↔
      ∃ raw : Bytes, raw.length = size ∧ xs = raw++tail ∧
        ∃ v, Piece.Word v raw ∧ applyTo q i v = some out := by
  simp only [Segment.exact,exact]

end RCompress.Container.Stream.Route

namespace RCompress.Container.Stream.Route
open Wire

theorem zeros (q : Debt) (k n : Nat) :
    reader.offer (.zeros q k) (List.replicate n 0) = some (.zeros q (k+n)) := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,Consumer.offer,List.foldlM_cons]
    change reader.offer (.zeros q (k+1)) _ = _
    rw [ih,Nat.add_right_comm,Nat.add_assoc]

theorem pad_state (i : Nat) (q : Debt) (n : Nat) :
    reader.offer (.initial i q) (List.replicate (n+1) 0) = some (.zeros q (n+1)) := by
  rw [List.replicate_succ,Consumer.offer,List.foldlM_cons]
  change reader.offer (.zeros q 1) _ = _
  rw [zeros,Nat.add_comm]

theorem wrong_pad (i : Nat) (q : Debt) (n : Nat) {b : UInt8} (bad : b ≠ 0) (xs : Bytes) :
    reader.offer (.initial i q) (List.replicate (n+1) 0 ++ b::xs) = none := by
  rw [Consumer.append,pad_state,Option.bind_some,Consumer.offer,List.foldlM_cons]
  simp only [reader,bad,↓reduceIte,Option.bind_eq_bind,Option.bind_none]

theorem duplicate (i p r : Nat) (es : List Entry) (xs : Bytes) :
    reader.offer (.initial i (.due p r es)) (9::xs) = none := by
  rw [Consumer.offer,List.foldlM_cons]
  rfl

end RCompress.Container.Stream.Route
