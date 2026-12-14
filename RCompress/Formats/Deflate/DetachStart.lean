import RCompress.Formats.Deflate.DetachPreview

namespace RCompress.Deflate.Detach
open LZ

def lookup (a : Array UInt8) (d : Nat) := a[a.size-d]?.getD 0

def nextByte (a : Array UInt8) (b : UInt8) (d : Nat) :=
  if d = 1 then b else lookup a (d-1)

def firstPair (a : Array UInt8) : List Token → Bytes
  | [] => []
  | [.lit b] => [b]
  | .lit b::.lit c::_ => [b,c]
  | .lit b::.copy d _::_ => [b,nextByte a b d]
  | .copy d _::_ =>
    let first := lookup a d
    [first,nextByte a first d]

theorem after (a : Array UInt8) (b : UInt8) {d : Nat} (pos : 0 < d) (fits : d ≤ a.size+1) :
    nextByte a b d = lane (a.toList++[b]) d 0 := by
  simp only [lane,origin,List.length_append,Array.length_toList,List.length_singleton,
    Nat.zero_mod,Nat.add_zero,nextByte]
  split
  next one =>
    subst d
    rw [List.getElem?_append_right (by rw [Array.length_toList];omega)]
    simp
  next other =>
    rw [List.getElem?_append_left (by rw [Array.length_toList];omega),Array.getElem?_toList,
      show a.size+1-d = a.size-(d-1) by omega]
    rfl

theorem both (a : Array UInt8) {d : Nat} (pos : 0 < d) (fits : d ≤ a.size) :
    firstPair a [.copy d 3] = periodic a.toList d 2 := by
  have first : lookup a d = lane a.toList d 0 := by
    simp [lookup,lane,origin]
  have second : nextByte a (lookup a d) d = lane a.toList d 1 := by
    rw [nextByte,lane,origin,Array.length_toList,Array.getElem?_toList]
    split
    next one => subst d;simp [lookup]
    next other =>
      rw [Nat.mod_eq_of_lt (by omega : 1 < d),
        show a.size-d+1 = a.size-(d-1) by omega]
      rfl
  simp only [firstPair,second]
  rw [first];rfl

theorem preview_eq {a : Array UInt8} {ts : List Token} {x : Bytes}
    (valid : Expands limits a.toList ts x) : firstPair a ts = x.take 2 := by
  rw [← firstTwo valid]
  cases valid with
  | nil => rfl
  | @cons _ t ts front rest step more =>
    cases t with
    | copy d n => exact both _ step.2.2.1 (by simpa using step.2.2.2.1)
    | lit b =>
      have f : front = [b] := step
      subst front
      cases more with
      | nil => rfl
      | @cons _ u _ _ _ s _ =>
        cases u with
        | lit => rfl
        | copy d n =>
          have bound : d ≤ a.size+1 := by simpa using s.2.2.2.1
          rw [firstPair,after a b s.2.2.1 bound]
          rfl

end RCompress.Deflate.Detach
