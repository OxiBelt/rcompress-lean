import RCompress.Formats.Deflate.AlignHead
import RCompress.Formats.Deflate.SpliceJoin

namespace RCompress.Deflate.Splice.Align
open Wire LZ

def position (xs : List Piece) := xs.foldl (fun p a => p+a.span p) 0

theorem end_eq (p : Nat) (xs : List Piece) :
    xs.foldl (fun t a => t+a.span t) p = endAt p xs := by
  induction xs generalizing p with
  | nil => rfl
  | cons a xs ih => rw [List.foldl_cons,ih,cons]

def withFiller (xs : List Piece) (a : Action) :=
  commit (xs ++ pieces (position xs) a)

/-- Validate both raw inputs and leave the second byte list intact.
    Refuse if the specified block budget cannot restore alignment. -/
def link (r : Dynamic.Rule) (w base k cap : Nat) (left right : Bytes) : Option Bytes := do
  let (xs,s) ← rawRead r w base k left
  let _ ← rawRead r w 0 (k-s.size) right
  let action ← select (position xs) cap
  return withFiller xs action ++ right

variable {r : Dynamic.Rule} {w k cap : Nat} {x y left right out h : Bytes}
    {ps qs : List Piece} {s t : Credit.Span} {a : Action}

theorem accepted (u : Accept r w h left ps s x) (v : Accept r w [] right qs t y)
    (choice : select (position ps) cap = some a) :
    Stream r w h (x++y) (withFiller ps a ++ right) := by
  obtain ⟨_,_,layout,short,valid,_⟩ := v.source
  have emits := u.actual.2.1.combine (filler (legitimate r (position ps) a) w)
  rw [List.append_nil] at emits
  obtain ⟨_,path,exp⟩ := emits.combine v.actual.2.1
  have aligned : endAt 0 (ps++pieces (position ps) a)%8 = 0 := by
    rw [append,← end_eq 0 ps]
    exact (member choice).2.2
  exact ⟨_,_,Live.path_stream _ _ _ _ _
    (path.valid (by simp [layout.nonempty]) _) exp,short,
    graft aligned layout.nonempty layout.consumed⟩

theorem sound (hit : link r w h.length k cap left right = some out) :
    ∃ x y pre, Stream r w h x left ∧ Stream r w [] y right ∧ (x++y).length ≤ k ∧
      Stream r w h (x++y) out ∧ out = pre++right := by
  obtain ⟨⟨ps,s⟩,first,more⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨⟨qs,t⟩,second,result⟩ := Option.bind_eq_some_iff.mp more
  obtain ⟨_,choice,done⟩ := Option.bind_eq_some_iff.mp result
  cases done
  obtain ⟨x,u,low⟩ := recognized.mp first
  obtain ⟨y,v,le⟩ := (recognized (h := [])).mp second
  have len := u.actual.2.2.2
  exact ⟨x,y,_,u.actual.1,v.actual.1,by rw [List.length_append];omega,accepted u v choice,rfl⟩

theorem cheapest_eq (p : Nat) {b : Nat} (room : 3 ≤ b) :
    select p b = some (cheapest p) := by
  have le : ticks p ≤ b := by unfold ticks padding;omega
  simp [select,cheapest,le,show b ≠ 0 by omega];repeat' first | rfl | split

theorem outputSize (xs : List Piece) :
    (withFiller xs (cheapest (position xs))).length = price xs + overhead (position xs) := by
  have eq := combined xs []
  dsimp only at eq
  rw [put,List.append_nil,show price [] = 0 from by rw [price,pack_length];rfl,Nat.add_zero] at eq
  rw [withFiller,length,position,end_eq];exact eq

theorem delivered (u : Stream r w h x left) (v : Stream r w [] y right)
    (le : (x++y).length ≤ k) (space : 3 ≤ cap) :
    ∃ ps s pre, Accept r w h left ps s x ∧
      link r w h.length k cap left right = some (pre++right) ∧
      Stream r w h (x++y) (pre++right) ∧
      pre.length = left.length + overhead (position ps) := by
  rw [List.length_append] at le
  obtain ⟨ps,s,first,ok⟩ := runs u (k := k) (by omega)
  have len := ok.actual.2.2.2
  obtain ⟨qs,t,second,next⟩ := runs v (k := k-s.size) (by omega)
  have decision := cheapest_eq (position ps) space
  exact ⟨ps,s,_,ok,by simp only [link,first,Option.bind_eq_bind,Option.bind_some,
    show rawRead r w 0 (k-s.size) right = some (qs,t) from second,
    decision,Option.pure_def],accepted ok next decision,by rw [outputSize,ok.length]⟩

end RCompress.Deflate.Splice.Align
