import RCompress.Formats.Deflate.SpliceParts
import RCompress.Formats.Deflate.SpliceOne

namespace RCompress.Deflate.Splice
open Wire LZ

def Piece.span (pos : Nat) : Piece → Nat
  | .stored _ xs => padding (pos+3) + 35 + 8*xs.length
  | .fixed data | .dynamic data => data.length + 3

theorem Piece.size (pos : Nat) (last : Bool) (a : Piece) :
    (a.bits pos last).length = a.span pos := by
  cases a <;> simp only [bits,span,List.length_cons,List.length_append,adjusted,
    low_length,unpack_length] <;> omega

theorem advance (pos : Nat) (a : Piece) : 3 ≤ a.span pos := by
  cases a <;> simp [Piece.span] <;> omega

def scan (rule : Dynamic.Rule) : Nat → Nat → Bits → List Piece → List Token →
    Option (List Piece × List Token × Bits)
  | 0,_,_,_,_ => none
  | fuel+1,pos,bs,acc,tokens => do
    let (last,a,ts,more) ← one rule pos (fuel+1) bs
    let blocks := a::acc
    let all := ts.reverseAux tokens
    if last then return (blocks.reverse,all.reverse,more)
    else scan rule fuel (pos+a.span pos) more blocks all

structure Layout (r : Dynamic.Rule) (pos : Nat) (bs : Bits) (parts : List Piece)
    (ts : List Token) (rest : Bits) : Prop where
  nonempty : parts ≠ []
  original : Original pos parts
  tokens : Parts r parts ts
  consumed : bs = encode pos parts ++ rest

variable {r : Dynamic.Rule} {pos fuel : Nat} {bs rest : Bits} {ts us : List Token} {ps : List Piece}

theorem split {acc : List Piece} {tokens : List Token}
    (h : scan r fuel pos bs acc tokens = some (ps,ts,rest)) :
    ∃ qs ys, Layout r pos bs qs ys rest ∧ ps = acc.reverse++qs ∧ ts = tokens.reverse++ys := by
  induction fuel generalizing pos bs acc tokens with
  | zero => contradiction
  | succ f ih =>
    rw [scan] at h
    obtain ⟨⟨last,a,xs,tail⟩,got,more⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨valid,origin,rfl⟩ := one_sound got
    cases last with
    | true =>
      cases more
      exact ⟨[a],xs,⟨by simp,⟨origin,trivial⟩,by simpa using Parts.cons valid (.nil),
        by simp [encode]⟩,List.reverse_cons,by simp [List.reverseAux_eq]⟩
    | false =>
      obtain ⟨qs,ys,next,l,t⟩ := ih more
      have ne : qs.isEmpty = false := by simpa using next.nonempty
      refine ⟨a::qs,xs++ys,⟨by simp,?_,.cons valid next.tokens,?_⟩,?_,?_⟩
      · rw [Original,Piece.size];exact ⟨origin,next.original⟩
      · rw [encode,ne,Piece.size,next.consumed,List.append_assoc]
      · simpa using l
      · simpa [List.reverseAux_eq] using t

theorem replay (path : Parts r ps ts) (ne : ps ≠ [])
    (origin : Original pos ps) (bound : (encode pos ps).length ≤ fuel)
    (tail : Bits) (acc : List Piece) (tokens : List Token) :
    scan r fuel pos (encode pos ps++tail) acc tokens =
      some (acc.reverse++ps,tokens.reverse++ts,tail) := by
  induction path generalizing pos fuel acc tokens with
  | nil => contradiction
  | @cons a qs xs ys first more ih =>
    rw [Original,Piece.size] at origin
    rw [encode,List.length_append] at bound
    have low : 3 ≤ (a.bits pos qs.isEmpty).length := by rw [Piece.size];exact advance ..
    cases fuel with
    | zero => omega
    | succ f =>
      have small : (a.bits pos qs.isEmpty).length ≤ f+1 := by omega
      have hit := one_read first origin.1 small
      rw [encode,List.append_assoc,scan,hit,Option.bind_eq_bind,Option.bind_some]
      cases qs with
      | nil =>
        cases more
        simp [encode,List.reverseAux_eq]
      | cons q qs =>
        rw [Piece.size] at bound
        have cap : (encode (pos+a.span pos) (q::qs)).length ≤ f := by
          have := advance pos a;omega
        simp only [Piece.size,List.isEmpty_cons,Bool.false_eq_true,↓reduceIte,
          ih (by simp) origin.2 cap,List.reverse_cons,List.reverseAux_eq,
          List.reverse_append,List.reverse_reverse,List.append_assoc,List.singleton_append]

def parse (rule : Dynamic.Rule) (bs : Bits) := scan rule bs.length 0 bs [] []

theorem parsing : parse r bs = some (ps,ts,rest) ↔ Layout r 0 bs ps ts rest := by
  constructor
  · intro h
    obtain ⟨_,_,ok,rfl,rfl⟩ := split h
    exact ok
  · intro ok
    have bound : (encode 0 ps).length ≤ bs.length := by rw [ok.consumed,List.length_append];omega
    have h := replay ok.tokens ok.nonempty ok.original bound rest [] []
    rw [← ok.consumed] at h
    exact h

end RCompress.Deflate.Splice
