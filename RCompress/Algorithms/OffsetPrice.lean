import RCompress.Formats.Zstd.Encode

/-!
Exact price differences for the predefined FSE tables. All occurrences
of an offset code have the same update width *for this table*. The
literal- and match-length paths are independent of the offset values.
Only the last sequence omits the update.
-/
namespace RCompress.Zstd.Seq
open FSE Wire

def updateBits (code : Nat) := if 6 ≤ code ∧ code ≤ 8 then 4 else 5
def firstPrice (v : Nat) := v.log2 + updateBits v.log2

def offsetPrice : List Nat → Nat
  | [] => 0
  | v :: vs => (if vs = [] then v.log2 else firstPrice v) + offsetPrice vs

def withoutOffsets (qs : List Sequence) := qs.map fun q => (q.literals,q.length)

theorem widths :
    ofTable.cells.toList.all (fun c => decide (c.interval.width = updateBits c.symbol)) = true := by
  rw [of_appendix]
  decide +kernel

theorem of_length {s y x : Nat} {bs : Bits} (e : ofTable.linear s y = some (x,bs)) :
    bs.length = updateBits s := by
  obtain ⟨b,cell,_,prefixCode⟩ := Table.linear_sound e
  have mem := List.mem_of_getElem? (by rw [Array.getElem?_toList]; exact cell :
    ofTable.cells.toList[x]? = some ⟨s,b⟩)
  have w : b.width = updateBits s := of_decide_eq_true (List.all_eq_true.mp widths _ mem)
  rw [(prefix_iff.mp prefixCode).2, high_length, w]

def Same (a b : States) : Prop := a.ll = b.ll ∧ a.ml = b.ml

theorem previous_compare {s t x y a b : States} {p q : Bits} (symbols : Same s t)
    (tail : Same x y) (lhs : previous defaults s x = some (a,p))
    (rhs : previous defaults t y = some (b,q)) :
    Same a b ∧ p.length + updateBits t.off = q.length + updateBits s.off := by
  simp only [previous,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq] at lhs
  obtain ⟨l,bl,left,o,bo,off,m,bm,matchCode,rfl,rfl⟩ := lhs
  have len := of_length off
  rw [previous,← symbols.1,← symbols.2,← tail.1,← tail.2,left,matchCode] at rhs
  simp only [Option.bind_eq_bind,Option.bind_some,Option.bind_eq_some_iff,Prod.exists,
    Option.pure_def,Option.some.injEq,Prod.mk.injEq] at rhs
  obtain ⟨o',bo',right,rfl,rfl⟩ := rhs
  have len' := of_length right
  exact ⟨⟨rfl,rfl⟩,by simp only [List.length_append]; omega⟩

theorem extras_compare {a b : Sequence} (l : a.literals = b.literals) (m : a.length = b.length) :
    (extras a).length + b.offset.log2 = (extras b).length + a.offset.log2 := by
  simp only [extras,List.length_append, high_length,l,m]
  omega

theorem chain_compare {qs rs : List Sequence} {x y : States} {p q : Bits}
    (same : withoutOffsets qs = withoutOffsets rs)
    (lhs : encodeChain defaults qs = some (x,p)) (rhs : encodeChain defaults rs = some (y,q)) :
    Same x y ∧ p.length + offsetPrice (rs.map Sequence.offset) =
      q.length + offsetPrice (qs.map Sequence.offset) := by
  induction qs generalizing rs x y p q with
  | nil => contradiction
  | cons a as ih =>
    cases rs with
    | nil => contradiction
    | cons b bs =>
      simp only [withoutOffsets, List.map_cons, List.cons.injEq, Prod.mk.injEq] at same
      obtain ⟨⟨l,m⟩,rest⟩ := same
      have tags : Same (codes a) (codes b) := by simp [Same,codes,l,m]
      have len := extras_compare l m
      rw [encodeChain] at lhs rhs
      split at lhs
      case isFalse => contradiction
      split at rhs
      case isFalse => contradiction
      split at lhs
      next empty =>
        subst as
        have e : bs = [] := by simpa using rest.symm
        subst bs
        simp only [↓reduceIte] at rhs
        obtain ⟨⟨_,_⟩,pa,ea⟩ := Option.bind_eq_some_iff.mp lhs
        obtain ⟨⟨_,_⟩,pb,eb⟩ := Option.bind_eq_some_iff.mp rhs
        cases ea
        cases eb
        exact ⟨(previous_compare tags ⟨rfl,rfl⟩ pa pb).1,by simp [offsetPrice,len]⟩
      next ne =>
        have ne' : bs ≠ [] := by
          intro e
          subst bs
          simp at rest
          contradiction
        rw [ite_eq_right ne'] at rhs
        obtain ⟨⟨_,_⟩,ta,ea⟩ := Option.bind_eq_some_iff.mp lhs
        obtain ⟨⟨_,_⟩,tb,eb⟩ := Option.bind_eq_some_iff.mp rhs
        obtain ⟨⟨_,_⟩,pa,ea⟩ := Option.bind_eq_some_iff.mp ea
        obtain ⟨⟨_,_⟩,pb,eb⟩ := Option.bind_eq_some_iff.mp eb
        cases ea
        cases eb
        obtain ⟨prev,cost⟩ := ih rest ta tb
        obtain ⟨agree,updates⟩ := previous_compare tags prev pa pb
        change _ + updateBits b.offset.log2 = _ + updateBits a.offset.log2 at updates
        refine ⟨agree,?_⟩
        simp only [List.length_append,List.map_cons,offsetPrice,List.map_eq_nil_iff,
          ne,ne',↓reduceIte,firstPrice]
        omega

theorem payload_mono {qs rs : List Sequence} {xs ys : Bytes}
    (same : withoutOffsets qs = withoutOffsets rs)
    (lhs : encodePayload defaults qs = some xs) (rhs : encodePayload defaults rs = some ys)
    (le : offsetPrice (qs.map Sequence.offset) ≤ offsetPrice (rs.map Sequence.offset)) :
    xs.length ≤ ys.length := by
  obtain ⟨⟨x,p⟩,a,ea⟩ := Option.bind_eq_some_iff.mp lhs
  obtain ⟨⟨y,q⟩,b,eb⟩ := Option.bind_eq_some_iff.mp rhs
  cases ea
  cases eb
  have cost := (chain_compare same a b).2
  simp only [Reverse.finish_size, List.length_append, initBits,high_length]
  omega

end RCompress.Zstd.Seq
