import RCompress.Formats.Zstd.Reverse.AnchorWeights
import RCompress.Formats.Zstd.Reverse.AnchorAdjacency
import RCompress.Formats.Zstd.Reverse.TenBytes

namespace RCompress.Zstd.Backward.Anchor
open LZ RCompress.Zstd.Quotient RCompress.Zstd.Seq

def groups (r : Repeats) (l : Nat) : List Token → List Sequence
  | [] => []
  | .lit _ :: ts => groups r (l+1) ts
  | .copy d n :: ts => ⟨l,least r ⟨l,d⟩,n⟩ :: groups (Zstd.move r d) 0 ts

def quote (r : Repeats) (ts : List Token) :=
  literalSize (Group.pool ts) + sectionSize (tally (groups r 0 ts))

def values (r : Repeats) (ts : List Token) := predict r (asks 0 ts)

theorem spelling (r : Repeats) (l : Nat) (ts : List Token) :
    groups r l ts = retag (Group.groups l ts) (predict r (asks l ts)) := by
  induction ts generalizing r l with
  | nil => rfl
  | cons x ts ih =>
    cases x with
    | lit b => exact ih _ _
    | copy d n => exact congrArg (_::·) (ih _ _)

theorem formula (r : Repeats) (ts : List Token) :
    quote r ts = Floor.measure ts (values r ts) := by
  rw [quote,spelling];rfl

theorem count (r : Repeats) (l : Nat) (ts : List Token) :
    (groups r l ts).length = Joined.count ts := by
  induction ts generalizing r l with
  | nil => rfl
  | cons x ts ih =>
    cases x with
    | lit b => exact ih _ _
    | copy d n => rw [groups,List.length_cons,ih,Joined.count]

variable {ts : List Token} {v h : Bytes} {r t : Repeats} {vs : List Nat} {l : Nat}

theorem usable (r : Repeats) (legal : Expands Group.limits h ts v)
    (small : l+v.length ≤ 131072) : ∀ q ∈ groups r l ts, Defaultable q := by
  induction legal generalizing r l with
  | nil => simp [groups]
  | @cons h x ts a b ok _ ih =>
    rw [List.length_append,ok.size] at small
    cases x with
    | lit b =>
      rw [groups]
      simp only [Token.size] at small
      exact ih _ (by omega)
    | copy d n =>
      rw [groups,List.forall_mem_cons]
      simp only [Token.size] at small
      refine ⟨?_,ih _ (by omega)⟩
      have fields := ok.1
      have allowed : d ≤ 131071 := fields.1
      have low : 3 ≤ n := fields.2.2.1
      have tag := alphabet r ⟨l,d⟩
      refine ⟨⟨by dsimp;omega,low,by dsimp;omega⟩,positive _ _,?_⟩
      simp only at tag ⊢
      omega

theorem interval (legal : Expands Group.limits [] ts v)
    (ok : Realizes r (asks 0 ts) vs t) (small : v.length ≤ 131072) :
    quote r ts ≤ (Search.serialize ts vs).length ∧
      (Search.serialize ts vs).length ≤ (Joined.Stored.body ts).length := by
  have direct := Search.Compare.spell legal r 0
  have eq : plain (asks 0 ts) = Search.Compare.raw ts := by
    unfold Search.Compare.raw
    generalize 0 = l
    clear direct ok legal
    induction ts generalizing l with
    | nil => rfl
    | cons x ts ih =>
      cases x with
      | lit => exact ih _
      | copy => exact congrArg (_::·) (ih _)
  have length := direct.length.symm.trans (List.length_map ..)
  have ⟨lo,hi⟩ := bracket ok
  rw [eq] at hi
  rw [formula,← Floor.measured legal ok small,← Search.Compare.stored,Search.Compare.raw,
    ← Floor.measured legal direct small]
  exact ⟨Nat.add_le_add_left (affordable ((size _ _).trans length) (ok.length.trans length) lo) _,
    Nat.add_le_add_left (affordable (ok.length.trans length) (List.length_map ..) hi) _⟩

theorem emits (diff : r.first ≠ r.second) (legal : Expands Group.limits [] ts v)
    (small : v.length ≤ 131072) (neat : normal ts) :
    Realizes r (asks 0 ts) (values r ts) (anchor r (asks 0 ts)) ∧
      (Search.serialize ts (values r ts)).length = quote r ts := by
  have good := assign diff legal neat
  rw [formula]
  exact ⟨good,(Floor.measured legal good small).symm⟩

end RCompress.Zstd.Backward.Anchor
