import RCompress.Spec.ZstdBits

namespace RCompress.Zstd.Joined

open RCompress.Zstd.Quotient RCompress.Zstd.Seq Wire

/-- Only the literal count is unfinished. The literal state is
    the successor class and the match state is the new class. -/
inductive Late where
  | raw
  | pending (literal matchClass count : Nat) (last : Bool)
  deriving Repr, BEq, DecidableEq, Inhabited

def Late.done : Late → Bool
  | .raw => true
  | .pending .. => false

def Late.more : Late → Late
  | .raw => .raw
  | .pending l m n last => .pending l m (n+1) last

def Late.resolve (p : Nat) : Late → Class × Nat
  | .raw => (project zero,0)
  | .pending l m n last =>
    let k := n+p
    let x := atCell ll l (Band.find k litBands)
    (⟨x.1,m⟩,(Band.selected litBands k).width + if last then 0 else x.2)

def takeMatch (s : Class) (last : Bool) (offset len : Nat) : Late × Nat :=
  let x := atCell ml s.ml (Band.find len matchBands)
  let updates := if last then 0 else x.2 + updateBits offset.log2
  (.pending s.ll x.1 0 last,offset.log2 + (Band.selected matchBands len).width + updates)

theorem more (s : Late) (p : Nat) :
    s.more.resolve p = s.resolve (p+1) := by
  cases s with
  | raw => rfl
  | pending l m n b =>
    simp only [Late.more,Late.resolve,show n+1+p = n+(p+1) by omega]

theorem stays (s : Late) : s.more.done = s.done := by cases s <;> rfl

theorem delayed (s : Summary) (p offset len : Nat) :
    let head := takeMatch s.state (s.count == 0) offset len
    let close := head.1.resolve p
    prepend ⟨p,offset,len⟩ s =
      ⟨close.1,head.2 + close.2 + s.bits,s.count+1⟩ := by
  simp only [takeMatch,prepend,applySymbols,codes,extra,Late.resolve,
    Nat.zero_add,beq_iff_eq,Summary.mk.injEq,true_and,and_true]
  split <;> omega

end RCompress.Zstd.Joined
