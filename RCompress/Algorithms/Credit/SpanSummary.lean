import RCompress.Reference.Stream

namespace RCompress.LZ.Credit

/-- The minimum input history, maximum distance used, and output
    length form a composable resource summary. -/
structure Span where
  seed : Nat
  reach : Nat
  size : Nat
  deriving Repr,DecidableEq,BEq

def empty : Span := ⟨0,0,0⟩

def thenDo (a b : Span) : Span :=
  ⟨max a.seed (b.seed-a.size),max a.reach b.reach,a.size+b.size⟩

def single : Token → Span
  | .lit _ => ⟨0,0,1⟩
  | .copy d n => ⟨d,d,n⟩

theorem assoc (a b c : Span) : thenDo (thenDo a b) c = thenDo a (thenDo b c) := by
  simp only [thenDo,Span.mk.injEq];omega

@[simp] theorem left (a : Span) : thenDo empty a = a := by simp [thenDo,empty]
@[simp] theorem right (a : Span) : thenDo a empty = a := by simp [thenDo,empty]

def bill (ts : List Token) := ts.foldl (fun s t => thenDo s (single t)) empty

theorem prefixSum (a : Span) (ts : List Token) :
    ts.foldl (fun s t => thenDo s (single t)) a = thenDo a (bill ts) := by
  induction ts generalizing a with
  | nil => simp [bill]
  | cons t ts ih =>
    rw [List.foldl_cons,ih,assoc]
    simp only [bill,List.foldl_cons,left]
    rw [ih (single t)];rfl

theorem cons (t : Token) (ts : List Token) :
    bill (t::ts) = thenDo (single t) (bill ts) := by
  rw [bill,List.foldl_cons,left,prefixSum]

theorem append (a b : List Token) : bill (a++b) = thenDo (bill a) (bill b) := by
  rw [bill,List.foldl_append,prefixSum];rfl

theorem size (t : Token) : (single t).size = t.size := by cases t <;> rfl

end RCompress.LZ.Credit
