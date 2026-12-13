import RCompress.Spec.LZ

namespace RCompress.Brotli.Encode
open LZ

/-- A final insertion is distinct from an insertion followed by a
    real copy. The ignored copy length of a terminal tag is a wire
    choice and is absent from this semantic representation. -/
inductive Phrase where
  | tail (literal : Bytes)
  | back (literal : Bytes) (distance length : Nat)
  deriving Repr, BEq, DecidableEq, Inhabited

def Phrase.literals : Phrase → Bytes
  | .tail xs | .back xs .. => xs

def Phrase.tokens : Phrase → List Token
  | .tail xs => xs.map Token.lit
  | .back xs d k => xs.map Token.lit ++ [.copy d k]

def Phrase.size : Phrase → Nat
  | .tail xs => xs.length
  | .back xs _ k => xs.length+k

def collect (rev : Bytes) : List Token → List Phrase
  | [] => if rev.isEmpty then [] else [.tail rev.reverse]
  | .lit x :: ts => collect (x::rev) ts
  | .copy d k :: ts => .back rev.reverse d k :: collect [] ts

/-- Tail-recursive grouping keeps pending literals and completed
    commands in reverse order until their next use. -/
def batch (rev : Bytes) : List Token → List Phrase → List Phrase
  | [], acc => if rev.isEmpty then acc.reverse else (Phrase.tail rev.reverse::acc).reverse
  | .lit x :: ts, acc => batch (x::rev) ts acc
  | .copy d n :: ts, acc => batch [] ts (.back rev.reverse d n::acc)

def group (rev : Bytes) (ts : List Token) := batch rev ts []

theorem batch_ok (rev : Bytes) (ts : List Token) (acc : List Phrase) :
    batch rev ts acc = acc.reverse ++ collect rev ts := by
  induction ts generalizing rev acc with
  | nil => cases rev <;> simp [batch,collect]
  | cons t ts ih => cases t <;> simp [batch,collect,ih]

@[csimp] theorem grouped : collect = group := by
  funext rev ts
  simp [group,batch_ok]

def phrases (ts : List Token) := collect [] ts

inductive Meaning (p : Limits) : Bytes → List Phrase → Bytes → Prop where
  | nil (h) : Meaning p h [] []
  | literals {h xs} : 0 < xs.length → Meaning p h [.tail xs] xs
  | copy {h xs d n block ps ys} :
    Range p d n → block.length = n → Copy (h ++ xs) d block →
    Meaning p (h ++ xs ++ block) ps ys → Meaning p h (.back xs d n :: ps) (xs ++ (block ++ ys))

variable {p : Limits} {h xs extra : Bytes} {ts : List Token} {ps : List Phrase}

theorem restored (rev : Bytes) (ts : List Token) :
    (collect rev ts).flatMap Phrase.tokens = rev.reverse.map Token.lit ++ ts := by
  induction ts generalizing rev with
  | nil => cases rev <;> simp [collect,Phrase.tokens]
  | cons t ts ih =>
    cases t <;> simp [collect,Phrase.tokens,ih]

theorem invert (ts : List Token) : (phrases ts).flatMap Phrase.tokens = ts := by
  simpa [phrases] using restored [] ts

theorem gathered (rev : Bytes) (valid : Expands p (h ++ rev.reverse) ts xs) :
    Meaning p h (collect rev ts) (rev.reverse ++ xs) := by
  induction ts generalizing rev h xs with
  | nil =>
    rw [expands_nil.mp valid,List.append_nil,collect]
    split
    next empty =>
      have emptyList := List.isEmpty_iff.mp empty
      subst rev;exact .nil _
    next live => exact .literals (by simpa using List.length_pos_iff.mpr (mt List.isEmpty_iff.mpr live))
  | cons token ts ih =>
    obtain ⟨first,rest,head,tail,rfl⟩ := expands_cons.mp valid
    cases token with
    | lit b =>
      have eq : first = [b] := head
      subst first
      rw [collect]
      have child := ih (h := h) (xs := rest) (b::rev) (by simpa using tail)
      simpa using child
    | copy d n =>
      obtain ⟨range,length,spec⟩ := head
      rw [collect]
      refine .copy range length spec ?_
      simpa using ih (h := h ++ rev.reverse ++ first) (xs := rest) [] (by simpa using tail)

theorem converted (valid : Expands p h ts xs) : Meaning p h (phrases ts) xs := by
  simpa [phrases] using gathered (p := p) (h := h) (ts := ts) (xs := xs) [] (by simpa using valid)

theorem prepend (front : Bytes) (valid : Expands p (h ++ front) ts xs) :
    Expands p h (front.map Token.lit ++ ts) (front ++ xs) := by
  induction front generalizing h with
  | nil => simpa using valid
  | cons x tail ih =>
    exact .cons (first := [x]) (rest := tail ++ xs) rfl
      (ih (h := h++[x]) (by simpa using valid))

theorem Meaning.replay (ok : Meaning p h ps xs) : Expands p h (ps.flatMap Phrase.tokens) xs := by
  induction ok with
  | nil => exact .nil _
  | literals => simpa [Phrase.tokens] using LZ.literals _ _ _
  | copy range len spec _ ih =>
    simp only [List.flatMap_cons,Phrase.tokens,List.append_assoc,List.singleton_append]
    exact prepend _ (.cons ⟨range,len,spec⟩ ih)

theorem preserves : Meaning p h (phrases ts) xs ↔ Expands p h ts xs := by
  refine ⟨fun h => ?_,converted⟩
  simpa [invert] using h.replay

theorem Meaning.cost (ok : Meaning p h ps xs) :
    (ps.map Phrase.size).sum = xs.length ∧ ps.length ≤ xs.length := by
  induction ok with
  | nil => exact ⟨rfl,Nat.le_refl _⟩
  | literals pos => exact ⟨by simp [Phrase.size],pos⟩
  | copy range len _ _ ih =>
    simp only [List.length_append,List.length_cons,List.map_cons,List.sum_cons,Phrase.size]
    have := range.2.1
    omega

end RCompress.Brotli.Encode
