import RCompress.Core.Bytes

/-!
Byte grammars with an exact consumed-size cursor. Length-delimited
children and retained header spellings need no suffix-length scans.
The relation describes an isolated finite word. The evaluator includes
a residual input, the byte count and a proof relating all three.
-/
namespace RCompress.Wire

structure ByteGrammar (α : Type) where
  accepts : α → Bytes → Prop
  run : Bytes → Option (α × Nat × Bytes)
  correct : ∀ xs x n tail, run xs = some (x,n,tail) ↔
    ∃ front, accepts x front ∧ front.length = n ∧ xs = front ++ tail

namespace ByteGrammar

variable {α β : Type} {x : α} {y : β} {g : ByteGrammar α} {f : α → ByteGrammar β}
  {xs ys tail : Bytes} {n : Nat}

theorem run_iff : g.run xs = some (x,n,tail) ↔
    ∃ front, g.accepts x front ∧ front.length = n ∧ xs = front ++ tail := g.correct ..

theorem emit (h : g.accepts x xs) (r : Bytes) :
    g.run (xs ++ r) = some (x,xs.length,r) := run_iff.mpr ⟨_,h,rfl,rfl⟩

theorem consumed (hit : g.run xs = some (x,n,tail)) : n + tail.length = xs.length := by
  obtain ⟨_,_,rfl,rfl⟩ := run_iff.mp hit
  exact List.length_append.symm

theorem unique {x' : α} (left : g.accepts x xs) (right : g.accepts x' xs) : x = x' := by
  have eq := (emit left []).symm.trans (emit right [])
  exact (Prod.mk.inj (Option.some.inj eq)).1

def all (p : ByteGrammar α) (xs : Bytes) : Option α := do
  let (a,_,r) ← p.run xs
  if r.isEmpty then some a else none

@[simp] theorem all_iff : g.all xs = some x ↔ g.accepts x xs := by
  constructor
  · intro e
    obtain ⟨⟨v,_,r⟩,a,b⟩ := Option.bind_eq_some_iff.mp e
    dsimp only at b
    split at b
    next empty =>
      cases b
      obtain ⟨_,h,_,rfl⟩ := run_iff.mp a
      simpa [List.isEmpty_iff.mp empty] using h
    next => contradiction
  · intro h
    have e := emit h []
    rw [List.append_nil] at e
    simp [all,e]

def pureWord (x : α) : ByteGrammar α where
  accepts y bs := y = x ∧ bs = []
  run bs := some (x,0,bs)
  correct := by
    intro bs y n tail
    simp [eq_comm,and_assoc]

def bindWord (p : ByteGrammar α) (q : α → ByteGrammar β) : ByteGrammar β where
  accepts y bs := ∃ x a b, p.accepts x a ∧ (q x).accepts y b ∧ bs = a ++ b
  run bs := do
    let (x,n,r) ← p.run bs
    let (y,m,s) ← (q x).run r
    return (y,n+m,s)
  correct := by
    intro bs y k r
    constructor
    · intro ok
      obtain ⟨⟨x,n,s⟩,one,sub⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨⟨_,m,_⟩,two,eq⟩ := Option.bind_eq_some_iff.mp sub
      cases eq
      obtain ⟨a,h,rfl,rfl⟩ := run_iff.mp one
      obtain ⟨b,v,rfl,rfl⟩ := run_iff.mp two
      exact ⟨_,⟨_,_,_,h,v,rfl⟩,List.length_append,(List.append_assoc ..).symm⟩
    · rintro ⟨_,⟨_,_,_,h,v,rfl⟩,rfl,rfl⟩
      rw [List.append_assoc,List.length_append,emit h]
      simp only [Option.bind_eq_bind,Option.bind_some,emit v,Option.pure_def]

instance : Monad ByteGrammar where
  pure := pureWord
  bind := bindWord

@[simp] theorem run_pure (x : α) (xs : Bytes) :
    (pure x : ByteGrammar α).run xs = some (x,0,xs) := rfl

@[simp] theorem run_bind (p : ByteGrammar α) (q : α → ByteGrammar β) (xs : Bytes) :
    (p >>= q).run xs = (do
      let (x,n,r) ← p.run xs
      let (y,m,s) ← (q x).run r
      return (y,n+m,s)) := rfl

theorem compose (a : g.accepts x xs) (b : (f x).accepts y ys) :
    (g >>= f).accepts y (xs ++ ys) := ⟨_,_,_,a,b,rfl⟩

theorem finish (a : g.accepts x xs) (b : (f x).accepts y []) :
    (g >>= f).accepts y xs := by simpa using compose a b

theorem pure_ok (x : α) : (pure x : ByteGrammar α).accepts x [] := ⟨rfl,rfl⟩

def reject : ByteGrammar α where
  accepts _ _ := False
  run _ := none
  correct := by intros;simp

def requireSome (v : Option α) : ByteGrammar α := match v with
  | none => reject
  | some a => pure a

def check (p : Prop) [Decidable p] : ByteGrammar Unit := if p then pure () else reject

@[simp] theorem check_iff {p : Prop} [Decidable p] :
    (check p).accepts () xs ↔ p ∧ xs = [] := by
  unfold check
  split <;> simp_all [reject,show (pure () : ByteGrammar Unit) = pureWord () from rfl,pureWord]

def byte : ByteGrammar UInt8 where
  accepts b xs := xs = [b]
  run
    | [] => none
    | b::r => some (b,1,r)
  correct := by intro bs y n tail; cases bs <;> simp <;> grind

def u8 : ByteGrammar Nat where
  accepts x xs := x < 256 ∧ xs = [UInt8.ofNat x]
  run
    | [] => none
    | b::r => some (b.toNat,1,r)
  correct := by
    intro bs x n tail
    cases bs with
    | nil => simp
    | cons b r =>
      simp only [Option.some.injEq,Prod.mk.injEq]
      constructor
      · rintro ⟨rfl,rfl,rfl⟩
        exact ⟨_,⟨b.toNat_lt,rfl⟩,rfl,by simp⟩
      · rintro ⟨_,⟨le,rfl⟩,rfl,e⟩
        obtain ⟨rfl,rfl⟩ := List.cons.inj e
        exact ⟨by rw [UInt8.toNat_ofNat',Nat.mod_eq_of_lt le],rfl,rfl⟩

def take (n : Nat) : ByteGrammar Bytes where
  accepts ys x := ys.length = n ∧ x = ys
  run xs := (cut n xs).map fun (a,r) => (a,n,r)
  correct := by
    intro bs y k tail
    simp only [Option.map_eq_some_iff,Prod.exists,cut_iff,Prod.mk.injEq]
    grind

def le (w : Nat) : ByteGrammar Nat where
  accepts := LEField w
  run xs := (readLittle w xs).map fun (x,r) => (x,w,r)
  correct := by
    intro bs y k tail
    simp only [Option.map_eq_some_iff,Prod.exists,readLittle_iff,Prod.mk.injEq,leField_iff]
    constructor
    · rintro ⟨_,_,⟨fit,rfl⟩,rfl,rfl,rfl⟩
      exact ⟨_,⟨fit,rfl⟩,little_length ..,rfl⟩
    · rintro ⟨_,⟨fit,rfl⟩,rfl,rfl⟩
      exact ⟨_,_,⟨fit,rfl⟩,rfl,(little_length ..).symm,rfl⟩

def magic (word : Bytes) : ByteGrammar Unit := do
  let actual ← take word.length
  check (actual = word)

theorem magic_accept (word : Bytes) : (magic word).accepts () word :=
  finish (x := word) ⟨rfl,rfl⟩ (check_iff.mpr ⟨rfl,rfl⟩)

def capture (p : ByteGrammar α) : ByteGrammar (α × Bytes) where
  accepts x bs := p.accepts x.1 bs ∧ x.2 = bs
  run xs := (p.run xs).map fun (v,n,r) => ((v,xs.take n),n,r)
  correct := by
    rintro bs ⟨v,raw⟩ n r
    constructor
    · intro e
      obtain ⟨⟨_,_,_⟩,hit,e⟩ := Option.map_eq_some_iff.mp e
      cases e
      obtain ⟨a,h,rfl,rfl⟩ := run_iff.mp hit
      exact ⟨_,⟨h,List.take_left⟩,rfl,rfl⟩
    · rintro ⟨_,⟨h,e⟩,rfl,rfl⟩
      dsimp only at h e
      subst raw
      simp [emit h]

def bounded (w : Nat) (p : ByteGrammar α) : ByteGrammar α := do
  let a ← take w
  requireSome (p.all a)

theorem bounded_iff : (bounded n g).accepts x xs ↔ xs.length = n ∧ g.accepts x xs := by
  constructor
  · rintro ⟨_,_,_,⟨len,rfl⟩,p,rfl⟩
    simp only [requireSome] at p
    split at p
    next => contradiction
    next got =>
      obtain ⟨rfl,rfl⟩ := p
      simpa using And.intro len (all_iff.mp got)
  · rintro ⟨len,h⟩
    apply finish (x := xs) (g := take n) ⟨len,rfl⟩
    simp only [requireSome,all_iff.mpr h]
    exact pure_ok _

end ByteGrammar
end RCompress.Wire
