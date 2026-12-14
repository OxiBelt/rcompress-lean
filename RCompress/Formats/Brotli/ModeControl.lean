import RCompress.Cost.ModeRange

namespace RCompress.Brotli.Bridge
open Wire

structure Control where
  categories : Categories
  layout : Layout
  arity : Nat
  modes : Array Nat
  litMap : Array Nat
  distMap : Array Nat
  literals : Array Code
  commands : Array Code

def Control.build (h : Control) (large : Bool) (books : List Code) : Coding :=
  ⟨h.layout.params large,h.modes,h.litMap,h.distMap,h.literals,h.commands,books.toArray⟩

/-- Everything before the list of distance prefix codes has a
    mode-independent grammar. -/
def control : Grammar Control := do
  let l ← category
  let i ← category
  let d ← category
  let post ← Grammar.field 2
  let direct ← Grammar.field 4
  let modes ← Grammar.fields 2 l.size
  let nl ← small
  let lm ← contextMap (64*l.size) nl
  let nd ← small
  let dm ← contextMap (4*d.size) nd
  let lit ← Grammar.many (prefixCode 256) nl
  let commands ← Grammar.many (prefixCode 704) i.size
  return ⟨⟨l,i,d⟩,⟨post,direct⟩,nd,modes.toArray,lm,dm,lit.toArray,commands.toArray⟩

theorem control_ok {xs rest : Bits} {h : Control} (read : control.run xs = some (h,rest)) :
    h.layout.Valid ∧ 1 ≤ h.arity ∧ h.arity ≤ 256 := by
  simp only [control,Grammar.run_bind,Grammar.run_field,Option.bind_eq_some_iff,
    Prod.exists,Grammar.run_pure,Option.some.injEq,Prod.mk.injEq] at read
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,p,_,_,q,_,_,_,_,_,_,_,_,_,_,_,nd,_,_,_,_,_,_,_,_,_,rfl,_⟩ := read
  exact ⟨⟨(readLow_iff.mp p).1,(readLow_iff.mp q).1⟩,small_bounds nd⟩

theorem join {α β γ : Type} (a : Grammar α) (b : α → Grammar β) (f : β → Grammar γ) :
    (a >>= b) >>= f = a >>= (fun x => b x >>= f) := by
  apply Bounded.sameGrammar
  intro xs
  simp only [Grammar.run_bind,Option.bind_assoc]

theorem feed {α β : Type} (x : α) (f : α → Grammar β) :
    (pure x >>= f) = f x := Bounded.sameGrammar (fun _ => rfl)

def finish (b : Bool) (h : Control) : Grammar (Categories × Coding) := do
  let books ← Grammar.many (prefixCode (h.layout.count b)) h.arity
  if books.all (distanceBookOK (h.layout.params b)) then return (h.categories,h.build b books)
  else Grammar.reject

theorem factor (b : Bool) : coding b = control >>= finish b := by
  unfold control coding
  simp only [join,feed]
  rfl

variable {h : Control} {bs rest : Bits} {out : Categories × Coding}

theorem factor_iff (b : Bool) :
    (coding b).run bs = some (out,rest) ↔
    ∃ h mid cs, control.run bs = some (h,mid) ∧
      (Grammar.many (prefixCode (h.layout.count b)) h.arity).run mid = some (cs,rest) ∧
      cs.all (distanceBookOK (h.layout.params b)) ∧ out = (h.categories,h.build b cs) := by
  rw [factor,Grammar.run_bind]
  simp only [finish,Grammar.run_bind,Option.bind_eq_some_iff,Prod.exists]
  constructor
  · rintro ⟨h,mid,first,cs,r,books,done⟩
    split at done
    · cases done; exact ⟨_,_,_,first,books,by assumption,rfl⟩
    · contradiction
  · rintro ⟨h,mid,cs,first,books,ok,rfl⟩
    exact ⟨_,_,first,_,_,books,by rw [ite_eq_left ok]; rfl⟩

end RCompress.Brotli.Bridge
