import RCompress.Formats.Zstd.Reverse.BoundaryPair

namespace RCompress.Zstd.Backward
open LZ

/-- How the zero-literal constraint is derived from the positive case. -/
inductive Link where
  | same
  | firstPair
  | lastPair
  | minus
  deriving Repr, BEq, DecidableEq, Inhabited

def link (v : Nat) :=
  if v = 1 then Link.firstPair else if v = 2 then .lastPair
  else if v = 3 then .minus else .same

def derive (q : Cube) : Link → Need
  | .same => some q
  | .firstPair => some ⟨q.second,q.first,q.third⟩
  | .lastPair => some ⟨q.first,q.third,q.second⟩
  | .minus => do
    let d ← q.third
    if 0 < d ∧ fits q.first (d+1) then some ⟨some (d+1),q.second,none⟩ else none

/-- Bottom uses no live pattern. -/
abbrev Packed := Option (Cube × Link)

def expand : Packed → Boundary
  | none => Boundary.closed
  | some (q,k) => ⟨derive q k,some q⟩

def annotate (q : Need) (k : Link) : Packed := q.map (·,k)

theorem split (q : Need) (v d : Nat) :
    pull 0 d v q = (pull 1 d v q).bind (fun a => derive a (link v)) := by
  cases q with
  | none =>
    have impossible (p : Nat) : pull p d v none = none := by
      cases h : select p d v <;> simp [pull,h]
    rw [impossible,impossible];rfl
  | some q =>
    by_cases a : v = 1
    · subst v
      by_cases ok : fits q.first d <;> simp [pull,select,Move.pull,ok,derive,link]
    by_cases b : v = 2
    · subst v
      by_cases ok : fits q.first d <;> simp [pull,select,Move.pull,ok,derive,link]
    by_cases c : v = 3
    · subst v
      by_cases ok : fits q.first d <;> simp [pull,select,Move.pull,ok,derive,link]
    by_cases e : v = d+3
    · have code : link v = .same := by simp [link,a,b,c]
      have yes (l : Nat) : select l d v = some .push := by
        rw [select,ite_eq_right a,ite_eq_right b,ite_eq_right c,ite_eq_left e]
      simp [pull,yes,code,derive]
    · simp [pull,select,a,b,c,e]

def earlier (t : Token) (v : Nat) (q : Boundary) : Packed :=
  match t with
  | .lit _ => if v = 0 then annotate q.afterLiteral .same else none
  | .copy d _ => annotate (pull 1 d v q.fresh) (link v)

theorem view (q : Need) (k : Link) :
    expand (annotate q k) = ⟨q.bind (fun a => derive a k),q⟩ := by cases q <;> rfl

theorem rebuilt (t : Token) (v : Nat) (q : Boundary) :
    expand (earlier t v q) = q.prepend t v := by
  cases t with
  | lit b =>
    rw [earlier,Boundary.prepend]
    split
    · cases e : q.afterLiteral <;> rfl
    · rfl
  | copy d n =>
    rw [earlier,view,Boundary.prepend,split]

theorem nonempty (q : Packed) : (expand q).live = q.isSome := by
  cases q with
  | none => rfl
  | some r => simp [expand,Boundary.live]

theorem possible {q : Packed} : q.isSome ↔ ∃ n r, (expand q).Holds n r := by
  rw [← nonempty,Boundary.possible]

end RCompress.Zstd.Backward
