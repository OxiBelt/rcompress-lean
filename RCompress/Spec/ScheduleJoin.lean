import RCompress.Algorithms.RecentFold

namespace RCompress.Brotli.Encode

variable {p : Distances} {r s t : Recent} {x y : List Phrase} {a b qs : List Packet}

theorem Schedule.append (first : Schedule p r x a s) (later : Schedule p s y b t) :
    Schedule p r (x++y) (a++b) t := by
  induction first with
  | nil => exact later
  | cons one _ ih => exact .cons one (ih later)

theorem Schedule.split (sched : Schedule p r (x++y) qs t) :
    ∃ a b s, qs = a++b ∧ Schedule p r x a s ∧ Schedule p s y b t := by
  induction x generalizing r qs with
  | nil => exact ⟨[],qs,r,rfl,.nil _,sched⟩
  | cons part ps ih =>
    rw [List.cons_append] at sched
    cases sched with
    | cons one more =>
      obtain ⟨left,right,mid,rfl,first,later⟩ := ih more
      exact ⟨_::left,right,mid,rfl,.cons one first,later⟩

namespace Optimal
variable {mode : Config} {fees : Rates} {k n : Nat} {left right : Option Answer}

def Boundary (mode : Config) (r : Recent) (ps : List Phrase) (t : Recent) :=
  ∀ qs s, Schedule mode.params r ps qs s → s = t

theorem Costed.append (first : Costed mode fees a k) (second : Costed mode fees b n) :
    Costed mode fees (a++b) (k+n) := by
  induction first with
  | nil => simpa using second
  | cons one more ih => rw [Nat.add_assoc];exact .cons one ih

theorem Costed.split (paid : Costed mode fees (a++b) n) :
    ∃ l r, n = l+r ∧ Costed mode fees a l ∧ Costed mode fees b r := by
  induction a generalizing n with
  | nil => exact ⟨0,n,(Nat.zero_add _).symm,.nil,paid⟩
  | cons q qs ih =>
    rw [List.cons_append] at paid
    cases paid with
    | cons first rest =>
      obtain ⟨l,r,rfl,a,b⟩ := ih rest
      exact ⟨_,r,(Nat.add_assoc ..).symm,.cons first a,b⟩

def Answer.plus (a b : Answer) := Answer.mk (a.amount+b.amount) (a.packets++b.packets)
def join (a b : Option Answer) := do return (← a).plus (← b)

theorem compose (front : Best mode fees r x left) (endAt : Boundary mode r x s)
    (back : Best mode fees s y right) : Best mode fees r (x++y) (join left right) := by
  constructor
  · intro a hit
    obtain ⟨l,one,more⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨z,two,done⟩ := Option.bind_eq_some_iff.mp more
    cases done
    obtain ⟨⟨mid,first⟩,lo⟩ := front.sound _ one
    obtain ⟨⟨t,next⟩,hi⟩ := back.sound _ two
    rw [endAt _ _ first] at first
    exact ⟨⟨t,first.append next⟩,lo.append hi⟩
  · rintro ⟨units,packets⟩ ⟨⟨last,sched⟩,paid⟩
    dsimp only at sched paid
    obtain ⟨a,b,mid,rfl,first,next⟩ := sched.split
    obtain ⟨l,z,rfl,lo,hi⟩ := paid.split
    rw [endAt _ _ first] at next
    obtain ⟨u,found,cheap⟩ := front.cover ⟨l,a⟩ ⟨⟨_,first⟩,lo⟩
    obtain ⟨v,yes,after⟩ := back.cover ⟨z,b⟩ ⟨⟨_,next⟩,hi⟩
    exact ⟨u.plus v,by simp [join,found,yes],Nat.add_le_add cheap after⟩

end Optimal
end RCompress.Brotli.Encode
