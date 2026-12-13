import RCompress.Spec.Tariff

namespace RCompress.Brotli.Encode.Optimal
open Cache

abbrev Row := Array (Option Answer)

def get (a : Row) (i : Slot) := a[i.val]?.join

def Correct (mode : Config) (p : Rates) (v : Live) (ps : List Phrase) (a : Row) :=
  ∀ i, v.allowed.enabled i → Best mode p (view v.base i) ps (get a i)

def extend (mode : Config) (p : Rates) (v : Live) (part : Phrase)
    (a : Row) (i : Slot) (q : Packet) : Option Answer := do
  let charge ← fare mode p q
  let tail ← get a (destination v.base i part q)
  return ⟨charge+tail.amount,q::tail.packets⟩

def proposals (mode : Config) (p : Rates) (v : Live) (part : Phrase)
    (a : Row) (i : Slot) :=
  (options mode (view v.base i) part).filterMap (extend mode p v part a i)

def step (mode : Config) (p : Rates) (v : Live) (part : Phrase)
    (a : Row) (i : Slot) :=
  (proposals mode p v part a i).minOn? Answer.amount

variable {mode : Config} {p : Rates} {v : Live} {part : Phrase} {ps : List Phrase}
  {a : Row} {i : Slot} {w : Nat} {x : Answer}

theorem realize (width : legal w) (ok : Feasible w part) (live : v.allowed.enabled i)
    (later : Correct mode p (fast v part) ps a)
    (mem : x ∈ proposals mode p v part a i) :
    x.sound mode p (view v.base i) (part::ps) := by
  obtain ⟨q,inside,hit⟩ := List.mem_filterMap.mp mem
  obtain ⟨fee,charged,more⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨tail,found,eq⟩ := Option.bind_eq_some_iff.mp more
  cases eq
  have legal := option_sound width ok inside
  obtain ⟨enabled,eq⟩ := next_slot live legal
  obtain ⟨⟨t,route⟩,cost⟩ := (later _ enabled).sound _ found
  rw [← eq] at route
  exact ⟨⟨t,.cons legal route⟩,.cons charged cost⟩

theorem dominate (width : legal w) (ok : Feasible w part) (live : v.allowed.enabled i)
    (later : Correct mode p (fast v part) ps a)
    (other : x.sound mode p (view v.base i) (part::ps)) :
    ∃ y ∈ proposals mode p v part a i, y.amount ≤ x.amount := by
  cases x with
  | mk price packets =>
    obtain ⟨⟨final,sched⟩,cost⟩ := other
    cases sched with
    | @cons _ t _ _ q _ qs head tail =>
      cases cost with
      | @cons _ _ fee units first rest =>
        obtain ⟨alt,allowed,same,terms⟩ := option_cover width ok head
        have legal := option_sound width ok allowed
        obtain ⟨child,state⟩ := next_slot live legal
        rw [same,state] at tail
        obtain ⟨best,found,le⟩ := (later _ child).cover ⟨units,qs⟩ ⟨⟨final,tail⟩,rest⟩
        refine ⟨⟨fee+best.amount,alt::best.packets⟩,List.mem_filterMap.mpr ⟨_,allowed,?_⟩,
          Nat.add_le_add_left le _⟩
        simp [extend,transfer p terms,first,found]

theorem step_ok (width : legal w) (ok : Feasible w part) (live : v.allowed.enabled i)
    (later : Correct mode p (fast v part) ps a) :
    Best mode p (view v.base i) (part::ps) (step mode p v part a i) := by
  constructor
  · exact fun _ found => realize width ok live later (List.minOn?_mem found)
  · intro x good
    obtain ⟨_,mem,le⟩ := dominate width ok live later good
    exact ⟨_,List.minOn?_eq_some_minOn (List.ne_nil_of_mem mem),
      Nat.le_trans (List.apply_minOn_le_of_mem mem) le⟩

end RCompress.Brotli.Encode.Optimal
