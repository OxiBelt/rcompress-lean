import RCompress.Formats.Container.TradeStream

namespace RCompress.Container.Placement.Trade
namespace Sweep

abbrev Key := Site → Cost

def Rising (f : Key) (xs : List Site) :=
  xs.Pairwise (fun a b => Before (f a) (f b) ∧ (f a).queue ≤ (f b).queue)

def Loses (f : Key) (xs : List Site) (a : Site) := ∃ b ∈ xs, Beats (f b) (f a)

def veto (f : Key) (xs : List Site) (a : Site) :=
  xs.any (fun b => decide (Beats (f b) (f a)))

def oracle (f : Key) (all xs : List Site) := xs.filter (fun a => !(veto f all a))

structure Outcome where
  suffixBest : Best
  retained : List Site

/-- As each candidate enters, advance the other list and insert
    the candidate into the running minimum. As the stack unwinds,
    compare to the queue-first minimum in the remaining suffix. -/
def select (f : Key) (q : Pool) : List Site → Outcome
  | [] => ⟨none,[]⟩
  | a::xs =>
    let x := f a
    let admitted := q.expose x
    let rest := select f (admitted.insert x) xs
    let blocked := cheaper admitted.best x || cheaper rest.suffixBest (later x)
    ⟨pick rest.suffixBest (later x),
      if blocked then rest.retained else a::rest.retained⟩

structure Ready (f : Key) (all xs : List Site) (q : Pool) : Prop where
  sorted : q.Sorted
  complete : ∀ a ∈ xs, (q.Threat (f a) ∨ Loses f xs a) ↔ Loses f all a

theorem veto_iff (f : Key) (xs : List Site) (a : Site) : veto f xs a ↔ Loses f xs a := by
  simp [veto,Loses]

theorem losses (f : Key) (xs : List Site) (a b : Site) :
    Loses f (a::xs) b ↔ Beats (f a) (f b) ∨ Loses f xs b := by simp [Loses]

theorem suffix (f : Key) (q : Pool) (xs : List Site) (v : Cost) :
    cheaper (select f q xs).suffixBest v ↔ ∃ b ∈ xs, Less (later (f b)) v := by
  induction xs generalizing q with
  | nil => simp [select,cheaper]
  | cons a xs ih =>
    simp only [select,cheaper_add,ih]
    simp [or_comm]

end Sweep
end RCompress.Container.Placement.Trade

namespace RCompress.Container.Placement.Trade.Sweep

variable {f : Key} {q : Pool} {xs all : List Site} {a : Site}

theorem advance (valid : Ready f all (a::xs) q) (order : Rising f (a::xs)) :
    Ready f all xs ((q.expose (f a)).insert (f a)) := by
  refine ⟨Pool.stable valid.sorted _,?_⟩
  intro b h
  obtain ⟨before,up⟩ := (List.pairwise_cons.mp order).1 b h
  rw [Pool.advance q before up, or_assoc, ← losses]
  exact valid.complete b (List.mem_cons_of_mem a h)

theorem decide_head (valid : Ready f all (a::xs) q) (order : Rising f (a::xs)) (v : Pool) :
    (cheaper (q.expose (f a)).best (f a) ||
      cheaper (select f v xs).suffixBest (later (f a))) = veto f all a := by
  apply Bool.eq_iff_iff.mpr
  rw [Bool.or_eq_true,Pool.resolve valid.sorted,suffix,veto_iff,← valid.complete _ List.mem_cons_self,
    losses,iff_false_intro (irreflexive (f a)),false_or]
  apply or_congr_right
  apply exists_congr
  intro b
  apply and_congr_right
  intro h
  obtain ⟨before,up⟩ := (List.pairwise_cons.mp order).1 _ h
  exact (later_test before up).symm

theorem correct (valid : Ready f all xs q) (order : Rising f xs) :
    (select f q xs).retained = oracle f all xs := by
  induction xs generalizing q with
  | nil => rfl
  | cons a xs ih =>
    have tail := ih (advance valid order) (List.pairwise_cons.mp order).2
    simp only [select,decide_head valid order,tail,oracle,List.filter_cons]
    cases veto f all a <;> rfl

end RCompress.Container.Placement.Trade.Sweep

namespace RCompress.Container.Placement.Trade.Sweep

def compareWith (f : Key) (xs ys : List Site) :=
  (select f ⟨none,ys.map f⟩ xs).retained

theorem empty (f : Key) (xs : List Site) : Ready f xs xs ⟨none,[]⟩ := by
  constructor
  · exact List.Pairwise.nil
  · intro a _
    simp [Pool.Threat,Pool.Pending,cheaper]

theorem alone {f : Key} {xs : List Site} (order : Rising f xs) :
    compareWith f xs [] = oracle f xs xs :=
  correct (empty _ _) order

theorem against {f : Key} {xs ys : List Site} (order : Rising f xs)
    (byQueue : ys.Pairwise (fun a b => (f a).queue ≤ (f b).queue))
    (aligned : ∀ b ∈ ys, ∀ a ∈ xs, Before (f b) (f a)) :
    compareWith f xs ys = oracle f (ys++xs) xs := by
  apply correct _ order
  constructor
  · exact List.pairwise_map.mpr byQueue
  · intro a ha
    have hold : Pool.Pending (ys.map f) (f a) ↔ Loses f ys a := by
      constructor
      · rintro ⟨x,mem,weight,good⟩
        obtain ⟨b,h,rfl⟩ := List.mem_map.mp mem
        exact ⟨b,h,(earlier_test (aligned b h a ha)).mpr ⟨weight,good⟩⟩
      · rintro ⟨b,h,hit⟩
        exact ⟨_,List.mem_map_of_mem h,(earlier_test (aligned b h a ha)).mp hit⟩
    simp only [Pool.Threat,hold,cheaper,Option.any_none,Bool.false_eq_true,false_or,Loses,
      List.mem_append]
    grind

end RCompress.Container.Placement.Trade.Sweep
