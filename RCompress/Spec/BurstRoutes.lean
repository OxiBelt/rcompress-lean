import RCompress.Spec.BurstLocal

namespace RCompress.Brotli.Encode.Optimal.Burst
open Cache

/-- Charge the position-dependent terms plus overflow at the
    saturated slot. The first three push tickets will be added later. -/
inductive Route (m : Config) (p : Rates) (b : Toll) :
    List Item → List Act → Count → Nat → Prop where
  | nil : Route m p b [] [] .zero 0
  | cons {s a ss as t k n e} : a ∈ menu s → Act.rate m p a = some k → Act.over b t a = some e →
      Route m p b ss as t n → Route m p b (s::ss) (a::as) (a.change t) (k+e+n)

def render (f : Pass) (i : Slot) : List Act → List Packet
  | [] => []
  | a::as => a.packet f i :: render f (a.next i) as

variable {m : Config} {p : Rates} {r : Recent} {i : Slot} {ss : List Item}
  {qs : List Packet} {w k n : Nat} {z : Recent} {as : List Act} {t : Count}

theorem toPackets (width : legal w)
    (fit : ∀ s ∈ ss, Feasible w (s.part r.last))
    (ok : Route m p (bill (memo m p r)) ss as t k)
    (fees : rent (bill (memo m p r)) i t = some n) :
    Schedule m.params (view r i) (segment r.last ss) (render (memo m p r) i as) (view r (exitAt i t)) ∧
      Costed m p (render (memo m p r) i as) (k+n) := by
  induction ok generalizing i n with
  | nil =>
    have zero : 0 = n := Option.some.inj fees
    rw [← zero];exact ⟨.nil _,.nil⟩
  | @cons s a ss as t k cost e hit base more rest ih =>
    obtain ⟨valid,later⟩ := List.forall_mem_cons.mp fit
    have split := charge (bill (memo m p r)) i t a
    rw [more,fees] at split
    obtain ⟨h,x,localCost,tail,eq⟩ := plus_iff.mp (show
      plus (a.price (bill (memo m p r)) i) (rent (bill (memo m p r)) (a.next i) t) =
        some (n+e) from split)
    obtain ⟨spell,charged⟩ := stepOK width valid hit base localCost
    obtain ⟨sched,paid⟩ := ih later tail
    have endAt : exitAt i (a.change t) = exitAt (a.next i) t := by
      cases a with
      | hold => rfl
      | push => exact through ..
    rw [endAt,show k+e+cost+n = k+h+(cost+x) by omega]
    exact ⟨.cons spell sched,.cons charged paid⟩

theorem fromPackets (width : legal w)
    (fit : ∀ s ∈ ss, Feasible w (s.part r.last))
    (sched : Schedule m.params (view r i) (segment r.last ss) qs z)
    (paid : Costed m p qs n) :
    ∃ as t k x, Route m p (bill (memo m p r)) ss as t k ∧
      rent (bill (memo m p r)) i t = some x ∧ z = view r (exitAt i t) ∧ k+x ≤ n := by
  induction ss generalizing i qs n with
  | nil =>
    cases sched
    cases paid
    exact ⟨_,_,_,0,.nil,rfl,rfl,Nat.le_refl _⟩
  | cons s ss ih =>
    obtain ⟨valid,later⟩ := List.forall_mem_cons.mp fit
    cases sched with
    | cons head body =>
      cases paid with
      | cons price tail =>
        obtain ⟨a,hit,u,h,base,localCost,low,rfl⟩ := stepCovers width valid head price
        obtain ⟨as,t,k,x,path,billed,final,bound⟩ := ih later body tail
        have split := (charge (bill (memo m p r)) i t a).symm
        rw [localCost,billed] at split
        obtain ⟨y,e,fee,overflow,eq⟩ := plus_iff.mp (show
          plus (rent (bill (memo m p r)) i (a.change t)) (a.over (bill (memo m p r)) t) =
            some (h+x) from split)
        have endAt : exitAt i (a.change t) = exitAt (a.next i) t := by
          cases a with
          | hold => rfl
          | push => exact through ..
        exact ⟨_,_,_,_,.cons hit base overflow path,fee,by rwa [endAt],by omega⟩

end RCompress.Brotli.Encode.Optimal.Burst
