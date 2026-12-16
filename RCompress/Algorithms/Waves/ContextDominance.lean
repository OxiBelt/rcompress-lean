import RCompress.Algorithms.Waves.FilteredTable

namespace RCompress.LZ.Wave.Joint

variable {σ τ : Type} (g : Tariff σ τ) (a : Graph) (w cap : Nat)

/-- A position-dependent order need only simulate legal transitions
    on viable rows. The generated tag and coding state may change. -/
structure Relax where
  order : Nat → Preference (Row σ τ)
  same : ∀ i x y, Row.le x y → (order i).le x y
  earlier : ∀ i t, a.Allowed i t → ∀ x y,
    Viable g a w cap (i+t.size) x → Viable g a w cap (i+t.size) y →
    (order (i+t.size)).le x y → ∀ r ∈ g.offers t y.code.state,
    ∃ o ∈ g.offers t x.code.state,
      (order i).le (Row.prepend w cap t x o) (Row.prepend w cap t y r)
  close : ∀ i x y, (order i).le x y →
    ∀ p, g.close y.code = some p →
    ∃ q, g.close x.code = some q ∧ q ≤ p ∧ x.back.price ≤ y.back.price

namespace Relax

variable {g : Tariff σ τ} {a : Graph} {w cap i : Nat}
    (r : Relax g a w cap) (sel : Selector g a w cap)

def Ready (i : Nat) (read : Lookup σ τ) :=
  ∀ t ∈ sel.edges i, (r.order (i+t.size)).Frontier
    (Viable g a w cap (i+t.size)) (read (i+t.size))

def next (i : Nat) (read : Lookup σ τ) :=
  if i < a.input.size then (r.order i).prune (sel.expand i read)
  else [Row.empty g]

variable {read : Lookup σ τ}

theorem step (wide : 0 < w) (ready : r.Ready sel i read) :
    (r.order i).Frontier (Viable g a w cap i) (r.next sel i read) := by
  rw [next]
  split
  next live =>
    apply Preference.prune_ok
    · intro x hit
      obtain ⟨t,seen,mem⟩ := List.mem_flatMap.mp hit
      obtain ⟨fits,y,inside,o,yes,rfl⟩ := proposal.mp mem
      exact Joint.next (sel.allowed i t seen).1 fits ((ready t seen).valid y inside) yes
    intro x ok
    obtain ⟨t,edge,fit,y,prior,o,offer,rfl⟩ := unfoldRow live ok
    obtain ⟨u,hit,rep⟩ := sel.covers i t edge fit
    obtain ⟨legal,room⟩ := sel.allowed i u hit
    have right := ready u hit
    obtain ⟨v,can,first⟩ := rep.extend (prior.good wide) offer
    rw [← rep.size] at prior
    obtain ⟨z,mem,le⟩ := right.covers y prior
    obtain ⟨p,yes,second⟩ := r.earlier i u legal _ _ (right.valid _ mem) prior le v can
    exact ⟨_,List.mem_flatMap.mpr ⟨u,hit,proposal.mpr ⟨room,z,mem,p,yes,rfl⟩⟩,
      (r.order i).trans second (r.same i _ _ first)⟩
  next stop =>
    have endAt := Nat.le_of_not_gt stop
    refine ⟨?_,?_,by simp⟩
    · intro x hit
      obtain rfl := List.mem_singleton.mp hit
      exact base endAt
    · intro x ok
      rw [done endAt ok]
      exact ⟨_,List.mem_singleton.mpr rfl,(r.order i).refl _⟩

end Relax
end RCompress.LZ.Wave.Joint

namespace RCompress.LZ.Wave.Joint.Relax
open Direct

variable {σ τ : Type} {g : Tariff σ τ} {a : Graph} {w cap i : Nat}
    (r : Relax g a w cap) {xs : List (Row σ τ)}

theorem recover (wide : 0 < w) (front : (r.order i).Frontier (Viable g a w cap i) xs) :
    Answer g (a.Route i) w cap (finish g xs) := by
  apply Answer.prune
  · intro x hit
    obtain ⟨y,mem,eq⟩ := List.mem_filterMap.mp hit
    exact Joint.replay (sound a i) wide (front.valid _ mem) eq
  · rintro q ⟨ts,route,⟨code,valid,fee⟩,ops,prog,tasks,yes,count⟩
    let y : Row σ τ := ⟨ts,code,Back.priceOf w cap ts⟩
    obtain ⟨x,hit,le⟩ := front.covers y ⟨route,prog.required_le,valid,rfl⟩
    obtain ⟨p,closed,low,cost⟩ := r.close i x y le q.1 fee
    have bound : y.back.price ≤ q.2 := by
      have src := sound a i ts route
      change (Back.priceOf w cap ts).price ≤ _
      rw [Back.price_eq wide src,← count]
      exact Period.cheapest src wide prog yes
    exact ⟨⟨x.tokens,x.code,(p,x.back.price)⟩,List.mem_filterMap.mpr
      ⟨x,hit,by rw [Joint.close,closed,Option.map_some]⟩,low,Nat.le_trans cost bound⟩

theorem sameKey [DecidableEq σ] (i : Nat)
    (front : (Row.order σ τ).Frontier (Viable g a w cap i) xs) :
    (r.order i).Frontier (Viable g a w cap i) ((r.order i).prune xs) :=
  (r.order i).prune_ok front.valid (fun y h => by
    obtain ⟨x,mem,le⟩ := front.covers y h
    exact ⟨x,mem,r.same _ _ _ le⟩)

end RCompress.LZ.Wave.Joint.Relax

namespace RCompress.LZ.Wave.Joint.Relax

variable {σ τ : Type} [DecidableEq σ]

def baseline (g : Tariff σ τ) (a : Graph) (w cap : Nat) (wide : 0 < w) : Relax g a w cap where
  order _ := Row.order σ τ
  same _ _ _ h := h
  earlier _ t edge x y one two le r hit := by
    obtain ⟨ok,low⟩ := Row.earlier (x := x) (y := y) le
        (one.good wide) (two.good wide) edge.1 cap hit
    exact ⟨_,ok,low⟩
  close _ _ _ low _ fee := Row.lower low fee

end RCompress.LZ.Wave.Joint.Relax
