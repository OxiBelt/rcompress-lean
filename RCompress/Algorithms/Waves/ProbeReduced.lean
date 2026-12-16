import RCompress.Algorithms.Waves.ProbeMenu

namespace RCompress.LZ.Wave.Joint.Probe.Normal
variable {n : Nat} {h a : Nat} {xs : List (Input n)} {ys zs : List (Oracle.Offer n)}

theorem transfer (one : (Oracle.order n).Frontier (Oracle.Good h a xs) ys)
    (two : (Oracle.order n).Frontier (Oracle.Good h a xs) zs) :
    ys.map Oracle.Offer.value ⊆ zs.map Oracle.Offer.value := by
  intro p member
  obtain ⟨z,live,rfl⟩ := List.mem_map.mp member
  obtain ⟨u,hit,small⟩ := two.covers _ (one.valid _ live)
  obtain ⟨v,seen,le⟩ := one.covers _ (two.valid _ hit)
  have same : v = z := (Oracle.order n).unique one.separate seen live (Under.trans le small)
  subst v
  exact List.mem_map.mpr ⟨u,hit,Under.eq small le⟩

theorem agrees (h a : Nat) (xs : List (Input n)) (p : Nat × Nat) :
    p ∈ (front h a xs).map Oracle.Offer.value ↔
      p ∈ (Oracle.front h a xs).map Oracle.Offer.value :=
  ⟨fun mem => transfer (certified ..) (Oracle.exact ..) mem,
   fun mem => transfer (Oracle.exact ..) (certified ..) mem⟩

theorem efficient (h a : Nat) (xs : List (Input n)) (p : Nat × Nat) :
    p ∈ (front h a xs).map Oracle.Offer.value ↔ Oracle.Minimal h a xs p :=
  (agrees h a xs p).trans (Oracle.efficient ..)

theorem work (h a : Nat) (xs : List (Input n)) :
    let vs := values h a xs
    (Oracle.order n).cost vs+vs.length ≤ (factorial n+1)*(factorial n+1) := by
  have ok := (Oracle.order n).work (values h a xs)
  have sizeV : (values h a xs).length = factorial n+1 := by rw [values,List.length_map,(size n).1]
  rw [sizeV] at ok
  dsimp only
  rw [sizeV]
  exact ok

end RCompress.LZ.Wave.Joint.Probe.Normal
