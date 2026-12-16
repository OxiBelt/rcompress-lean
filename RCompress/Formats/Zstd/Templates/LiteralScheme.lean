import RCompress.Formats.Zstd.Templates.BookPolicy

namespace RCompress.Zstd.Templates
open Wire Huffman

def plain : Literals.Scheme where
  select := Literals.storage
  valid _ _ lim := ⟨Literals.store_spec _ lim,rfl,Nat.le_refl _⟩

def addTo (base : Literals.Scheme) (prior : Option Book) (xs : Bytes) :=
  let current := base.select prior xs
  match route prior xs with
  | none => current
  | some p => p.improve xs current

def scheme (base : Literals.Scheme) : Literals.Scheme where
  select := addTo base
  valid old xs le := by
    have h := base.valid old xs le
    simp only [addTo]
    split
    · exact h
    next p found => exact Plan.safe (admitted found) h le

theorem monotone (base : Literals.Scheme) (prior : Option Book) (xs : Bytes) :
    ((scheme base).select prior xs).size ≤ (base.select prior xs).size := by
  simp only [scheme,addTo]
  split
  · exact Nat.le_refl _
  · rw [Plan.size];omega

theorem price_eq (base : Literals.Scheme) (prior : Option Book) (xs : Bytes)
    {p : Plan} (chosen : route prior xs = some p) :
    ((scheme base).select prior xs).size = min (base.select prior xs).size (p.bill xs.length) := by
  simp only [scheme,addTo,chosen,Plan.size]

theorem decode (base : Literals.Scheme) (prior : Option Book) {xs : Bytes}
    (lim : xs.length ≤ 131072) {k : Nat} (budget : xs.length ≤ k) (rest : Bytes) :
    let o := (scheme base).select prior xs
    Pairs.parse prior k (o.data++rest) = some (xs,o.next,rest) :=
  Pairs.accepted.mpr ⟨budget,_,((scheme base).valid prior xs lim).1,rfl⟩

end RCompress.Zstd.Templates
