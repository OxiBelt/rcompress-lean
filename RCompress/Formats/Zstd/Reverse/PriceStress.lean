import RCompress.Formats.Zstd.Reverse.PriceSelection

namespace RCompress.Zstd.Backward.Deferred.Reduce
open LZ Wave Wave.Joint

structure Profile where
  proposals : Nat := 0
  retained : Nat := 0
  peak : Nat := 0
  tests : Nat := 0
  inspections : Nat := 0
  deriving Repr, DecidableEq

def profile {σ : Type} [DecidableEq σ] (m : Machine σ) (h : σ → UInt64)
    (r : Joined.Request) : Profile := Id.run do
  let a := r.work.restricted
  let n := r.source.length
  let tab := Grouped.table h 0 m.tariff a r.width r.work.cap n
  let k : (Joint.Row.order σ Unit).Key := Grouped.key h
  let mut p : Profile := {}
  for i in [:n] do
    let incoming := Joint.expand m.tariff a r.width r.work.cap i (Joint.fetch n tab)
    let labels := (Joint.fetch n tab i).length
    let numbered := incoming.zipIdx
    let table := k.tag.meter numbered
    let visits := numbered.foldl (fun count x =>
      count+(Preference.Key.read table.1 (h x.1.code.state)).length) 0
    p := ⟨p.proposals+incoming.length,p.retained+labels,max p.peak labels,
      p.tests+table.2,p.inspections+visits⟩
  return p

def Profile.cost (p : Profile) (build compare scan : Nat) :=
  build*p.proposals+compare*p.tests+scan*p.inspections

/-- Exclusive threshold for extra normalization work per new proposal. -/
def margin (old new : Profile) (build compare scan : Nat) :=
  let total := old.cost build compare scan
  let ranked := new.cost build compare scan
  (total+new.proposals-1-ranked)/new.proposals

theorem threshold (old new : Profile) (build compare scan extra : Nat) (work : 0 < new.proposals) :
    extra < margin old new build compare scan ↔
      new.cost (build+extra) compare scan < old.cost build compare scan := by
  simp only [margin,Nat.lt_div_iff_mul_lt work,Profile.cost,Nat.add_mul]
  omega

end RCompress.Zstd.Backward.Deferred.Reduce
