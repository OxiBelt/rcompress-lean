import RCompress.Formats.Deflate.Learned.LearnedTariff
import RCompress.Formats.Deflate.Learned.DistanceCharge
import RCompress.Algorithms.Waves.DirectOracle

namespace RCompress.Deflate.Learned
open LZ Wave Wave.Joint

def legal (b : Model) (route : Domain) : Domain := fun ts => route ts ∧ b.Supported ts

def supported (b : Model) (r : Request) (xs : List Entry) :=
  xs.filter (fun x => x.price.1 < b.ceiling r)

def Final (b : Model) (r : Request) (route : Domain) (xs : List Entry) :=
  Answer (b.tariff r) (legal b route) r.width r.work.cap xs

variable {b : Model} {r : Request} {route : Domain} {xs : List Entry} {x : Entry} {p : Price}

theorem hit : x ∈ supported b r xs ↔ x ∈ xs ∧ x.price.1 < b.ceiling r := by
  simp [supported]

theorem bound (sound : Sound route Deflate.limits r.history r.source)
    (ok : Attained (b.tariff r) (legal b route) r.width r.work.cap p) :
    p.1 < b.ceiling r := by
  obtain ⟨ts,⟨seen,active⟩,price,_⟩ := ok
  rw [← (b.quote r ts _).mp price]
  exact (Model.accepts (sound ts seen)).mpr active

theorem filtered (sound : Sound route Deflate.limits r.history r.source)
    (ok : Answer (b.tariff r) route r.width r.work.cap xs) :
    Final b r route (supported b r xs) := by
  refine ⟨?_,?_,ok.distinct.filter _⟩
  · intro z selected
    obtain ⟨member,low⟩ := hit.mp selected
    have ⟨seen,code,endAt,rest⟩ := ok.valid _ member
    have eq := (b.quote r z.tokens z.price.1).mp ⟨_,code,endAt⟩
    have active := (Model.accepts (b := b) (r := r) (sound _ seen)).mp
      (Nat.lt_of_le_of_lt (Nat.le_of_eq eq) low)
    exact ⟨⟨seen,active⟩,code,endAt,rest⟩
  · intro q seen
    have cap := bound sound seen
    obtain ⟨ts,⟨path,_⟩,feasible⟩ := seen
    obtain ⟨z,mem,le⟩ := ok.covers q ⟨_,path,feasible⟩
    exact ⟨z,hit.mpr ⟨mem,Nat.lt_of_le_of_lt le.1 cap⟩,le⟩

def baseline (b : Model) (r : Request) :=
  supported b r (r.work.solve (b.tariff r))

theorem ready (b : Model) (wide : 0 < r.width) : Final b r r.work.routes (baseline b r) :=
  filtered r.sound (r.work.valid _ wide)

theorem full (deep : r.work.Full)
    (ok : Final b r r.work.routes xs) : Final b r r.work.domain xs := by
  apply Answer.change ok
  intro ts enough
  exact and_congr (JointFixed.Request.route deep enough) Iff.rfl

theorem projection (sound : Sound route Deflate.limits r.history r.source) (wide : 0 < r.width)
    (ok : Final b r route xs) (inside : x ∈ xs) :
    Expands Deflate.limits r.history x.tokens r.source ∧ b.Supported x.tokens ∧
    x.price = (b.bitCount x.tokens,Direct.Period.cost r.width r.work.cap x.tokens) := by
  have one := ok.valid x inside
  have live := one.1
  have src := sound _ live.1
  have eq := Flat.projection (domain := legal b route) (p := Deflate.limits)
    (h := r.history) (v := r.source) (fun _ h => sound _ h.1) wide one
  change x.price = (b.estimate r x.tokens,_) at eq
  rw [Model.price live.2] at eq
  exact ⟨src,live.2,eq⟩

end RCompress.Deflate.Learned
