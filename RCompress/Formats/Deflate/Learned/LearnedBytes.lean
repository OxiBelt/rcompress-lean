import RCompress.Formats.Deflate.Learned.LearnedWitness

namespace RCompress.Deflate.Learned
open LZ Wave Wave.Joint

def roundPrice (p : Price) : Price := ((p.1+7)/8,p.2)
def bytePrice (x : Entry) := roundPrice x.price

def BytePrice (b : Model) (r : Request) (domain : Domain) (p : Price) :=
  ∃ wire ts bits, domain ts ∧ Physical b r wire ts bits p.2 ∧ wire.length = p.1

def project := Project.prune bytePrice

def byteOracle (b : Model) (r : Request) := Joint.Oracle.pareto ((product b r).map roundPrice)

variable {b : Model} {r : Request} {domain : Domain} {xs : List Entry}
  {x : Entry} {q : Price}

theorem rounded :
    BytePrice b r domain q ↔ ∃ p, BitPrice b r domain p ∧ roundPrice p = q := by
  constructor
  · rintro ⟨w,t,bits,route,real,size⟩
    refine ⟨(bits,q.2),⟨w,t,route,real⟩,Prod.ext ?_ rfl⟩
    exact real.1.size.2.symm.trans size
  · rintro ⟨p,⟨w,t,route,real⟩,rfl⟩
    exact ⟨w,t,_,route,real,real.1.size.2⟩

theorem selected (hit : x ∈ project xs) : x ∈ xs :=
  ((Project.order bytePrice).basic _).valid _ hit

theorem prices (sound : Sound domain limits r.history r.source) (wide : 0 < r.width)
    (ok : Final b r domain xs) :
    q ∈ (project xs).map bytePrice ↔ Project.Minimal (BytePrice b r domain) q := by
  apply Project.exact
  · intro x hit
    exact rounded.mpr ⟨x.price,⟨_,_,(ok.valid x hit).1.1,physical sound wide ok hit⟩,rfl⟩
  · intro p real
    obtain ⟨z,hit,rfl⟩ := rounded.mp real
    obtain ⟨y,inSet,less,bound⟩ := ok.covers z ((independent sound).mp hit)
    exact ⟨y,inSet,show (y.price.1+7)/8 ≤ (z.1+7)/8 by omega,bound⟩

theorem oracle_byte :
    q ∈ byteOracle b r ↔ Project.Minimal (BytePrice b r r.work.domain) q := by
  simp only [byteOracle,Joint.Oracle.undominated,List.mem_map,product_iff,Project.Minimal,rounded]

theorem compare_bytes (wide : 0 < r.width) (deep : r.work.Full)
    (layout : Quote.Layout) (m : Wave.Local.Skip.Mode) :
    q ∈ (project (Reach.schedule b layout m r)).map bytePrice ↔ q ∈ byteOracle b r :=
  (prices (fun _ h => h) wide (Reach.globally b layout r m wide deep)).trans oracle_byte.symm

end RCompress.Deflate.Learned
