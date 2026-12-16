import RCompress.Formats.Deflate.Learned.LearnedFrontier
import RCompress.Algorithms.Waves.PriceProjection

namespace RCompress.Deflate.Learned
open LZ Wave Wave.Joint

def Physical (b : Model) (r : Request) (wire : Bytes) (ts : List Token) (bits issues : Nat) :=
  Spelling b r.history r.source wire ts bits ∧
    ∃ ops, Rebase.Program r.work.cap ts ops ∧
      ∃ us, Schedule [Direct.mode r.width] ops us ∧ us.length = issues

def BitPrice (b : Model) (r : Request) (domain : Domain) (q : Price) :=
  ∃ wire ts, domain ts ∧ Physical b r wire ts q.1 q.2

variable {b : Model} {r : Request} {domain : Domain} {q : Price}
  {xs : List Entry} {x : Entry}

theorem independent (sound : Sound domain limits r.history r.source) :
    BitPrice b r domain q ↔ Attained (b.tariff r) (legal b domain) r.width r.work.cap q := by
  constructor
  · rintro ⟨bytes,ts,valid,spelling,plan⟩
    have live := spelling.legal.2
    exact ⟨ts,⟨valid,live⟩,(b.quote r _ _).mpr ((Model.price live r).trans spelling.size.1.symm),
      plan⟩
  · rintro ⟨ts,⟨valid,live⟩,price,plan⟩
    have eq := (b.quote r _ _).mp price
    rw [Model.price live r] at eq
    exact ⟨b.raw ts,ts,valid,by rw [← eq];exact emit (sound ts valid) live,plan⟩

theorem physical (sound : Sound domain limits r.history r.source) (wide : 0 < r.width)
    (ok : Final b r domain xs) (hit : x ∈ xs) :
    Physical b r (b.raw x.tokens) x.tokens x.price.1 x.price.2 := by
  obtain ⟨_,_,_,program,valid,count⟩ := ok.valid _ hit
  exact ⟨witness sound wide ok hit,_,program,_,valid,count⟩

theorem optimal (sound : Sound domain limits r.history r.source) (ok : Final b r domain xs) :
    q ∈ xs.map Solution.price ↔ Project.Minimal (BitPrice b r domain) q := by
  rw [Answer.exact ok]
  simp only [Efficient,Project.Minimal,independent sound]

theorem global (wide : 0 < r.width) (deep : r.work.Full)
    (layout : Quote.Layout) (m : Wave.Local.Skip.Mode) :
    q ∈ (Reach.schedule b layout m r).map Solution.price ↔
      Project.Minimal (BitPrice b r r.work.domain) q :=
  optimal (fun _ h => h) (Reach.globally b layout r m wide deep)

end RCompress.Deflate.Learned
