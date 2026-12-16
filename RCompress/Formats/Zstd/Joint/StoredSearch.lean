import RCompress.Formats.Zstd.Joint.StoredPrice
import RCompress.Formats.Zstd.Joint.BitSearch
import RCompress.Algorithms.Waves.PriceProjection

namespace RCompress.Zstd.Joined.Stored
open LZ LZ.Wave LZ.Wave.Joint LZ.Wave.Alphabet

/-- Independent byte-and-issue domain. Skips no allowed dependency
    rewrite and imposes no canonical execution partition. -/
def Physical (r : Request) (p : Price) :=
  ∃ ts, Expands Group.limits [] ts r.source ∧ (body ts).length = p.1 ∧
    ∃ ops, Rebase.Program r.work.cap ts ops ∧
      ∃ tasks, Schedule [Direct.mode r.width] ops tasks ∧ tasks.length = p.2

variable {σ : Type}

def Accurate (r : Request) (m : Machine σ) :=
  ∀ ts, Expands Group.limits [] ts r.source → m.cost ts / 8 = (body ts).length

def view (x : Solution σ Unit) : Price := (x.price.1/8,x.price.2)

def frontier (xs : List (Solution σ Unit)) := Project.prune view xs

variable {r : Request} {m : Machine σ} {q : Price} {x : Solution σ Unit}
    {xs : List (Solution σ Unit)}

theorem selected (hit : x ∈ frontier xs) : x ∈ xs :=
  ((Project.order view).basic _).valid _ hit

theorem realized (cost : Accurate r m) {d : Domain}
    (source : ∀ ts, d ts → Expands Group.limits [] ts r.source)
    (ok : Real m.tariff d r.width r.work.cap x) :
    Physical r (view x) ∧ (body x.tokens).length = (view x).1 ∧
      x.run r.width r.work.cap [] = some r.source := by
  have legal := source _ ok.1
  have price : m.cost x.tokens = x.price.1 :=
    m.charges.mp ⟨_,ok.2.1,ok.2.2.1⟩
  have eq := cost _ legal
  rw [price] at eq
  have decoded := (ok.execute legal).1
  obtain ⟨_,_,_,ops,run,n⟩ := ok
  exact ⟨⟨_,legal,eq.symm,_,ops,_,run,n⟩,eq.symm,decoded⟩

theorem covers (cost : Accurate r m)
    (ok : Answer m.tariff (fun ts => Expands Group.limits [] ts r.source)
      r.width r.work.cap xs) (p : Price) (h : Physical r p) :
    ∃ x ∈ xs, Under (view x) p := by
  obtain ⟨ts,live,len,tasks⟩ := h
  have legal : Attained m.tariff (fun ts => Expands Group.limits [] ts r.source)
      r.width r.work.cap (m.cost ts,p.2) := ⟨_,live,m.charges.mpr rfl,tasks⟩
  obtain ⟨z,mem,a,b⟩ := ok.covers _ legal
  have le : z.price.1 ≤ m.cost ts := a
  have correct := cost _ live
  exact ⟨z,mem,show z.price.1/8 ≤ p.1 by omega,b⟩

theorem projection (cost : Accurate r m)
    (ok : Answer m.tariff (fun ts => Expands Group.limits [] ts r.source)
      r.width r.work.cap xs) :
    q ∈ (frontier xs).map view ↔ Project.Minimal (Physical r) q :=
  Project.exact view (fun _ hit => (realized cost (fun _ h => h) (ok.valid _ hit)).1)
    (covers cost ok)

def ref (r : Request) := base (single r.source)

def solve (r : Request) := frontier (r.work.solve (ref r).tariff)

theorem accurate (small : r.source.length ≤ 131072) : Accurate r (ref r) :=
  fun _ live => exact live small

theorem complete (small : r.source.length ≤ 131072) (wide : 0 < r.width) (all : r.work.Full) :
    q ∈ (solve r).map view ↔ Project.Minimal (Physical r) q :=
  projection (accurate small) (r.work.full _ wide all)

theorem result {y : Solution State Unit} (small : r.source.length ≤ 131072)
    (wide : 0 < r.width) (hit : y ∈ solve r) :
    Expands Group.limits [] y.tokens r.source ∧ (body y.tokens).length = (view y).1 ∧
      y.run r.width r.work.cap [] = some r.source := by
  have ok := (r.work.valid (ref r).tariff wide).valid y (selected hit)
  exact ⟨r.work.sound _ ok.1,(realized (accurate small) r.work.sound ok).2⟩

end RCompress.Zstd.Joined.Stored
