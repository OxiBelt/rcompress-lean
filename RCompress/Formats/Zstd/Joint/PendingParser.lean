import RCompress.Formats.Zstd.Joint.PendingOrder
import RCompress.Algorithms.Waves.ContextRing

namespace RCompress.Zstd.Joined.Pending
open LZ LZ.Wave

/-- A pluggable computation for the same pending comparison. -/
structure Test where
  compute : Nat → Ledger → Ledger → Bool
  correct : ∀ i x y, compute i x y ↔ Cheaper i x y

def direct : Test := ⟨test,fun _ _ _ => test_iff⟩

def Test.preference (f : Test) (i : Nat) : Preference Entry :=
  {order i with
    dec := fun x y => by
      letI : Decidable (Cheaper i x.code y.code) := decidable_of_iff _ (f.correct _ _ _)
      change Decidable (Cheaper i x.code y.code ∧ Direct.Back.Better x.back y.back)
      infer_instance}

theorem Test.same (f : Test) (i : Nat) : f.preference i = order i := by
  unfold preference
  have eq : ∀ p : Preference Entry, ∀ d : (x y : Entry) → Decidable (p.le x y),
      {p with dec := d} = p := by
    intro p d
    have h : d = p.dec := Subsingleton.elim _ _
    rw [h]
  exact eq _ _

variable {a : Graph} {w cap : Nat}

def rule (f : Test) (ok : BitPath.Live a) (wide : 0 < w) (cap : Nat) :
    Joint.Relax machine.tariff a w cap where
  order := f.preference
  same _ _ _ h := same_state h _
  earlier _ _ edge _ _ x y low _ right := lift ok wide edge x y low right
  close i x y low p price := by
    have le := close (i := i) (x := x) (y := y) low
    change some (y.code.bits+endCharge y.code.state) = some p at price
    cases price
    exact ⟨_,rfl,le.1,le.2⟩

def offer (a : Graph) (ok : BitPath.Live a) (w cap : Nat) :=
  Offsets.selector a ok.long w cap

theorem live (r : Request) (small : r.source.length ≤ 131072) :
    BitPath.Live r.work.restricted := by
  refine ⟨?_,Nat.le_refl _,Graph.order _ _ _ _⟩
  simpa [Joint.Work.restricted,Joint.HistoryGraph.clip,Joint.Work.input,
    Graph.indexed,Request.work] using small

def engine (r : Request) (small : r.source.length ≤ 131072)
    (wide : 0 < r.width) (f : Test) :=
  rule f (live r small) wide r.work.cap

def selector (r : Request) (small : r.source.length ≤ 131072) :=
  offer r.work.restricted (live r small) r.width r.work.cap

def solve (r : Request) (f : Test) :=
  if h : 0 < r.width ∧ r.source.length ≤ 131072 then
    (engine r h.2 h.1 f).search (selector r h.2)
      (min (Joint.span r.work.restricted) r.source.length) 0
  else []

end RCompress.Zstd.Joined.Pending

namespace RCompress.Zstd.Joined.Pending
open LZ LZ.Wave

variable {r : Request} {f : Test} {x : Joint.Solution Late Unit}

theorem answer (wide : 0 < r.width) (small : r.source.length ≤ 131072) (f : Test) :
    Joint.Answer machine.tariff r.work.routes r.width r.work.cap (solve r f) := by
  rw [solve,dite_eq_left ⟨wide,small⟩]
  have room := Joint.Ring.defaultSlots r.work.restricted r.work.history.length
  rw [r.work.remaining] at room
  apply ((engine r small wide f).answer (selector r small) wide room (Nat.zero_le _)).change
  intro ts enough
  exact Joint.HistoryGraph.route.trans (and_iff_left enough)

theorem equivalent (wide : 0 < r.width) (small : r.source.length ≤ 131072) (p : Joint.Price) :
    p ∈ (solve r f).map Joint.Solution.price ↔ p ∈ r.solve.map Joint.Solution.price :=
  (answer wide small f).exact.trans (r.work.valid machine.tariff wide).exact.symm

theorem delivered (wide : 0 < r.width) (small : r.source.length ≤ 131072)
    (hit : x ∈ solve r f) :
    x.price = r.charge x.tokens ∧ x.run r.width r.work.cap [] = some r.source := by
  have ok := (answer wide small f).valid _ hit
  have eq := machine.projection r.work.sound wide ok
  rw [priced] at eq
  exact ⟨eq,(ok.execute (r.work.sound _ ok.1)).1⟩

end RCompress.Zstd.Joined.Pending
