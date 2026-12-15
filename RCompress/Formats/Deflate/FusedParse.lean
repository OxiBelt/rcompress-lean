import RCompress.Algorithms.Waves.MatchWitness

namespace RCompress.Deflate.JointFixed
open LZ LZ.Wave Joint

/-- The three methods differ in when they discard match options. -/
inductive Method where
  | original
  | token
  | span
  deriving Repr, BEq, DecidableEq

structure Request where
  history : Bytes
  source : Bytes
  slots : Nat
  depth : Nat
  width : Nat
  allowance : Nat
  deriving Repr

def coding := Flat.tariff fixedPrice 10
def distance (d : Nat) := (Wire.Band.selected offsets d).width

theorem consistent : Spans.Consistent distance fixedPrice :=
  fun _ _ _ order => Nat.add_le_add_left order _

namespace Request

def work (r : Request) : Work :=
  ⟨limits,r.history,r.source,r.slots,r.depth,r.width,r.allowance⟩

def full (h v : Bytes) (slots width allowed : Nat) : Request :=
  ⟨h,v,slots,min 32768 allowed,width,allowed⟩

theorem unrestricted (h v : Bytes) (slots width allowed : Nat) :
    (full h v slots width allowed).work.Full := ⟨Nat.le_refl _,Nat.le_refl _⟩

def exact (r : Request) :=
  (Test.flat fixedPrice 10).select r.work.restricted r.width r.work.cap

def intervals (r : Request) :=
  Spans.select r.work.restricted r.width r.work.cap 10 fixedPrice distance consistent

def solutions (r : Request) : Method → List Flat.Entry
  | .original => r.work.solve coding
  | .token => r.work.usingSelector coding r.exact
  | .span => r.work.usingSelector coding r.intervals

variable {r : Request}

theorem answer (wide : 0 < r.width) (m : Method) :
    Answer coding r.work.routes r.width r.work.cap (r.solutions m) := by
  cases m with
  | original => exact r.work.valid coding wide
  | token => exact r.work.selected coding _ wide
  | span => exact r.work.selected coding _ wide

theorem sound (r : Request) : Sound r.work.routes limits r.history r.source := r.work.sound

end Request
end RCompress.Deflate.JointFixed

namespace RCompress.Deflate.JointFixed.Request
open LZ LZ.Wave Joint

variable {r : Request} {m : Method} {x : Flat.Entry} {ts : List Token}

theorem projection (wide : 0 < r.width) (hit : x ∈ r.solutions m) :
    Expands limits r.history x.tokens r.source ∧ x.price =
      (fixedBits x.tokens, Direct.Period.cost r.width r.work.cap x.tokens) := by
  have ok := (answer wide m).valid x hit
  exact ⟨r.sound _ ok.1,by rw [Shortest.total];exact Flat.projection r.sound wide ok⟩

theorem equivalent (wide : 0 < r.width) (a b : Method) (x : Price) :
    x ∈ (r.solutions a).map Solution.price ↔ x ∈ (r.solutions b).map Solution.price :=
  (answer wide a).exact.trans (answer wide b).exact.symm

theorem route (deep : r.work.Full) (fits : Rebase.required ts ≤ r.work.cap) :
    r.work.routes ts ↔ Expands limits r.history ts r.source := by
  have budget := Nat.le_trans (Nat.min_le_right r.work.limits.window r.work.cap) deep.2
  have both : r.work.restricted.Route r.history.length ts ↔ r.work.routes ts ∧
      Rebase.required ts ≤ r.work.cap := HistoryGraph.route
  have all : r.work.restricted.Route r.history.length ts ↔
      Parse limits r.work.input r.history.length ts ∧ Rebase.required ts ≤ r.work.cap :=
    HistoryGraph.total deep.1 budget
  rw [both,and_iff_left fits,and_iff_left fits] at all
  exact all.trans (parse_initial ..)

theorem global (wide : 0 < r.width) (deep : r.work.Full) (m : Method) :
    Answer coding (fun ts => Expands limits r.history ts r.source) r.width r.work.cap
      (r.solutions m) :=
  (answer wide m).change (fun _ h => route deep h)

theorem possible (wide : 0 < r.width) (deep : r.work.Full) (m : Method) :
    r.solutions m ≠ [] := by
  have ne : r.solutions .original ≠ [] :=
    Flat.possible r.work wide deep fixedPrice 10
  obtain ⟨x,hit⟩ := List.exists_mem_of_ne_nil _ ne
  have yes := (equivalent wide .original m x.price).mp (List.mem_map.mpr ⟨x,hit,rfl⟩)
  intro no
  rw [no] at yes;contradiction

end RCompress.Deflate.JointFixed.Request
