import RCompress.Formats.Container.TileQueueCost

namespace RCompress.Container.Tiles.Blocks.Restart.Prepared
open Search

structure Rates where
  depth : Nat
  emptyFirst : Nat
  resourceFirst : Nat
  deriving Repr, BEq

def setup (c d : Nat) : Rates :=
  let a := shortWidth c
  let b := longWidth c
  let w := fixedWidth c
  let h := width d
  ⟨d,h+(w-a),h+(w-b)⟩

def Rates.cost (p : Rates) (flag : Bool) := if flag then p.resourceFirst else p.emptyFirst

def ticket (p : Rates) (q : Fifo.State) (x : Word) : Ticket :=
  let flag := lead x
  ⟨q.size,flag,⟨q.best.bits+p.cost flag,q.size::q.best.starts⟩⟩

def step (p : Rates) (q : Fifo.State) (x : Word) : Fifo.State :=
  let t := ticket p q x
  let a := q.low.update p.depth q.size false t
  let b := q.high.update p.depth q.size true t
  ⟨q.size+1,(Queues.first t a.head b.head).value,a,b⟩

variable {c d : Nat} {xs : List Word}

theorem cost (ok : 4 ≤ c) (d : Nat) {x : Word} (nonempty : 0 < span x) :
    (setup c d).cost (lead x) = opening c d x := by
  have bound := limits ok
  rw [Queues.price_eq ok d nonempty]
  simp only [Rates.cost,setup,Queues.tariff,delta]
  cases lead x <;> simp <;> omega

theorem move (ok : 4 ≤ c) (d : Nat) (q : Fifo.State) {x : Word} (pos : 0 < span x) :
    step (setup c d) q x = Fifo.step c d q x := by
  have eq : ticket (setup c d) q x = openRun c d q.size x q.best := by
    simp only [ticket,openRun,cost ok d pos]
  simp only [step,eq,Fifo.step,show (setup c d).depth = d from rfl]

theorem walk (ok : 4 ≤ c) (d : Nat) (q : Fifo.State) (live : ∀ x ∈ xs, 0 < span x) :
    xs.foldl (step (setup c d)) q = xs.foldl (Fifo.step c d) q := by
  induction xs generalizing q with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨pos,yes⟩ := List.forall_mem_cons.mp live
    rw [List.foldl_cons,List.foldl_cons,move ok _ _ pos,ih _ yes]

end RCompress.Container.Tiles.Blocks.Restart.Prepared

namespace RCompress.Container.Tiles.Blocks.Restart.Prepared
open Wire

def select (rates : Rates) (xs : List Word) :=
  let q := xs.foldl (step rates) Fifo.start
  Fifo.extract xs.reverse q.size [] q.best.starts

def plan (c d : Nat) (ts : Word) :=
  select (setup c d) (pack c ts)

def encode (c d : Nat) (ts : Word) :=
  let rs := plan c d ts
  (rs.length,wire c d rs)

def decode (c d n : Nat) (bs : Bits) :=
  (parse c d n bs).map (fun (rs,tail) => (rs.flatten.flatten,tail))

variable {c d : Nat}

theorem selected (ok : 4 ≤ c) (depth : 0 < d) (ts : Word) :
    plan c d ts = Fifo.plan c d (pack c ts) := by
  have live : ∀ x ∈ pack c ts, 0 < span x := fun x mem => (admissible ok ts x mem).1
  have h := Queues.complete ok depth live
  rw [← Fifo.same ok depth live] at h
  have size : (Fifo.run c d (pack c ts)).size = (pack c ts).length := h.size
  unfold plan select
  rw [walk ok d _ live]
  change Fifo.extract _ (Fifo.run c d (pack c ts)).size [] _ = _
  rw [size,← Fifo.result]
  rfl

theorem optimal (ok : 4 ≤ c) (depth : 0 < d) (ts : Word) :
    let rs := plan c d ts
    Legal c d rs ∧ rs.flatten = pack c ts ∧
      ∀ other, Slices d other → other.flatten = pack c ts →
        (wire c d rs).length ≤ (wire c d other).length := by
  rw [selected ok depth]
  exact Fifo.wire_minimum ok depth (admitted ok ts)

theorem inverse (ok : 4 ≤ c) (depth : 0 < d) (ts : Word) (tail : Bits) :
    decode c d (encode c d ts).1 ((encode c d ts).2 ++ tail) = some (ts,tail) := by
  obtain ⟨legal,flat,_⟩ := optimal ok depth ts
  simp only [decode,encode]
  rw [(Restart.exact ok).mpr ⟨legal,rfl,rfl⟩,Option.map_some]
  simp [flat,lossless]

end RCompress.Container.Tiles.Blocks.Restart.Prepared
