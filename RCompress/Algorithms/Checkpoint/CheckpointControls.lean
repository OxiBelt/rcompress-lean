import RCompress.Algorithms.Checkpoint.ComparableSnapshots
import RCompress.Algorithms.Checkpoint.CheckpointEnvelope

namespace RCompress.LZ.Checkpoint
open Credit

structure Quote where
  payload : Nat
  inspections : Nat
  insertions : Nat
  restoreWrites : Nat
  deriving Repr,BEq,DecidableEq

def Quote.atMost (x y : Quote) :=
  x.payload ≤ y.payload ∧ x.inspections ≤ y.inspections ∧ x.insertions ≤ y.insertions ∧
    x.restoreWrites ≤ y.restoreWrites

instance (x y : Quote) : Decidable (x.atMost y) := by unfold Quote.atMost;infer_instance

def cost (w n r : Nat) (ts : List Token) (known : Bool) (m : Method) : Quote :=
  let scanCost := if known then 0 else ts.length
  let length := (addresses n r ts).length
  let base := span n r ts
  let sparse := fun a : Nat × Nat => Quote.mk length (scanCost+a.1) a.2 (base+length)
  match m with
  | .window => ⟨min w n,0,0,0⟩
  | .suffix => ⟨base,scanCost,0,0⟩
  | .union => sparse (effort w ts 0)
  | .shifted => sparse (charge (Credit.bill ts) ts (live n r ts))

def frontier (f : Method → Quote) := methods.filter fun m =>
  methods.all (fun a => decide ((f a).atMost (f m) → f a = f m))

theorem efficient (f : Method → Quote) (m : Method) :
    m ∈ frontier f ↔ ∀ a, (f a).atMost (f m) → f a = f m := by
  have all (a : Method) : a ∈ methods := by cases a <;> simp [methods]
  simp [frontier,all]
  grind

theorem weakDominance {p : Limits} {h x : Bytes} {ts : List Token}
    (ok : Expands p h ts x) (n r : Nat) (known : Bool) :
    let f := cost p.window n r ts known
    (f .shifted).atMost (f .union) := by
  have a := components ok (live n r ts)
  simp only [cost,Quote.atMost]
  omega

theorem distinctWin {p : Limits} {h x : Bytes} {ts : List Token}
    (ok : Expands p h ts x) (n r : Nat) (known : Bool) :
    let f := cost p.window n r ts known
    f .shifted ≠ f .union → Method.union ∉ frontier f := by
  intro f ne yes
  exact ne ((efficient _ _).mp yes _ (weakDominance ok n r known))

end RCompress.LZ.Checkpoint
