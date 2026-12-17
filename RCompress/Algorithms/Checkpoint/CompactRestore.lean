import RCompress.Algorithms.Checkpoint.SurveyEnvelope
import RCompress.Algorithms.Checkpoint.IndexedCheckpoint

namespace RCompress.LZ.Checkpoint
open Credit

structure Layout where
  extent : Nat
  positions : List Nat
  deriving BEq, Repr

def arrange (n r : Nat) (s : Credit.Span) (ts : List Token) : Layout :=
  ⟨max s.seed (min n (r-s.size)),route n r s ts⟩

def Layout.save (l : Layout) (a : Array UInt8) :=
  l.positions.map (fun j => a[a.size-1-j]?.getD 0)

def Layout.openKey (l : Layout) (ys : Bytes) :=
  (scatter l.positions ys (Array.replicate l.extent 0)).toList.reverse

variable {p : Limits} {a : Array UInt8} {x : Bytes} {ts : List Token} {r k : Nat} {s : Credit.Span}

theorem layoutEq (ok : Expands p a.toList ts x) (r : Nat) :
    arrange a.size r (Credit.bill ts) ts =
      ⟨span a.size r ts,addresses a.size r ts⟩ := by
  rw [arrange,routeEq ok];rfl

theorem layoutSpace (hit : survey p a.toList.length k ts = .ok s) (cap : r ≤ p.window) :
    let l := arrange a.size r s ts
    l.positions.length ≤ min l.extent (max r k) ∧
    l.extent ≤ min a.size p.window ∧ l.positions.Nodup ∧
    (∀ j ∈ l.positions, j < l.extent) := by
  obtain ⟨rfl,y,ok,room⟩ := allowed.mp hit
  rw [layoutEq ok]
  dsimp only
  have high := (possible.mp ⟨_,ok⟩).2
  rw [Array.length_toList] at high
  have dist := seedBound ts
  have le := volume a.size r ts
  rw [count ok] at le
  exact ⟨Nat.le_min.mpr ⟨extent ..,by omega⟩,by unfold span residual;omega,
    distinct ..,fun _ m => limit m⟩

theorem layoutRestore (ok : Expands p a.toList ts x) (r : Nat) :
    let l := arrange a.size r (Credit.bill ts) ts
    observe p r a.toList ts = observe p r (l.openKey (l.save a)) ts := by
  intro l
  have keyEq : l.save a = capture a r ts := rfl
  have readEq := readRestore ok r
  rw [keyEq]
  unfold l
  rw [layoutEq ok]
  exact (show observe p r a.toList ts = some (x,retain r (a.toList++x)) by
    rw [observe,decode_iff.mpr ok];rfl).trans readEq.symm

end RCompress.LZ.Checkpoint
