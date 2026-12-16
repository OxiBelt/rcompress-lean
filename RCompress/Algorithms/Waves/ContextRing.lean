import RCompress.Algorithms.Waves.ContextDominance

namespace RCompress.LZ.Wave.Joint.Relax

variable {σ τ : Type} {g : Tariff σ τ} {a : Graph} {w cap : Nat}
    (r : Relax g a w cap) (sel : Selector g a w cap)

def compute (i : Nat) (q : Ring.Store σ τ) :=
  r.next sel i (fun j => q.read [] (j-i))

def build (slots : Nat) : Nat → Ring.Store σ τ
  | 0 => Local.Recent.init slots []
  | d+1 =>
    let old := build slots d
    old.push (r.compute sel (a.input.size-d) old)

def row (slots d : Nat) := r.compute sel (a.input.size-d) (r.build sel slots d)

def meaning (slots k : Nat) := r.row sel slots (k-1)

theorem history (slots d : Nat) :
    (r.build sel slots d).Holds slots d (r.meaning sel slots) := by
  induction d with
  | zero => exact Local.Recent.empty ..
  | succ d ih => exact Local.Recent.append ih

theorem held {d slots i : Nat} (whereAt : i = a.input.size-d)
    (fit : d ≤ a.input.size) {t : Token} (hit : t ∈ sel.edges i) (small : t.size ≤ slots) :
    (r.build sel slots d).read [] (i+t.size-i) = r.row sel slots (a.input.size-(i+t.size)) := by
  have move := (sel.allowed i t hit).1.1.move
  have eq := (r.history sel slots d).fetch t.size move.1 small (by omega) []
  rw [Nat.add_sub_cancel_left,eq,meaning,show d+1-t.size-1 = a.input.size-(i+t.size) by omega]

end RCompress.LZ.Wave.Joint.Relax

namespace RCompress.LZ.Wave.Joint.Relax

variable {σ τ : Type} {g : Tariff σ τ} {a : Graph} {w cap : Nat}
    (r : Relax g a w cap) (sel : Selector g a w cap) {slots start d : Nat}

theorem rows (wide : 0 < w) (room : Ring.Enough a start slots)
    (fit : d ≤ a.input.size-start) (valid : start ≤ a.input.size) :
    (r.order (a.input.size-d)).Frontier (Viable g a w cap (a.input.size-d)) (r.row sel slots d) := by
  induction d using Nat.strongRecOn with
  | ind d ih =>
    let i := a.input.size-d
    apply r.step sel wide
    intro t hit
    have move := (sel.allowed _ _ hit).1.1.move
    have bound := room i (by omega) t (Graph.edges_iff.mpr (sel.allowed _ _ hit).1)
    let j := i+t.size
    have prior := ih (a.input.size-j) (by omega) (by omega)
    rw [Nat.sub_sub_self (by omega : j ≤ a.input.size)] at prior
    change (r.order j).Frontier (Viable g a w cap j) ((r.build sel slots d).read [] (i+t.size-i))
    rw [r.held sel (i := i) rfl (by omega) hit bound]
    exact prior

def search (slots start : Nat) :=
  finish g (r.row sel slots (a.input.size-start))

theorem answer (wide : 0 < w) (room : Ring.Enough a start slots)
    (valid : start ≤ a.input.size) : Answer g (a.Route start) w cap (r.search sel slots start) := by
  have ok := r.rows sel wide room (Nat.le_refl _) valid
  rw [Nat.sub_sub_self valid] at ok
  exact r.recover wide ok

theorem prices [DecidableEq σ] (wide : 0 < w) (room : Ring.Enough a start slots)
    (valid : start ≤ a.input.size) (x : Price) :
    x ∈ (r.search sel slots start).map Solution.price ↔
    x ∈ (Joint.search g a w cap start).map Solution.price :=
  (r.answer sel wide room valid).exact.trans (Joint.optimal wide).symm

end RCompress.LZ.Wave.Joint.Relax


namespace RCompress.LZ.Wave.Joint.Relax

variable {σ τ : Type} [DecidableEq σ] {g : Tariff σ τ} {a : Graph} {w cap : Nat}
    (sel : Selector g a w cap)

theorem sameStore (wide : 0 < w) (slots d : Nat) :
    (baseline g a w cap wide).build sel slots d = sel.build slots d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [build,Selector.build,ih];rfl

theorem sameRow (wide : 0 < w) (slots d : Nat) :
    (baseline g a w cap wide).row sel slots d = sel.row slots d := by
  rw [row,Selector.row,sameStore];rfl

theorem sameAnswer (wide : 0 < w) (slots i : Nat) :
    (baseline g a w cap wide).search sel slots i = sel.search slots i := by
  rw [search,Selector.search,sameRow]

end RCompress.LZ.Wave.Joint.Relax
