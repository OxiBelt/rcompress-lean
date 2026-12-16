import RCompress.Algorithms.Waves.ProbeAdversary

namespace RCompress.LZ.Wave.Joint.Probe.Tree

variable {n : Nat}

def inspect (n : Nat) : Tree n :=
  .ask none fun live =>
    if live then collect (edges n) fun x => .done (fun i => x (some i))
    else .done (fun _ => false)

def priceFirst (n : Nat) : Tree n :=
  collect (edges n) fun x =>
    if quiet x then .done (fun _ => false)
    else .ask none fun v => .done (fun i => v && x (some i))

theorem ready (x : Input n) (i : Fin n) : capture (edges n) x (some i) = x (some i) := by
  simp [capture,edge_mem]

theorem occupied (x : Input n) : quiet (capture (edges n) x) = quiet x := by
  simp [quiet,ready]

theorem header (x : Input n) :
    (inspect n).path x = headerFirst x ∧ (inspect n).run x = output x := by
  rw [inspect,path,run,headerFirst]
  cases h : x none
  · refine ⟨rfl,?_⟩
    funext i
    simp [run,output,h]
  · have ok := read (edges n) (fun y => .done (fun i => y (some i))) x
    simp only [ite_true,ok.1,ok.2,path,run,List.append_nil]
    refine ⟨trivial,?_⟩
    funext i
    simp [ready,output,h]

theorem edge (x : Input n) :
    (priceFirst n).path x = edgeFirst x ∧ (priceFirst n).run x = output x := by
  rw [priceFirst,(read ..).1,(read ..).2,occupied,edgeFirst]
  split
  next silent =>
    have eq := quiet_iff.mp silent
    simp only [run,path,List.append_nil]
    refine ⟨trivial,?_⟩
    funext i
    simp [output,eq i]
  next =>
    refine ⟨rfl,?_⟩
    funext i
    simp [run,output,ready]

theorem inspect_exact (n : Nat) : (inspect n).Exact := fun x => (header x).2
theorem priceFirst_exact (n : Nat) : (priceFirst n).Exact := fun x => (edge x).2

end RCompress.LZ.Wave.Joint.Probe.Tree
