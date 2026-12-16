import RCompress.Algorithms.Waves.ProbeExecution

namespace RCompress.LZ.Wave.Joint.Probe.Normal.DP

variable {n : Nat} (h a : Nat) (xs : List (Input n))

def dispatch := (Oracle.order n).prune (candidatesFor h a xs (fast (xs.filter relevant)))

theorem front : (Oracle.order n).Frontier (Oracle.Good h a xs) (dispatch h a xs) :=
  correct h a xs (outcome _)

theorem equal (p : Nat × Nat) : p ∈ (dispatch h a xs).map Oracle.Offer.value ↔
    p ∈ (Oracle.front h a xs).map Oracle.Offer.value :=
  ⟨fun mem => transfer (front ..) (Oracle.exact ..) mem,
   fun mem => transfer (Oracle.exact ..) (front ..) mem⟩

theorem minimal (p : Nat × Nat) : p ∈ (dispatch h a xs).map Oracle.Offer.value ↔
    Oracle.Minimal h a xs p :=
  (equal h a xs p).trans (Oracle.efficient ..)

theorem width : (dispatch h a xs).length ≤ n+2 :=
  Nat.le_trans ((Oracle.order n).length _) (prelimit h a xs (outcome _))

theorem exists_entry :
    ∃ z ∈ dispatch h a xs, z.tree.Exact ∧ z.value.1 ≤ min h (n*a) := by
  let u := choose n h a
  have peak : (Oracle.score h a u xs).1 ≤ min h (n*a) :=
    (Oracle.worst ..).mpr (fun x _ => upper h a x)
  have ok := front h a xs
  obtain ⟨z,seen,le⟩ := ok.covers ⟨u,Oracle.score h a u xs⟩ ⟨Probe.correct h a n,rfl⟩
  exact ⟨_,seen,(ok.valid _ seen).1,Nat.le_trans le.1 peak⟩

theorem all_inputs (n : Nat) :
    ∃ z ∈ dispatch h a (Oracle.all n), z.value.1 = min h (n*a) := by
  obtain ⟨z,seen,correctTree,low⟩ := exists_entry h a (Oracle.all n)
  obtain ⟨x,high⟩ := unavoidable h a correctTree
  have eq := ((front h a (Oracle.all n)).valid z seen).2
  have le := (Oracle.worst h a (Oracle.all n) z.tree z.value.1).mp
    (Nat.le_of_eq (congrArg Prod.fst eq.symm)) x (Oracle.full x)
  exact ⟨_,seen,Nat.le_antisymm low (Nat.le_trans high le)⟩

end RCompress.LZ.Wave.Joint.Probe.Normal.DP
