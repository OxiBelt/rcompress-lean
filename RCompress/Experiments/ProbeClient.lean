import RCompress.Experiments.ProbeWire

namespace RCompress.Shared.Group.Physical
open Wire Brotli Retention Common Resize Real

theorem probe_observed {n : Nat} (lo : 4 ≤ n) (hi : n ≤ d) :
    summary (size 10) d [⟨0,n⟩] = ⟨0,n,false,.absent⟩ := by
  rw [canonical,collect,collect,Retention.stop]
  have one : observe (size 10) d ⟨0,n⟩ = ⟨0,n,false,.absent⟩ := by
    simp [observe,hi,show ¬n=0 by omega]
  rw [one];rfl

theorem probe_client (s : Standard) {c : Nat} (cap : c ≤ threshold) :
    Realized s d [probeFile (d-c)] [Common.probe d c] := by
  let n := d-c
  have lo : 4 ≤ n := by unfold n d Witness.dictionary;unfold threshold at cap;omega
  have hi : n ≤ d := Nat.sub_le ..
  have yes := trace s lo hi
  let p : Report := ⟨opening,⟨0,n,false,.absent⟩,(Sharp.commandEnd true n).length⟩
  refine ⟨[⟨probeFile n,p,(output s n).bytes.toList⟩],rfl,rfl,
    List.forall_mem_singleton.mpr ⟨?_,by simp [p,opening,Window.Valid],_,_,_,_,yes,rfl,rfl,?_,rfl⟩⟩
  · change (output s n).bytes.toList.length ≤ 4
    rw [Array.length_toList,(copy s lo hi).2]
    exact Nat.le_refl _
  · rw [size_eq]
    exact (probe_observed lo hi).symm

theorem probed (s : Standard) (v : Witness.Family) {c : Nat} (cap : c ≤ threshold) :
    ∃ b, Group.plan s true (files d).put [input v,probeFile (d-c)] = some b ∧
      (optimalCut d b.clients = c ↔ Supports d c [Witness.sample v]) := by
  obtain ⟨b,read,clients,_⟩ := ((live s v).add (probe_client s cap)).capture file_limit
  have le : c ≤ d := by unfold d Witness.dictionary;unfold threshold at cap;omega
  exact ⟨b,read,by rw [clients];exact probe_max (Witness.valid _) le⟩

end RCompress.Shared.Group.Physical
