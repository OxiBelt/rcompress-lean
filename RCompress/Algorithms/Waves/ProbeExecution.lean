import RCompress.Algorithms.Waves.ProbeOperations

namespace RCompress.LZ.Wave.Joint.Probe.Normal.DP
variable {n : Nat} (h a : Nat) (xs : List (Input n))

def convert (z : Entry n) : Oracle.Offer n :=
  ⟨Tree.scan z.order, liftScore h a xs z.value⟩

def headerOffer : Oracle.Offer n :=
  ⟨Tree.inspect n,Oracle.score h a (Tree.inspect n) xs⟩

def candidatesFor (zs : List (Entry n)) := headerOffer h a xs :: zs.map (convert h a xs)

theorem good {z : Entry n} (valid : Valid (xs.filter relevant) (edges n) z) :
    Oracle.Good h a xs (convert h a xs z) := by
  obtain ⟨perm,eq⟩ := valid
  exact ⟨Tree.scan_ok (some_only perm),by simp only [convert,eq,price h a perm]⟩

theorem enough {zs : List (Entry n)} (solved : Solved (xs.filter relevant) (edges n) zs)
    {f : Form n} (ok : f.Valid) :
    ∃ z ∈ candidatesFor h a xs zs, Under z.value (Oracle.score h a f.tree xs) := by
  cases f with
  | header => exact ⟨headerOffer h a xs,List.mem_cons_self,Nat.le_refl _,Nat.le_refl _⟩
  | fees qs =>
    change qs.Perm (edges n) at ok
    obtain ⟨z,hit,better⟩ := solved.covers ⟨qs,profile (xs.filter relevant) qs⟩ ⟨ok,rfl⟩
    refine ⟨convert h a xs z,List.mem_cons_of_mem _ (List.mem_map.mpr ⟨z,hit,rfl⟩),?_⟩
    change Under (liftScore h a xs z.value) (Oracle.score h a (Tree.scan qs) xs)
    rw [price h a ok]
    exact monotone _ _ _ better

theorem correct {zs : List (Entry n)} (ok : Solved (xs.filter relevant) (edges n) zs) :
    (Oracle.order n).Frontier (Oracle.Good h a xs)
      ((Oracle.order n).prune (candidatesFor h a xs zs)) := by
  apply Preference.prune_ok
  · intro z mem
    rcases List.mem_cons.mp mem with rfl|mapped
    · exact ⟨Tree.inspect_exact _,rfl⟩
    obtain ⟨u,hit,rfl⟩ := List.mem_map.mp mapped
    exact good h a xs (ok.valid _ hit)
  · rintro z ⟨exactTree,eq⟩
    obtain ⟨f,valid,sub⟩ := normal exactTree
    obtain ⟨u,hit,lower⟩ := enough h a xs ok valid
    have dominates : Under (Oracle.score h a f.tree xs) (Oracle.score h a z.tree xs) :=
      Oracle.weak h a xs (fun x => Nat.sub_le_sub_right (Oracle.monotone h a (sub x)) _)
    refine ⟨u,hit,?_⟩
    change Under u.value z.value
    rw [eq]
    exact lower.trans dominates

theorem prelimit {zs : List (Entry n)} (ok : Solved (xs.filter relevant) (edges n) zs) :
    (candidatesFor h a xs zs).length ≤ n+2 := by
  rw [candidatesFor,List.length_cons,List.length_map]
  have le := cap ok
  simp only [edges,List.length_map,List.length_finRange] at le
  omega

end RCompress.LZ.Wave.Joint.Probe.Normal.DP
