import RCompress.Algorithms.Waves.ProbeFactorial

namespace RCompress.LZ.Wave.Joint.Probe.Normal

def menu (n : Nat) : List (Form n) := .header :: (orders n).map Form.fees

theorem menu_iff {n : Nat} {f : Form n} : f ∈ menu n ↔ f.Valid := by
  cases f with
  | header => simp [menu,Form.Valid]
  | fees xs => simp [menu,Form.Valid,catalogue]

theorem size (n : Nat) : (menu n).length = factorial n+1 ∧ (menu n).Nodup := by
  rw [menu,List.length_cons,List.length_map,(count n).1,List.nodup_cons]
  refine ⟨rfl,by simp,?_⟩
  apply List.pairwise_map.mpr
  exact List.Pairwise.imp (fun ne eq => ne (Form.fees.inj eq)) (count n).2

theorem suffices_for {n : Nat} {t : Tree n} (ok : t.Exact) :
    ∃ f ∈ menu n, ∀ h a x, Regret h a f.tree x ≤ Regret h a t x := by
  obtain ⟨f,valid,less⟩ := normal ok
  exact ⟨f,menu_iff.mpr valid,fun h a x => Nat.sub_le_sub_right
    (Oracle.monotone h a (less x)) _⟩

variable {n : Nat} (h a : Nat) (xs : List (Input n))

def values := (menu n).map fun f => Oracle.Offer.mk f.tree (Oracle.score h a f.tree xs)
def front := (Oracle.order n).prune (values h a xs)

theorem certified : (Oracle.order n).Frontier (Oracle.Good h a xs) (front h a xs) := by
  apply Preference.prune_ok
  · intro v seen
    obtain ⟨f,mem,rfl⟩ := List.mem_map.mp seen
    exact ⟨Form.exact (menu_iff.mp mem),rfl⟩
  · rintro z ⟨ok,eq⟩
    obtain ⟨u,hit,better⟩ := suffices_for ok
    refine ⟨_,List.mem_map.mpr ⟨u,hit,rfl⟩,?_⟩
    change Under (Oracle.score h a u.tree xs) z.value
    rw [eq]
    exact Oracle.weak h a xs (better h a)

end RCompress.LZ.Wave.Joint.Probe.Normal
