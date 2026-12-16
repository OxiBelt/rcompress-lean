import RCompress.Formats.Brotli.Reference.DistanceCover

namespace RCompress.Brotli.Singleton
open Wire Encode

/-- Invert only the affine extra field at a given symbol. This
    scans every nominal symbol and does not use the distance classifier. -/
def atSymbol (p : Distances) (d j : Nat) : Index :=
  ⟨j,(d-p.resolve {} j 0)/p.scale⟩

theorem reconstruct {p : Distances} {i : Index} {d : Nat} (ok : i.Valid p {} d) :
    atSymbol p d i.code = i := by
  obtain ⟨j,x⟩ := i
  have fit : x < 2^p.bits j := ok.2.1
  have exact : p.resolve {} j x = d := ok.2.2.1
  have pos : 0 < p.scale := Nat.two_pow_pos _
  suffices (d-p.resolve {} j 0)/p.scale = x by
    simp [atSymbol,this]
  have eq : d = p.resolve {} j 0 + p.scale*x := by
    by_cases near : j < p.afterDirect
    · rw [Distances.bits,ite_eq_left near,Nat.pow_zero] at fit
      have z : x = 0 := by omega
      subst x;simpa using exact.symm
    · have far : ¬j < 16 := by unfold Distances.afterDirect at near;omega
      rw [← exact]
      simp only [Distances.resolve,ite_eq_right near,ite_eq_right far,Distances.fromExtra,
        Nat.add_zero,Nat.add_mul,Nat.mul_comm x p.scale]
      omega
  rw [eq,Nat.add_sub_cancel_left,Nat.mul_div_cancel_left _ pos]

def checks (l : Bool) (c : ConfigId) (d : Nat) (i : Index) : Bool :=
  let p := params l c
  decide (p.allowed i.code ∧ i.extra < 2^p.bits i.code ∧
    p.resolve {} i.code i.extra = d ∧ 0 < d)

def enumerate (l : Bool) (d : Nat) :=
  configs.flatMap fun c =>
    let p := params l c
    ((List.range p.alphabet).filterMap fun j =>
      let i := atSymbol p d j
      if checks l c d i then some (c,i) else none)

theorem enumerates {l : Bool} {d : Nat} {c : ConfigId} {i : Index} :
    (c,i) ∈ enumerate l d ↔ legal l c i d := by
  rw [enumerate,List.mem_flatMap]
  constructor
  · rintro ⟨q,_,h⟩
    obtain ⟨j,_,eq⟩ := List.mem_filterMap.mp h
    dsimp only at eq
    split at eq
    next yes =>
      cases eq
      simp only [checks,decide_eq_true_eq] at yes
      exact yes
    next => contradiction
  · intro ok
    refine ⟨c,has c,List.mem_filterMap.mpr ⟨i.code,List.mem_range.mpr ok.1.1,?_⟩⟩
    dsimp only
    rw [reconstruct ok,ite_eq_left (show checks l c d i by simp only [checks,decide_eq_true_eq];exact ok)]

end RCompress.Brotli.Singleton
