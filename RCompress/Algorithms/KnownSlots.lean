import RCompress.Algorithms.KnownIndex

namespace RCompress.Deflate.Screen.Residual.Known
open LZ

def tailRep (p i : Nat) : Meter :=
  if i = 0 then ⟨9,90,0⟩
  else
    let e := decode i
    let n := 10-e.k
    let a := if e.width > 0 ∨ n = 6 ∧ e.prior then 7*n+15
      else if e.prior then 7*n+18 else 10*n
    ⟨n,a,(16-e.width-p%8)%8⟩

def validTail (p i : Nat) :=
  let s := tailRep p i
  decide (Form s ∧ ¬ strong s ∧ numberAt s p = full+i)

theorem tails : (List.range 8).all (fun p => (List.range 22).all (validTail p)) := by
  decide +kernel

theorem samePos (s : Meter) (p : Nat) :
    numberAt s (p%8) = numberAt s p := by
  have eq : (s.phase+p%8)%8 = (s.phase+p)%8 := by omega
  have same : reply s (p%8) = reply s p := by rw [reply,reply,check,check,eq]
  have pay : allowance s (p%8) = allowance s p := by
    simp only [allowance]
    rw [eq]
  rw [numberAt,numberAt,stop,stop,rawEnd,rawEnd,same,pay]

theorem tailAt {i : Nat} (small : i < 22) (p : Nat) :
    Form (tailRep p i) ∧ numberAt (tailRep p i) p = full+i := by
  have ready := List.all_eq_true.mp
    (List.all_eq_true.mp tails _ (List.mem_range.mpr (Nat.mod_lt p (by decide : 0 < 8))))
    i (List.mem_range.mpr small)
  have ee : tailRep (p%8) i = tailRep p i := by simp [tailRep]
  simp only [validTail,ee,samePos,decide_eq_true_eq] at ready
  exact ⟨ready.1,ready.2.2⟩

abbrev Idx := Fin width

def rep (p : Nat) (i : Idx) :=
  if i.val < full then representativeAt (expand i.val) else tailRep p (i.val-full)

theorem rep_ok (p : Nat) (i : Idx) : Form (rep p i) ∧ numberAt (rep p i) p = i.val := by
  rw [rep];split
  next short =>
    obtain ⟨valid,on,eq⟩ := of_decide_eq_true
      (List.all_eq_true.mp kept i.val (List.mem_range.mpr short))
    obtain ⟨ok,hit⟩ := slot valid
    exact ⟨ok,by rw [numberAt,ite_eq_left on,hit,eq]⟩
  next late =>
    have max : i.val < 609 := i.isLt
    obtain ⟨ok,eq⟩ := tailAt (i := i.val-full) (by unfold full;omega) p
    exact ⟨ok,by rw [eq];omega⟩

def sample (p : Nat) (i : Idx) := realize (rep p i)

theorem hits (p : Nat) (i : Idx) : consume start (sample p i) = rep p i :=
  enough (rep_ok p i).1

end RCompress.Deflate.Screen.Residual.Known
