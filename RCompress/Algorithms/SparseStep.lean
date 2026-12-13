import RCompress.Spec.SparseSpec

namespace RCompress.Zstd.FSE.Sparse
open PrefixCode

structure Label where
  tags : List Nat
  total : Nat
  run : Nat
  head : Nat
  body : Nat
  deriving BEq, Repr

def assess (d : Nat) (ev : List Demand) (ks : List Nat) : Label :=
  ⟨ks,mass d ks,lead (distribution d ks),headBits d ks,fee d ev ks⟩

def Label.price (d : Nat) (a : Label) := (4+a.head+7)/8+((2*d+a.body)/8+1)

def choices (d : Nat) (e : Demand) :=
  if e.required then List.range' 1 (d+1) else List.range (d+2)

def extend (d : Nat) (e : Demand) (a : Label) (k : Nat) : Label :=
  if k = 0 then
    if a.total = 0 then a else
    ⟨0::a.tags,a.total,next a.run,toll a.total a.run + a.head,a.body⟩
  else
    let x := count d k
    let t := x.natAbs + a.total
    ⟨k::a.tags,t,0,(putBound (t+1) (x+1).toNat).length + a.head,
      e.uses*min d k + a.body⟩

variable {d k : Nat} {ev : List Demand} {ks : List Nat} {e : Demand}

theorem allowed : k ∈ choices d e ↔ k ≤ d+1 ∧ (k = 0 → e.required = false) := by
  rw [choices]
  split
  next yes => rw [List.mem_range'_1,yes];simp;omega
  next no =>
    rw [List.mem_range,Bool.eq_false_iff.mpr no];simp;omega

theorem nonzero (pos : 0 < k) (cap : k ≤ d+1) (e : Demand) (ev : List Demand)
    (ks : List Nat) : extend d e (assess d ev ks) k = assess d (e::ev) (k::ks) := by
  have nz := (tagged pos cap).1
  have hdr : headBits d (k::ks) =
      (putBound ((count d k).natAbs + mass d ks + 1) (count d k+1).toNat).length + headBits d ks := by
    rw [headBits,mass_cons]
    change (putCounts _ (count d k :: distribution d ks)).length = _
    rw [putCounts,ite_eq_right nz,List.length_append,Nat.add_sub_cancel_left];rfl
  have zero : lead (distribution d (k::ks)) = 0 := by
    simp [distribution,lead,peel,nz,phase]
  simp only [extend,Nat.ne_of_gt pos,↓reduceIte,assess,zero,hdr,mass_cons]
  rfl

theorem skipped (ok : Admissible d ev ks) (e : Demand) :
    extend d e (assess d ev ks) 0 =
      assess d (e::ev) (if ks = [] then [] else 0::ks) := by
  have no : count d 0 = 0 := by simp [count]
  by_cases nil : ks = []
  · subst ks
    simp [extend,assess,mass,distribution,fee,widths,PM.pathCost]
  · have live := mt (nonempty ok).mp nil
    have zero : distribution d (0::ks) = 0 :: distribution d ks := by simp [distribution,no]
    simp only [extend,assess,↓reduceIte,nil,live,mass_cons,no,Int.natAbs_zero,Nat.zero_add,
      zero,advance,headBits,zeroPrice,fee,widths,List.map_cons,Nat.min_zero,PM.path_cons,
      Nat.mul_zero]
    rw [Nat.add_comm (toll ..)]

theorem advance_ok (ok : Admissible d ev ks) (choice : k ∈ choices d e) :
    ∃ more, Admissible d (e::ev) more ∧
      extend d e (assess d ev ks) k = assess d (e::ev) more := by
  obtain ⟨cap,hole⟩ := allowed.mp choice
  by_cases eq : k = 0
  · subst k
    refine ⟨_,?_,skipped ok e⟩
    split
    next empty => subst ks;exact .implicitEnd (hole rfl) ok
    next live => exact .hole (hole rfl) live ok
  · exact ⟨_,.live (by omega) cap ok,nonzero (by omega) cap ..⟩

theorem origin (ok : Admissible d (e::ev) ks) :
    ∃ tail k, Admissible d ev tail ∧ k ∈ choices d e ∧
      mass d tail ≤ mass d ks ∧
      extend d e (assess d ev tail) k = assess d (e::ev) ks := by
  cases ok with
  | implicitEnd off tail =>
    exact ⟨_,0,tail,allowed.mpr ⟨Nat.zero_le _,fun _ => off⟩,Nat.le_refl _,
      by rw [skipped tail e,ite_eq_left rfl]⟩
  | hole off ne tail =>
    exact ⟨_,0,tail,allowed.mpr ⟨Nat.zero_le _,fun _ => off⟩,
      by rw [mass_cons];omega,by rw [skipped tail e,ite_eq_right ne]⟩
  | live pos cap tail =>
    exact ⟨_,_,tail,allowed.mpr ⟨cap,by intro;omega⟩,by rw [mass_cons];omega,
      nonzero pos cap ..⟩

end RCompress.Zstd.FSE.Sparse
