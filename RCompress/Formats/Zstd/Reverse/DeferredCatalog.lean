import RCompress.Formats.Zstd.Reverse.DeferredWidth
import RCompress.Algorithms.Waves.SearchSpace

namespace RCompress.Zstd.Backward.Deferred.Catalog
open LZ Wave Wave.Joint

def bit := [false,true]
def flags2 := cross bit bit
def flags3 := cross bit flags2
def flags5 := cross bit (cross bit flags3)

def aa (a : Nat) := flags2.map fun (x,t) => Pattern.one a x t
def ab (a b : Nat) := flags3.map fun (x,y,t) => Pattern.two a b x y t
def abc (a b c : Nat) := flags5.map fun (x,y,z,t,f) => Pattern.three a b c x y z t f

def first (xs : List Nat) := xs.flatMap aa
def second (xs : List Nat) := xs.flatMap fun a => (xs.erase a).flatMap (ab a)
def third (xs : List Nat) := xs.flatMap fun a =>
  (xs.erase a).flatMap fun b => ((xs.erase a).erase b).flatMap (abc a b)

def all (xs : List Nat) := Pattern.nil :: (first xs ++ second xs ++ third xs)

theorem bits (b : Bool) : b ∈ bit := by cases b <;> simp [bit]

theorem first_ok (a : Nat) (x t : Bool) : Pattern.one a x t ∈ aa a :=
  List.mem_map.mpr ⟨_,Joint.member (bits x) (bits t),rfl⟩

theorem second_ok (a b : Nat) (x y t : Bool) : Pattern.two a b x y t ∈ ab a b :=
  List.mem_map.mpr ⟨_,Joint.member (bits x) (Joint.member (bits y) (bits t)),rfl⟩

theorem third_ok (a b c : Nat) (x y z t f : Bool) :
    Pattern.three a b c x y z t f ∈ abc a b c :=
  List.mem_map.mpr ⟨_,Joint.member (bits x) (Joint.member (bits y)
    (Joint.member (bits z) (Joint.member (bits t) (bits f)))),rfl⟩

variable {xs : List Nat} {p : Pattern}

theorem complete (uniq : xs.Nodup) (ok : p.Valid) (fit : p.targets ⊆ xs) : p ∈ all xs := by
  cases p with
  | nil => exact List.mem_cons_self
  | one a x t =>
    exact List.mem_cons_of_mem _ (List.mem_append.mpr (.inl (List.mem_append.mpr (.inl
      (List.mem_flatMap.mpr ⟨a,fit List.mem_cons_self,first_ok ..⟩)))))
  | two a b x y t =>
    have ne : b ≠ a := by simp [Pattern.Valid,Pattern.targets] at ok;grind
    have bmem := uniq.mem_erase_iff.mpr ⟨ne,fit (by simp [Pattern.targets])⟩
    have h : Pattern.two a b x y t ∈ second xs :=
      List.mem_flatMap.mpr ⟨a,fit List.mem_cons_self,List.mem_flatMap.mpr ⟨_,bmem,second_ok ..⟩⟩
    exact List.mem_cons_of_mem _ (List.mem_append.mpr (.inl (List.mem_append.mpr (.inr h))))
  | three a b c x y z t f =>
    have ⟨ba,cb,ca⟩ : b ≠ a ∧ c ≠ b ∧ c ≠ a := by simp [Pattern.Valid,Pattern.targets] at ok;grind
    have bmem := uniq.mem_erase_iff.mpr ⟨ba,fit (by simp [Pattern.targets])⟩
    have cmem := (uniq.erase a).mem_erase_iff.mpr
      ⟨cb,uniq.mem_erase_iff.mpr ⟨ca,fit (by simp [Pattern.targets])⟩⟩
    have h : Pattern.three a b c x y z t f ∈ third xs :=
      List.mem_flatMap.mpr ⟨a,fit List.mem_cons_self,List.mem_flatMap.mpr
        ⟨_,bmem,List.mem_flatMap.mpr ⟨_,cmem,third_ok ..⟩⟩⟩
    exact List.mem_cons_of_mem _ (List.mem_append.mpr (.inr h))

theorem valid (uniq : xs.Nodup) (hit : p ∈ all xs) : p.Valid ∧ p.targets ⊆ xs := by
  simp only [all,first,second,third,List.mem_cons,List.mem_append,List.mem_flatMap] at hit
  rcases hit with rfl|((⟨a,ha,h⟩|⟨a,ha,b,hb,h⟩)|⟨a,ha,b,hb,c,hc,h⟩)
  · simp [Pattern.Valid,Pattern.targets]
  · obtain ⟨⟨_,_⟩,_,rfl⟩ := List.mem_map.mp h
    simp [Pattern.Valid,Pattern.targets,ha]
  · obtain ⟨⟨_,_,_⟩,_,rfl⟩ := List.mem_map.mp h
    have ⟨ne,mem⟩ := uniq.mem_erase_iff.mp hb
    simp [Pattern.Valid,Pattern.targets,ha,mem,Ne.symm ne]
  · obtain ⟨⟨_,_,_,_,_⟩,_,rfl⟩ := List.mem_map.mp h
    have ⟨ba,mb⟩ := uniq.mem_erase_iff.mp hb
    have ⟨cb,mem⟩ := (uniq.erase a).mem_erase_iff.mp hc
    have ⟨ca,mc⟩ := uniq.mem_erase_iff.mp mem
    simp [Pattern.Valid,Pattern.targets,ha,mb,mc,Ne.symm ba,Ne.symm ca,Ne.symm cb]

theorem exact {cap : Nat} : p ∈ all (LZ.through cap) ↔ p.Valid ∧ p.Fits cap := by
  have uniq : (LZ.through cap).Nodup := List.nodup_range' ..
  constructor
  · intro h
    have ⟨one,two⟩ := valid uniq h
    exact ⟨one,fun _ mem => LZ.mem_through.mp (two mem)⟩
  · rintro ⟨one,two⟩
    exact complete uniq one (fun _ mem => LZ.mem_through.mpr (two _ mem))

end RCompress.Zstd.Backward.Deferred.Catalog
