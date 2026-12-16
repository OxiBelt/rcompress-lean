import RCompress.Algorithms.Waves.ProbeTransfer

namespace RCompress.LZ.Wave.Joint.Probe.Normal.DP

structure Entry (n : Nat) where
  order : List (Key n)
  value : Nat × Nat
  deriving Repr, BEq

def compare (n : Nat) : Preference (Entry n) where
  le x y := Under x.value y.value
  dec _ _ := inferInstance
  refl _ := ⟨Nat.le_refl _,Nat.le_refl _⟩
  trans := Under.trans

variable {n : Nat}

def Valid (xs : List (Input n)) (rem : List (Key n)) (x : Entry n) :=
  x.order.Perm rem ∧ x.value = profile xs x.order

def Solved (xs : List (Input n)) (rem : List (Key n)) :=
  (compare n).Frontier (Valid xs rem)

def origin (n : Nat) : List (Entry n) := [⟨[],(0,0)⟩]

def prepend (m : Nat) (key : Key n) (u : Entry n) : Entry n :=
  ⟨key::u.order,Normal.next m u.value⟩

def merge (m : Nat) (rem : List (Key n)) (fetch : Key n → List (Entry n)) :=
  (compare n).prune (rem.flatMap fun j => (fetch j).map (prepend m j))

theorem base (xs : List (Input n)) : Solved xs [] (origin n) := by
  refine ⟨?_,?_,by simp [origin]⟩
  · intro z mem
    obtain rfl := List.mem_singleton.mp mem
    exact ⟨.refl _,(empty xs).symm⟩
  · rintro ⟨ks,v⟩ ⟨p,cost⟩
    change ks.Perm [] at p
    have eq : ks = [] := by simpa using p
    subst ks
    change v = profile xs [] at cost
    rw [empty] at cost
    subst v
    exact ⟨_,List.mem_cons_self,(compare n).refl _⟩

theorem step {xs : List (Input n)} {rem : List (Key n)} {fetch : Key n → List (Entry n)}
    (live : rem ≠ []) (ok : ∀ j ∈ rem, Solved (miss j xs) (rem.erase j) (fetch j)) :
    Solved xs rem (merge xs.length rem fetch) := by
  apply Preference.prune_ok
  · intro z hit
    obtain ⟨j,seen,rest⟩ := List.mem_flatMap.mp hit
    obtain ⟨y,got,rfl⟩ := List.mem_map.mp rest
    obtain ⟨perm,cost⟩ := (ok j seen).valid _ got
    exact ⟨(List.Perm.cons _ perm).trans (List.perm_cons_erase seen).symm,
      by simp only [prepend,cost,recurrence]⟩
  · rintro ⟨qs,v⟩ ⟨perm,eq⟩
    change qs.Perm rem at perm
    change v = profile xs qs at eq
    subst v
    cases qs with
    | nil => exact (live (by simpa using perm.symm)).elim
    | cons j js =>
      have seen := perm.mem_iff.mp List.mem_cons_self
      have tail := (perm.trans (List.perm_cons_erase seen)).cons_inv
      obtain ⟨y,mem,better⟩ := (ok j seen).covers
        ⟨js,profile (miss j xs) js⟩ ⟨tail,rfl⟩
      refine ⟨_,List.mem_flatMap.mpr ⟨j,seen,List.mem_map.mpr ⟨y,mem,rfl⟩⟩,?_⟩
      change Under (Normal.next xs.length y.value) (profile xs (j::js))
      rw [recurrence]
      exact monotone_next _ better

end RCompress.LZ.Wave.Joint.Probe.Normal.DP
