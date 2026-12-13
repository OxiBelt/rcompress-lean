import RCompress.Algorithms.PhaseFrontier

namespace RCompress.Zstd.FSE.Sparse.Frontier

def address (x : Label) := 4*x.total+x.run
def put (data : Array (List Label)) (x : Label) := data.modify (address x) (place x)
def index (d : Nat) (xs : List Label) := xs.foldl put (Array.replicate (4*(2^d+1)) [])
def compact (d : Nat) (xs : List Label) := (index d xs).toList.flatten

variable {k d : Nat} {x : Label} {xs ys : List Label}

theorem length (d : Nat) (xs : List Label) : (index d xs).size = 4*(2^d+1) := by
  have keep (a : Array (List Label)) (zs : List Label) : (zs.foldl put a).size = a.size := by
    induction zs generalizing a with
    | nil => rfl
    | cons z zs ih => rw [List.foldl_cons,ih,put,Array.size_modify]
  rw [index,keep,Array.size_replicate]

theorem lookup (ok : k < 4*(2^d+1)) (xs : List Label) :
    (index d xs)[k]? = some (collect (xs.filter (fun a => address a == k))) := by
  have compute (zs : List Label) (a : Array (List Label)) (seed : List Label) (hit : a[k]? = some seed) :
      (zs.foldl put a)[k]? =
        some ((zs.filter (fun y => address y == k)).foldl (fun old y => place y old) seed) := by
    induction zs generalizing a seed with
    | nil => exact hit
    | cons z zs ih =>
      rw [List.foldl_cons,List.filter_cons]
      by_cases same : address z = k
      · rw [ite_eq_left (beq_iff_eq.mpr same),List.foldl_cons]
        exact ih _ _ (by rw [put,Array.getElem?_modify,ite_eq_left same,hit];rfl)
      · rw [ite_eq_right (mt beq_iff_eq.mp same)]
        exact ih _ _ (by rw [put,Array.getElem?_modify,ite_eq_right same,hit])
  exact compute xs _ [] (by rw [Array.getElem?_replicate,ite_eq_left ok])

theorem line (mem : ys ∈ (index d xs).toList) :
    ∃ k, ys = collect (xs.filter (fun a => address a == k)) := by
  obtain ⟨k,hit⟩ := List.mem_iff_getElem?.mp mem
  rw [Array.getElem?_toList] at hit
  obtain ⟨lt,_⟩ := Array.getElem?_eq_some_iff.mp hit
  rw [length] at lt
  exact ⟨k,Option.some.inj (hit.symm.trans (lookup lt _))⟩

theorem subset (d : Nat) (xs : List Label) : compact d xs ⊆ xs := by
  intro x m
  obtain ⟨ys,mem,inRow⟩ := List.mem_flatten.mp m
  obtain ⟨k,rfl⟩ := line mem
  exact (List.mem_filter.mp ((collected _).2.1 inRow)).1

theorem covers (mem : x ∈ xs) (cap : x.total ≤ 2^d) (fit : x.run < 4) :
    ∃ z ∈ compact d xs, Dominates z x := by
  have hit := lookup (d := d) (show address x < 4*(2^d+1) by unfold address;omega) xs
  obtain ⟨z,found,dom⟩ := (collected (xs.filter (fun a => address a == address x))).2.2 x
    (List.mem_filter.mpr ⟨mem,show (address x == address x) = true by simp⟩)
  exact ⟨z,List.mem_flatten.mpr ⟨_,Array.mem_toList_iff.mpr (Array.mem_of_getElem? hit),found⟩,dom⟩

theorem row_limit (m : ys ∈ (index d xs).toList) (ok : ∀ a ∈ xs, a.run < 4) :
    ys.length ≤ 8 := by
  obtain ⟨k,rfl⟩ := line m
  let members := xs.filter fun a => address a == k
  apply capacity (collected members).1
  have each (a) (h : a ∈ collect members) : 4*a.total+a.run = k ∧ a.run < 4 := by
    obtain ⟨seen,key⟩ := List.mem_filter.mp ((collected members).2.1 h)
    exact ⟨beq_iff_eq.mp key,ok _ seen⟩
  intro a ma b mb
  have := each _ ma
  have := each _ mb
  omega

theorem bound (d : Nat) (ok : ∀ a ∈ xs, a.run < 4) :
    (compact d xs).length ≤ 4*(2^d+1)*8 := by
  have total (ls : List (List Label)) (short : ∀ row ∈ ls, row.length ≤ 8) :
      ls.flatten.length ≤ ls.length*8 := by
    induction ls with
    | nil => simp
    | cons x xs ih =>
      obtain ⟨head,tail⟩ := List.forall_mem_cons.mp short
      rw [List.flatten_cons,List.length_append,List.length_cons]
      specialize ih tail;omega
  have result := total (index d xs).toList (fun _ m => row_limit m ok)
  simpa only [compact,Array.length_toList,length] using result

end RCompress.Zstd.FSE.Sparse.Frontier
