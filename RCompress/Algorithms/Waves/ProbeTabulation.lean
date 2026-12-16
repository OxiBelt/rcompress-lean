import RCompress.Algorithms.Waves.ProbeSubsets

namespace RCompress.LZ.Wave.Joint.Probe.Normal.DP
variable {n : Nat}
abbrev Bank (n : Nat) := List (List (Key n) × List (Entry n))

def get (qs : List (Key n)) : Bank n → List (Entry n)
  | [] => []
  | (keys,vs)::tail => if qs = keys then vs else get qs tail

theorem value (qs : List (Key n)) (ss : List (List (Key n)))
    (f : List (Key n) → List (Entry n)) (mem : qs ∈ ss) :
    get qs (ss.map (fun ks => (ks,f ks))) = f qs := by
  induction ss with
  | nil => contradiction
  | cons ks ss ih =>
    rw [List.map_cons,get]
    split
    next eq => rw [eq]
    next ne => exact ih (List.mem_cons.mp mem |>.resolve_left ne)

def update (prev : Bank n) (xs : List (Input n)) (qs : List (Key n)) :=
  merge (pending xs qs).length qs (fun j => get (qs.erase j) prev)

def run (states : List (List (Key n))) (xs : List (Input n)) : Nat → Bank n
  | 0 => [([],origin n)]
  | d+1 =>
    let last := run states xs d
    (layer states (d+1)).map (fun qs => (qs,update last xs qs))

def solve (xs : List (Input n)) :=
  get (edges n) (run (subsets (edges n)) xs n)

theorem cell (xs : List (Input n)) {qs : List (Key n)} {d : Nat}
    (inKeys : qs.Sublist (edges n)) (len : qs.length = d) :
    Solved (pending xs qs) qs (get qs (run (subsets (edges n)) xs d)) := by
  induction d generalizing qs with
  | zero =>
    obtain rfl := List.length_eq_zero_iff.mp len
    rw [run,get,ite_eq_left rfl]
    exact base _
  | succ d ih =>
    have key : qs ∈ layer (subsets (edges n)) (d+1) := layer_eq.mpr ⟨inKeys,len⟩
    rw [run,value _ _ (update _ xs) key]
    apply step (by intro eq;simp [eq] at len)
    intro j hit
    have someKey : j ≠ none := by
      rintro rfl
      exact header n (inKeys.subset hit)
    rw [← erase xs ((distinct n).sublist inKeys) someKey]
    exact ih (List.erase_sublist.trans inKeys)
      (by rw [List.length_erase_of_mem hit,len];rfl)

theorem solved (xs : List (Input n)) : Solved xs (edges n) (solve xs) := by
  have eq := cell xs (List.Sublist.refl (edges n)) (d := n) (by simp [edges])
  rwa [initial] at eq

end RCompress.LZ.Wave.Joint.Probe.Normal.DP
