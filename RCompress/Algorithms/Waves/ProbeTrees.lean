import RCompress.Algorithms.Waves.ProbeMinimax

namespace RCompress.LZ.Wave.Joint.Probe.Oracle
variable {n : Nat}

def sample (xs : List (Input n)) := xs.headD (blank n)

def same (xs : List (Input n)) :=
  xs.all fun x => (List.finRange n).all fun i => output (sample xs) i == output x i

def branch (xs : List (Input n)) (key : Key n) (b : Bool) :=
  xs.filter fun x => x key == b

def join (key : Key n) (left right : Tree n) : Tree n :=
  .ask key fun b => if b then right else left

/-- Synthesize query candidates by separating a finite truth table. -/
def trees : Nat → List (Key n) → List (Input n) → List (Tree n)
  | 0,_,xs => if same xs then [.done (output (sample xs))] else []
  | fuel+1,ks,xs =>
    if same xs then [.done (output (sample xs))] else
    ks.flatMap fun j =>
      let rest := ks.erase j
      let ls := trees fuel rest (branch xs j false)
      let rs := trees fuel rest (branch xs j true)
      ls.flatMap fun l => rs.map (join j l)

def Correct (t : Tree n) (xs : List (Input n)) := ∀ x ∈ xs, t.run x = output x

theorem constant {xs : List (Input n)} :
    same xs ↔ ∀ x ∈ xs, output (sample xs) = output x := by
  simp only [same,List.all_eq_true,List.mem_finRange,forall_const,beq_iff_eq]
  exact ⟨fun h x mem => funext (h x mem),fun h x mem => congrFun (h x mem)⟩

theorem valid {xs : List (Input n)} {ks : List (Key n)} {t : Tree n} {fuel : Nat}
    (seen : t ∈ trees fuel ks xs) : Correct t xs := by
  induction fuel generalizing t xs ks with
  | zero =>
    rw [trees] at seen
    split at seen
    next ok =>
      obtain rfl := List.mem_singleton.mp seen
      exact constant.mp ok
    next => contradiction
  | succ f ih =>
    rw [trees] at seen
    split at seen
    next ok =>
      obtain rfl := List.mem_singleton.mp seen
      exact constant.mp ok
    next =>
      obtain ⟨j,_,mem⟩ := List.mem_flatMap.mp seen
      obtain ⟨l,u,hit⟩ := List.mem_flatMap.mp mem
      obtain ⟨r,v,rfl⟩ := List.mem_map.mp hit
      intro x yes
      rw [join,Tree.run]
      cases eq : x j
      · exact ih u x (List.mem_filter.mpr ⟨yes,by simp [eq]⟩)
      · exact ih v x (List.mem_filter.mpr ⟨yes,by simp [eq]⟩)

end RCompress.LZ.Wave.Joint.Probe.Oracle
