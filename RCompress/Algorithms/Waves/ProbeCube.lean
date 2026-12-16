import RCompress.Algorithms.Waves.ProbeTrees

namespace RCompress.LZ.Wave.Joint.Probe.Oracle
variable {n : Nat}

def write (j : Key n) (b : Bool) (x : Input n) : Input n :=
  fun k => if k = j then b else x k

def cube : List (Key n) → List (Input n)
  | [] => [blank n]
  | j::ks =>
    let old := cube ks
    old.map (write j false) ++ old.map (write j true)

theorem count (ks : List (Key n)) : (cube ks).length = 2^ks.length := by
  induction ks with
  | nil => rfl
  | cons j ks ih => simp [cube,ih,Nat.pow_succ,Nat.mul_two]

theorem captured (x : Input n) (ks : List (Key n)) : Tree.capture ks x ∈ cube ks := by
  induction ks with
  | nil =>
    rw [cube,List.mem_singleton]
    funext i;simp [Tree.capture,blank]
  | cons j ks ih =>
    have eq : Tree.capture (j :: ks) x = write j (x j) (Tree.capture ks x) := by
      funext i
      by_cases same : i = j <;> simp [Tree.capture,write,same]
    rw [cube,eq,List.mem_append]
    cases x j
    · exact .inl (List.mem_map.mpr ⟨_,ih,rfl⟩)
    · exact .inr (List.mem_map.mpr ⟨_,ih,rfl⟩)

theorem outside {ks : List (Key n)} {x : Input n} {j : Key n}
    (h : x ∈ cube ks) (off : j ∉ ks) : x j = false := by
  induction ks generalizing x with
  | nil =>
    obtain rfl := List.mem_singleton.mp h
    rfl
  | cons k ks ih =>
    simp only [List.mem_cons,not_or] at off
    rw [cube,List.mem_append] at h
    rcases h with hit|hit <;> obtain ⟨y,mem,rfl⟩ := List.mem_map.mp hit <;>
      simp [write,off.1,ih mem off.2]

theorem unique {ks : List (Key n)} (ok : ks.Nodup) : (cube ks).Nodup := by
  induction ks with
  | nil => simp [cube]
  | cons j ks ih =>
    obtain ⟨fresh,uniq⟩ := List.nodup_cons.mp ok
    have yes := ih uniq
    have inj (v : Bool) : ((cube ks).map (write j v)).Nodup := by
      apply List.pairwise_map.mpr
      refine List.Pairwise.imp_of_mem (p := yes) ?_
      intro a b one two neq eq
      apply neq
      funext i
      by_cases test : i = j
      · subst i
        rw [outside one fresh,outside two fresh]
      · simpa [write,test] using congrFun eq i
    rw [cube,List.nodup_append]
    refine ⟨inj false,inj true,?_⟩
    intro a one b two eq
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp one
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp two
    have := congrFun eq j
    simp [write] at this

def keys (n : Nat) : List (Key n) := none :: edges n
def all (n : Nat) := cube (keys n)
def library (n : Nat) := trees (n+1) (keys n) (all n)

theorem key (j : Key n) : j ∈ keys n := by
  cases j with
  | none => exact List.mem_cons_self
  | some i => exact List.mem_cons_of_mem _ (edge_mem i)

theorem full (x : Input n) : x ∈ all n := by
  have eq : Tree.capture (keys n) x = x := by funext i;simp [Tree.capture,key]
  exact eq ▸ captured x (keys n)

theorem size (n : Nat) : (all n).length = 2^(n+1) := by
  rw [all,count];simp [keys,edges]

theorem nodup (n : Nat) : (all n).Nodup := by
  refine unique (List.nodup_cons.mpr ⟨header _,?_⟩)
  apply List.pairwise_map.mpr
  exact List.Pairwise.imp (fun diff eq => diff (Option.some.inj eq)) (List.nodup_finRange _)

theorem correct {t : Tree n} (h : t ∈ library n) : t.Exact :=
  fun x => valid h x (full x)

end RCompress.LZ.Wave.Joint.Probe.Oracle
