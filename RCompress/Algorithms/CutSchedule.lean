import RCompress.Algorithms.CutIndex

namespace RCompress.Retention.Cut
variable {S V : Type}

/-- A lower bound for retaining the incoming state. The replacement
    lower bound is obtained from the already solved menu. -/
structure Guide (S V : Type) where
  row : Row S V
  floor : Nat
  admissible : ∀ s, floor ≤ (row.hold s).fee

def empty : Index S V := ⟨[],0,⟨0,0,[]⟩,0⟩

def lower (base : Nat) (o : Option (Quote S V)) :=
  match o with
  | none => base
  | some q => min base q.cost

theorem lower_le {base : Nat} {q : Quote S V} (ok : base ≤ q.cost)
    (o : Option (Quote S V)) : lower base o ≤ (pick o q).cost := by
  cases o with
  | none => exact ok
  | some a =>
    rw [lower,pick];split
    · exact Nat.min_le_right ..
    · exact Nat.le_trans (Nat.min_le_left ..) ok

variable [DecidableEq S]

def push (shared : S) (g : Guide S V) (t : Index S V) : Index S V :=
  let found := search t shared g.row.menu
  let stage := (⟨g.row.hold,found.value⟩ : Stage S V)
  let reuse := pick found.value (t.cached.stay (g.row.hold shared).fee)
  ⟨⟨stage,t.floor⟩ :: t.cells,lower (g.floor + t.floor) found.value,
    reuse,t.visits + found.visits + 1⟩

def compile (shared : S) (rows : List (Guide S V)) :=
  rows.reverse.foldl (fun t r => push shared r t) empty

variable {t : Index S V} {shared : S} {rs : List (Row S V)}

theorem push_ok (ok : t.Valid shared rs) (g : Guide S V) :
    (push shared g t).Valid shared (g.row::rs) := by
  have agree : (search t shared g.row.menu).value =
      (alternatives g.row (build rs)).minOn? Quote.cost := search_eq ok _
  have eq := ok.1
  have low := ok.2.2.1
  simp only [Index.Valid,push,agree,List.map_cons,build,eq,Sound]
  refine ⟨True.intro,⟨fun s => low s,ok.2.1⟩,fun s => ?_,?_⟩
  · rw [equation]
    exact lower_le (Nat.add_le_add (g.admissible s) (low s)) _
  · rw [equation,ok.2.2.2]

theorem compile_cons (s : S) (g : Guide S V) (gs : List (Guide S V)) :
    compile s (g::gs) = push s g (compile s gs) := by
  simp [compile]

theorem correct (s : S) (gs : List (Guide S V)) :
    (compile s gs).Valid s (gs.map Guide.row) := by
  induction gs with
  | nil => exact ⟨rfl,trivial,fun _ => Nat.zero_le _,rfl⟩
  | cons g gs ih =>
    rw [compile_cons,List.map_cons];exact push_ok ih g

def query (gs : List (Guide S V)) (shared s : S) : Quote S V × Nat :=
  let t := compile shared gs
  let out := lookup t shared s none
  (out.value.getD ⟨0,0,[]⟩,t.visits + out.visits)

theorem same (gs : List (Guide S V)) (shared s : S) :
    (query gs shared s).1 = solve (gs.map Guide.row) s := by
  simp only [query,lookup_eq (correct shared gs),trim,allowed,Option.all_none,↓reduceIte,
    Option.getD_some]

theorem depth (s : S) (gs : List (Guide S V)) : (compile s gs).cells.length = gs.length := by
  have h := congrArg List.length (correct s gs).1
  simpa only [List.length_map,Retention.length] using h

theorem count (s : S) (gs : List (Guide S V)) :
    (compile s gs).visits ≤ prep (gs.map Guide.row) + gs.length := by
  induction gs with
  | nil => exact Nat.le_refl _
  | cons g gs ih =>
    have limit := search_limit (compile s gs) s g.row.menu
    rw [depth] at limit
    rw [compile_cons,List.map_cons,prep,visits,List.length_map,List.length_cons]
    change (compile s gs).visits + (search (compile s gs) s g.row.menu).visits + 1 ≤ _
    omega

theorem extra (gs : List (Guide S V)) (shared s : S) :
    (query gs shared s).2 ≤ work (gs.map Guide.row) + (if s = shared then 0 else gs.length) := by
  have built := count shared gs
  have limit := lookup_limit (compile shared gs) shared s none
  rw [depth] at limit
  rw [work,visits,List.length_map]
  simp only [query]
  split
  next same =>
    rw [lookup,ite_eq_left same]
    simpa using built
  next => omega

end RCompress.Retention.Cut
