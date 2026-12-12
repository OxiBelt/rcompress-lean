import RCompress.Algorithms.ForcedOffset

/-! Every next state lies in the five-element envelope. Decode the
    last two components to route a candidate, retaining list order
    and all ties even if several envelope entries are identical. -/
namespace RCompress.Zstd.DP

inductive Slot where
  | aaa | aab | aba | abb | other
  deriving DecidableEq, Repr

def route (base s : Repeats) : Slot :=
  if s.second = base.first then
    if s.third = base.first then .aaa else .aab
  else if s.third = base.first then .aba
  else if s.third = base.second then .abb
  else .other

def recover (base : Repeats) : Slot → Repeats
  | .aaa => ⟨base.first,base.first,base.first⟩
  | .aab => ⟨base.first,base.first,if base.first = base.second then base.third else base.second⟩
  | .aba => ⟨base.first,base.second,base.first⟩
  | .abb => ⟨base.first,base.second,base.second⟩
  | .other => base

variable {b r s : Repeats} {row : Row} {xs : List Label} {x : Label}

theorem recover_route (mem : s ∈ envelope b) : recover b (route b s) = s := by
  cases b
  simp only [envelope,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl <;> simp [route,recover] <;> grind [recover]

theorem injective (a : r ∈ envelope b) (z : s ∈ envelope b) :
    route b r = route b s ↔ r = s := by
  refine ⟨fun h => ?_,fun h => congrArg _ h⟩
  rw [← recover_route a,h,recover_route z]

structure Bins where
  aaa : Option Label := none
  aab : Option Label := none
  aba : Option Label := none
  abb : Option Label := none
  other : Option Label := none

def Bins.read (v : Bins) : Slot → Option Label
  | .aaa => v.aaa
  | .aab => v.aab
  | .aba => v.aba
  | .abb => v.abb
  | .other => v.other

def Bins.write (v : Bins) (i : Slot) (y : Option Label) :=
  match i with
  | .aaa => {v with aaa := y}
  | .aab => {v with aab := y}
  | .aba => {v with aba := y}
  | .abb => {v with abb := y}
  | .other => {v with other := y}

theorem Bins.after (v : Bins) (i j : Slot) (y : Option Label) :
    (v.write i y).read j = if i = j then y else v.read j := by
  cases i <;> cases j <;> rfl

/-- Fold from right to left. The new candidate is earlier and wins a tie. -/
def place (base : Repeats) (x : Label) (v : Bins) :=
  let i := route base x.state
  v.write i (some ((v.read i).elim x (minOn Label.cost x)))

def index (base : Repeats) (xs : List Label) := xs.foldr (place base) ({} : Bins)

theorem select_index (valid : ∀ y ∈ xs, y.state ∈ envelope b) (mem : s ∈ envelope b) :
    (index b xs).read (route b s) = select xs s := by
  induction xs with
  | nil =>
    unfold index
    cases route b s <;> rfl
  | cons x xs ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp valid
    change (place b x (index b xs)).read _ = _
    simp only [place,Bins.after,injective head mem]
    by_cases eq : x.state = s
    · simp [eq,ih tail,select,List.minOn?_cons]
    · simp [eq,ih tail,select]

theorem expansion_ok (price : Nat → Nat) (ok : Coherent row) (q : Request) :
    ∀ y ∈ expand price row q, y.state ∈ envelope (move row.base q.distance) := by
  intro y mem
  obtain ⟨w,hw,edge⟩ := List.mem_flatMap.mp mem
  obtain ⟨⟨v,t⟩,alias,rfl⟩ := List.mem_map.mp edge
  obtain ⟨step,hit⟩ := alias_iff.mp alias
  rw [← hit]
  exact envelope_step (ok.2 _ hw) step

def fill (price : Nat → Nat) (base : Repeats) (q : Request) (x : Label) (v : Bins) :=
  (aliases x.state q.literals q.distance).foldr (fun (a,s) acc =>
    place base (extend price x a s) acc) v

def scatter (price : Nat → Nat) (base : Repeats) (q : Request) (labels : List Label) :=
  labels.foldr (fill price base q) ({} : Bins)

theorem scatter_eq (price : Nat → Nat) (base : Repeats) (q : Request) (row : Row) :
    scatter price base q row.labels = index base (expand price row q) := by
  obtain ⟨r,ys⟩ := row
  simp only [scatter,index,expand]
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    rw [List.foldr_cons,List.flatMap_cons,List.foldr_append,ih,List.foldr_map]
    rfl

/-- The first four keys are already in slot order for distinct a and b.
    The fifth can coincide with an earlier key. Collapse duplicate
    reads without collapsing duplicate outputs. -/
def Bins.drain (v : Bins) (base : Repeats) :=
  if base.first = base.second then
    let last := if base.third = base.first then v.aaa else v.aab
    [v.aaa,v.aaa,v.aaa,v.aaa,last].filterMap id
  else
    let last := if base.third = base.first then v.aba
      else if base.third = base.second then v.abb else v.other
    [v.aaa,v.aab,v.aba,v.abb,last].filterMap id

theorem Bins.drain_eq (v : Bins) (base : Repeats) :
    v.drain base = (envelope base).filterMap (fun z => v.read (route base z)) := by
  obtain ⟨a,b,c⟩ := base
  by_cases ab : a = b
  · subst b
    by_cases ca : c = a <;> simp [drain,route,read,envelope,ca,List.filterMap_cons]
  · by_cases ca : c = a
    · subst c
      simp [drain,route,read,envelope,ab,Ne.symm ab,List.filterMap_cons]
    · by_cases cb : c = b
      · subst c
        simp [drain,route,read,envelope,ab,Ne.symm ab,List.filterMap_cons]
      · simp [drain,route,read,envelope,ab,Ne.symm ab,ca,cb,List.filterMap_cons]

def routeRow (price : Nat → Nat) (row : Row) (q : Request) : Row :=
  let base := move row.base q.distance
  let bins := scatter price base q row.labels
  ⟨base,bins.drain base⟩

private theorem same_keys {α β : Type} {f g : α → Option β} {keys : List α}
    (eq : ∀ k ∈ keys, f k = g k) : keys.filterMap f = keys.filterMap g := by
  induction keys with
  | nil => rfl
  | cons k keys ih =>
    obtain ⟨one,rest⟩ := List.forall_mem_cons.mp eq
    rw [List.filterMap_cons,List.filterMap_cons,one,ih rest]

theorem routed (price : Nat → Nat) (ok : Coherent row) (q : Request) :
    routeRow price row q = advance price row q := by
  unfold routeRow advance
  simp only [scatter_eq,Bins.drain_eq]
  congr 1
  apply same_keys
  intro s mem
  exact select_index (expansion_ok price ok q) mem

end RCompress.Zstd.DP
