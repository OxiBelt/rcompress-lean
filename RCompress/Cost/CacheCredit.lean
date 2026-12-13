import RCompress.Algorithms.CutSchedule

namespace RCompress.Retention.Cut
variable {S V : Type} [DecidableEq S]

def hits (s : S) : List (Action S V) → Nat
  | [] => 0
  | a::as => hits s as + if a.state = s then 1 else 0

theorem priced (t : Index S V) (shared : S) (menu : List (Action S V)) :
    (search t shared menu).visits + hits shared menu * t.cells.length ≤
    menu.length*t.cells.length := by
  induction menu with
  | nil => simp [search,hits]
  | cons a as ih =>
    rw [search,hits,List.length_cons,Nat.succ_mul,Nat.add_mul]
    dsimp only
    by_cases common : a.state = shared
    · have free (inc : Option (Quote S V)) : (tryEntry t shared a inc).visits = 0 := by
        simp only [tryEntry,lookup,common,↓reduceIte]
        split <;> rfl
      rw [free,ite_eq_left common,Nat.one_mul];omega
    · rw [ite_eq_right common,Nat.zero_mul]
      have := entry_limit t shared a (search t shared as).value;omega

/-- Length of the suffix, and the number of eager visits which exact
    matches to this cache key cannot require. -/
def credit (s : S) : List (Guide S V) → Nat × Nat
  | [] => (0,0)
  | g::gs =>
    let later := credit s gs
    (later.1+1,later.2+hits s g.row.menu * later.1)

theorem cover (shared : S) (gs : List (Guide S V)) :
    (credit shared gs).1 = gs.length ∧
    (compile shared gs).visits + (credit shared gs).2 ≤
      prep (gs.map Guide.row) + gs.length := by
  induction gs with
  | nil => exact ⟨rfl,Nat.le_refl _⟩
  | cons g gs ih =>
    have cut := priced (compile shared gs) shared g.row.menu
    rw [depth] at cut
    simp only [compile_cons,push,credit,ih.1,List.length_cons,List.map_cons,prep,visits,
      List.length_map]
    exact ⟨True.intro,by omega⟩

def route (gs : List (Guide S V)) (common start : S) :=
  let c := credit common gs
  if c.1 ≤ c.2 then common else start

theorem guarded (gs : List (Guide S V)) (common start : S) :
    (query gs (route gs common start) start).2 ≤ work (gs.map Guide.row) := by
  rw [route]
  split
  next worth =>
    have free := cover common gs
    have maxCost := lookup_limit (compile common gs) common start none
    rw [depth] at maxCost
    rw [work,visits,List.length_map]
    dsimp only [query]
    omega
  next =>
    simpa using extra gs start start

end RCompress.Retention.Cut
