import RCompress.Formats.Deflate.SharedPaths

namespace RCompress.Deflate.Split.Shared
open LZ Reprice RCompress.Deflate.Dynamic

variable {h xs : Bytes} {t : Task h xs} {x : Index} {i n lo : Nat} {a : Buffer}

def erase (s : State t) : Draft := ⟨s.tokens,s.book,s.header⟩

theorem erase_prefer (s u : State t) :
    erase (Reprice.prefer s u) = Split.prefer (erase s) (erase u) := by
  rw [Reprice.prefer,Split.prefer]
  have score (s : State t) : (erase s).score = s.score := rfl
  rw [score,score]
  split <;> rfl

theorem erase_learn (ts : List Token) (path : t.route ts) :
    erase (learn t coder ts path) = train ts := rfl

theorem erase_freeze (s : State t) :
    erase (freeze t s) = {erase s with tokens := t.path s.book (hard xs)} := rfl

theorem step_eq (size : xs.length = n-i) (agrees : x.path i n = t.path)
    (s : State t) (p : Policy) :
    x.pass i n (erase s) p = erase (Reprice.pass coder t s p) := by
  cases p with
  | strict =>
    have eq : hard xs = Index.limit i n := by rw [hard,size];rfl
    simp only [Index.pass,Reprice.pass,erase_prefer,erase_learn,erase_freeze,agrees]
    change Split.prefer {erase s with tokens := t.path s.book (Index.limit i n)}
      (train (t.path s.book (Index.limit i n))) = Split.prefer
        {erase s with tokens := t.path s.book (hard xs)} (train (t.path s.book (hard xs)))
    rw [eq]
  | explore z =>
    simp only [Index.pass,Reprice.pass,erase_prefer,erase_learn,agrees]
    rfl

theorem fold_eq (size : xs.length = n-i) (agrees : x.path i n = t.path)
    (s : State t) (actions : List Policy) :
    actions.foldl (x.pass i n) (erase s) = erase (search coder t s actions) := by
  induction actions generalizing s with
  | nil => rfl
  | cons p ps ih =>
    rw [List.foldl_cons,step_eq size agrees,ih];rfl

theorem next_eq (low : lo ≤ i) (start : i ≤ n) (le : n ≤ a.size)
    (slots depth : Nat) (actions : List Policy) :
    let x := index a slots depth
    let task := indexed (history a i) (segment a i n) slots depth
    let seed := Reprice.first (history a i) (segment a i n) slots depth
    let ts := Bellman.suffix (x.primary.slice lo n) lo n i
    x.optimize i n actions ts = erase (Method.guided.run task (Graph.order limits _ slots depth)
      seed actions) := by
  let x := index a slots depth
  let task := indexed (history a i) (segment a i n) slots depth
  let seed := Reprice.first (history a i) (segment a i n) slots depth
  have agrees : x.path i n = task.path := by funext b z;exact same_prices start le slots depth b z
  have same : Bellman.suffix (x.primary.slice lo n) lo n i = seed.tokens :=
    fixed_path low start le slots depth
  dsimp only
  refine Eq.trans ?_ (congrArg erase (Method.guided.run_eq task (Graph.order limits _ slots depth)
    seed actions)).symm
  rw [Index.optimize,same]
  exact fold_eq (segment_size le i) agrees seed actions

theorem same_menu (low : lo ≤ i) (start : i ≤ n) (le : n ≤ a.size)
    (slots depth : Nat) (actions : List Policy) :
    let x := index a slots depth
    menu x actions (x.primary.slice lo n) lo i n =
      choices (segment a i n) (learned slots depth actions (history a i) (segment a i n)) := by
  dsimp only [menu,choices]
  have raw : (a.extract i n).toList = segment a i n := by
    rw [Array.toList_extract,List.extract_eq_take_drop];rfl
  have raw' : ((index a slots depth).g.input.extract i n).toList = segment a i n := raw
  have eq := next_eq low start le slots depth actions
  have seed := fixed_path low start le slots depth
  dsimp only at eq seed
  rw [raw',eq,seed,segment_size le]
  rfl

end RCompress.Deflate.Split.Shared
