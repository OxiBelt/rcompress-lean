import RCompress.Algorithms.AdaptiveIndex
import RCompress.Algorithms.IntervalSolver

namespace RCompress.LZ.Bellman

def cheaper (left right : Node) := if right.score < left.score then right else left

variable {g a b : Graph} {p : Price} {i : Nat} {value : Values} {x y : Node}

theorem combine (cases : ∀ t, g.Allowed i t ↔ a.Allowed i t ∨ b.Allowed i t)
    (lo : Local a p value i x) (hi : Local b p value i y) :
    Local g p value i (cheaper x y) := by
  rw [cheaper]
  split
  next yes =>
    refine ⟨(cases _).mpr (.inr hi.legal),hi.exact,?_⟩
    intro t mem
    rcases (cases t).mp mem with left | right
    · exact Nat.le_trans (Nat.le_of_lt yes) (lo.lower _ left)
    · exact hi.lower _ right
  next no =>
    refine ⟨(cases _).mpr (.inl lo.legal),lo.exact,?_⟩
    intro t mem
    rcases (cases t).mp mem with left | right
    · exact lo.lower _ left
    · exact Nat.le_trans (Nat.le_of_not_gt no) (hi.lower _ right)

def Separate.restrict {limits other : Limits} (base : Separate limits p)
    (sub : ∀ {d n}, Range other d n → Range limits d n) : Separate other p :=
  ⟨base.lengthCost,base.distanceCost,fun _ _ pos legal => base.agrees _ _ pos (sub legal)⟩

def part (aux : Secondary g) (sorted : g.Ordered) (ordered : OrderedPrice g.limits p)
    (base : Separate g.limits p) (i : Nat) : Solver (aux.first i) p :=
  intervals (aux.first i) p sorted
    (fun _ _ _ pos le ok => ordered _ _ _ pos le (aux.first_subset i ok))
    (base.restrict (aux.first_subset i))

def remainder (aux : Secondary g) (ordered : OrderedPrice g.limits p)
    (base : Separate g.limits p) (i : Nat) : Solver (aux.second i) p :=
  intervals (aux.second i) p aux.sorted
    (fun _ _ _ pos le ok => ordered _ _ _ pos le (aux.second_subset i ok))
    (base.restrict (aux.second_subset i))

def partition (aux : Secondary g) (sorted : g.Ordered)
    (split : ∀ i t, g.Allowed i t ↔ (aux.first i).Allowed i t ∨ (aux.second i).Allowed i t)
    (ordered : OrderedPrice g.limits p) (cost : Separate g.limits p) : Solver g p where
  choose suffix i :=
    let left := part aux sorted ordered cost i
    let right := remainder aux ordered cost i
    cheaper (left.choose suffix i) (right.choose suffix i)
  optimal suffix i live := combine (split i) ((part aux sorted ordered cost i).optimal suffix i live)
    ((remainder aux ordered cost i).optimal suffix i live)

end RCompress.LZ.Bellman

namespace RCompress.LZ.RunEnds
open HashIndex

def key (slots : Nat) (a : Buffer) (lengths : Array Nat) (i : Nat) :=
  let k := atPos lengths i
  let next := (a[i+k]?.getD 0).toNat
  (hash slots a i + 1693*k + 7573*next) % max 1 slots

def secondary (g : Graph) (slots : Nat) (long : 3 ≤ g.limits.minLength) : Secondary g :=
  let lengths := table g.input
  Secondary.make g (atPos lengths) (key slots g.input lengths) (max 1 slots)
    (fun _ => Nat.mod_lt _ (by omega)) (by
      intro i d n ok strict
      have correctAt (j : Nat) : atPos lengths j = count g.input j :=
        (table_exact g.input).2 _ (Nat.zero_le j)
      obtain ⟨legal,pos,back,bound,word⟩ := edge_copy.mp ok.1
      rw [correctAt] at strict
      obtain ⟨eq,fst⟩ := change word bound (by omega) strict
      have length := legal.2.2.1
      have hashEq := same word (by omega) slots
      rw [eq] at fst
      simp only [key,correctAt,eq,fst,hashEq])

end RCompress.LZ.RunEnds
