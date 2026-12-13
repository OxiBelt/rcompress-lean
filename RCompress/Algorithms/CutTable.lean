import RCompress.Spec.CutGraph

namespace RCompress.Cut
variable {α : Type}

abbrev Table (α : Type) := Array (Label α)

def atCut (a : Table α) (i : Nat) : Label α := a[i]?.getD {}

def candidate (g : Graph α) (a : Table α) (e : Edge α) := append g e (atCut a e.src)

def choose (g : Graph α) (a : Table α) (j : Nat) :=
  ((g.incoming (j+1)).map (candidate g a)).minOn Label.cost
    (by simpa using g.total j)

def Memo (g : Graph α) (a : Table α) := ∀ i, i < a.size → Best g i (atCut a i)

variable {a : Table α} {g : Graph α} {j : Nat}

theorem choose_best (memo : Memo g a) (enough : j < a.size) :
    Best g (j+1) (choose g a j) := by
  have hit : choose g a j ∈ (g.incoming (j+1)).map (candidate g a) := List.minOn_mem
  constructor
  · obtain ⟨e,mem,eq⟩ := List.mem_map.mp hit
    have := g.earlier j e mem
    rw [← eq]
    exact Path.edge mem (memo e.src (by omega)).path
  · intro y valid
    cases valid with
    | @edge j e x legal prior =>
      have lt := g.earlier j e legal
      have small := (memo e.src (by omega)).least x prior
      have mem := List.mem_map_of_mem (f := candidate g a) legal
      exact Nat.le_trans (List.apply_minOn_le_of_mem (f := Label.cost) mem)
        (g.mono _ _ _ small)

def push (g : Graph α) (a : Table α) := a.push (choose g a (a.size-1))

theorem pushed (memo : Memo g a) (pos : 0 < a.size) : Memo g (push g a) := by
  intro i lt
  simp only [push,Array.size_push] at lt
  by_cases earlier : i < a.size
  · simpa [push,atCut,earlier,Array.getElem?_push_lt earlier] using memo i earlier
  have eq : i = a.size := by omega
  subst i
  have ok := choose_best (j := a.size-1) memo (by omega)
  rw [Nat.sub_add_cancel pos] at ok
  simpa [push,atCut] using ok

def loop (g : Graph α) (a : Table α) : Nat → Table α
  | 0 => a
  | n+1 => loop g (push g a) n

theorem loop_best (memo : Memo g a) (pos : 0 < a.size) (n : Nat) :
    Memo g (loop g a n) ∧ (loop g a n).size = a.size+n := by
  induction n generalizing a with
  | zero => exact ⟨memo,rfl⟩
  | succ n ih =>
    obtain ⟨ok,len⟩ := ih (pushed memo pos) (by simp [push])
    rw [loop,len,push,Array.size_push]
    exact ⟨ok,by omega⟩

def solve (g : Graph α) (n : Nat) := atCut (loop g #[{}] n) n

theorem solved (g : Graph α) (n : Nat) : Best g n (solve g n) := by
  have empty : Memo g #[{}] := by
    intro i lt
    have : i = 0 := by simp at lt;omega
    subst i;exact origin_best _
  obtain ⟨ok,len⟩ := loop_best empty (by simp) n
  exact ok n (by rw [len];simp)

end RCompress.Cut
