import RCompress.Algorithms.RangeTable

namespace RCompress.LZ.Bellman.Kernel

variable {g : Graph} {p : Price} {i : Nat} {t : Token}

def candidates (k : Kernel g p) (i : Nat) :=
  g.seed i :: (k.rows i).flatMap Span.tokens

theorem fold (k : Kernel g p) (f : Values) (i : Nat) (ss : List Span) (sub : ss ⊆ k.rows i)
    (v : Node) :
    ss.foldl (relax (g := g) k.cost f i) v =
      (ss.flatMap Span.tokens).foldl (takeBest (offer p f i)) v := by
  induction ss generalizing v with
  | nil => rfl
  | cons s ss ih =>
    have same := scan_eq (g := g) (i := i) k.cost f s.distance s.lo v (s.hi+1-s.lo)
      (fun n l h => k.legal i s (sub List.mem_cons_self) n l (by omega))
    rw [List.foldl_cons,relax,same,ih (fun _ m => sub (List.mem_cons_of_mem _ m)),
      List.flatMap_cons,List.foldl_append]
    rfl

theorem active (k : Kernel g p) (f : Values) (i : Nat) :
    (k.original.choose f i).first ∈ k.candidates i := by
  rw [original]
  dsimp only
  rw [k.fold f i _ (fun _ h => h)]
  exact (choose_min _ _ _).1

/-- A row optimal at every possible vector necessarily contains
    a cost-minimal representative of every reachable successor.
    Only the desired successor gets a free continuation. -/
theorem sameEnd (k : Kernel g p) (ok : g.Allowed i t) :
    ∃ u ∈ k.candidates i, u.size = t.size ∧ p u ≤ p t := by
  let f := fun j => if j = i+t.size then 0 else p t+1
  have progress := ok.1.move
  have opt := k.original.optimal f i (by omega)
  have low := opt.lower _ ok
  rw [opt.exact] at low
  refine ⟨_,k.active f i,?_⟩
  simp only [offer,f,↓reduceIte,Nat.add_zero] at low
  unfold f
  split at low <;> omega

end RCompress.LZ.Bellman.Kernel
