import RCompress.Algorithms.SameEnd
import RCompress.Algorithms.StopGraph

namespace RCompress.LZ

def Span.clip (s : Span) (more : Nat) := {s with hi := min s.hi more}

theorem Span.mem_clip {s : Span} {more : Nat} {t : Token} :
    t ∈ (s.clip more).tokens ↔ t ∈ s.tokens ∧ t.size ≤ more := by
  cases t with
  | lit => simp [Span.no_literal]
  | copy => simp only [Span.mem,Span.contains,clip,Token.size,Nat.le_min,and_assoc]

namespace Bellman.Kernel
variable {g : Graph} {p : Price} {i n : Nat} {t : Token}

def listAt (k : Kernel g p) (n i : Nat) :=
  (k.rows i).flatMap fun s => (s.clip (n-i)).tokens

def limited (k : Kernel g p) (n i : Nat) := g.seed i :: k.listAt n i

theorem at_eq (k : Kernel g p) (lt : i < n) :
    t ∈ k.limited n i ↔ t ∈ k.candidates i ∧ i+t.size ≤ n := by
  simp only [limited,candidates,listAt,List.mem_cons,List.mem_flatMap,Span.mem_clip]
  have seed : i+(g.seed i).size ≤ n := lt
  constructor
  · rintro (rfl|⟨s,m,h,l⟩)
    · exact ⟨Or.inl rfl,seed⟩
    · exact ⟨.inr ⟨s,m,h⟩,by omega⟩
  · rintro ⟨rfl|⟨s,m,h⟩,l⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨s,m,h,by omega⟩

theorem at_legal (k : Kernel g p) (le : n ≤ g.input.size) (lt : i < n)
    (hit : t ∈ k.limited n i) : (g.stopAt n).Allowed i t := by
  obtain ⟨mem,fit⟩ := (k.at_eq lt).mp hit
  refine (Graph.allowed_at le).mpr ⟨?_,fit⟩
  rcases List.mem_cons.mp mem with rfl | later
  · exact Graph.seed_ok (by omega)
  obtain ⟨s,source,valid⟩ := List.mem_flatMap.mp later
  cases t with
  | lit => exact False.elim (Span.no_literal valid)
  | copy =>
    obtain ⟨rfl,l,h⟩ := Span.mem.mp valid
    exact k.legal _ _ source _ l h

def relaxAt (k : Kernel g p) (f : Values) (n i : Nat) (prev : Node) (s : Span) :=
  relax (g := g) k.cost f i prev (s.clip (n-i))

def chooseAt (k : Kernel g p) (n : Nat) (f : Values) (i : Nat) :=
  (k.rows i).foldl (k.relaxAt f n i) (initialNode (offer p f i) (g.seed i))

theorem reduceAt (k : Kernel g p) (f : Values) (n i : Nat)
    (ss : List Span) (h : ss ⊆ k.rows i) (prev : Node) :
    ss.foldl (k.relaxAt f n i) prev =
      (ss.flatMap (fun s => (s.clip (n-i)).tokens)).foldl (takeBest (offer p f i)) prev := by
  induction ss generalizing prev with
  | nil => rfl
  | cons s ss ih =>
    have eq := scan_eq (g := g) (i := i) k.cost f s.distance s.lo prev (min s.hi (n-i)+1-s.lo)
      (fun r l u => k.legal i s (h List.mem_cons_self) r l (by omega))
    rw [List.foldl_cons,relaxAt,relax,Span.clip]
    dsimp only
    rw [eq,ih (fun _ m => h (List.mem_cons_of_mem _ m)),List.flatMap_cons,List.foldl_append]
    rfl

theorem localAt (k : Kernel g p) (le : n ≤ g.input.size) (lt : i < n) (f : Values) :
    Local (g.stopAt n) p f i (k.chooseAt n f i) := by
  rw [chooseAt,k.reduceAt _ _ _ _ (fun _ m => m)]
  obtain ⟨mem,eq,low⟩ := choose_min (offer p f i) (g.seed i) (k.listAt n i)
  refine ⟨k.at_legal le lt mem,eq,?_⟩
  intro t legal
  obtain ⟨valid,fit⟩ := (Graph.allowed_at le).mp legal
  obtain ⟨u,hit,same,price⟩ := k.sameEnd valid
  have inside := (k.at_eq (t := u) lt).mpr ⟨hit,same.symm ▸ fit⟩
  have cheaper : offer p f i u ≤ offer p f i t := by
    rw [offer,offer,same];exact Nat.add_le_add_right price _
  exact Nat.le_trans (low _ inside) cheaper

end Bellman.Kernel
end RCompress.LZ
