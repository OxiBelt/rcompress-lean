import RCompress.Algorithms.JoinTable

namespace RCompress.Deflate.Splice.Align

def Feasible (r : Dynamic.Rule) (xs : List Chunk) (p : Nat) (m : Metric) :=
  ∃ ps v, Plan r free p xs ps v ∧ m = metric p v

def Efficient (r : Dynamic.Rule) (xs : List Chunk) (p : Nat) (m : Metric) :=
  Feasible r xs p m ∧ ∀ m', Feasible r xs p m' → m'.le m → m' = m

variable {r : Dynamic.Rule} {xs : List Chunk} {p w : Nat} {ys : Bytes} {q : Quote} {m : Metric}

theorem realize (mem : q ∈ routes xs p) :
    ∃ ps v, play p xs q.commands = some (ps,v) ∧ q.score = metric p v :=
  admitted (((accurate _).covers (residue p)).sub mem)

theorem achievable (r : Dynamic.Rule) (mem : q ∈ routes xs p) : Feasible r xs p q.score := by
  obtain ⟨_,_,hit,price⟩ := realize mem
  exact ⟨_,_,(checked r hit).loosen,price⟩

theorem all (old : Feasible r xs p m) : ∃ q ∈ routes xs p, q.score.le m := by
  obtain ⟨_,v,plan,rfl⟩ := old
  obtain ⟨_,u,path,price⟩ := form plan
  obtain ⟨x,listed,shape⟩ := (oracle r p xs (metric p u)).mp ⟨_,_,path,rfl⟩
  obtain ⟨y,member,small⟩ := ((accurate _).covers (residue p)).all x listed
  refine ⟨y,member,small.trans ?_⟩
  rw [← shape]
  unfold Bill.noWorse at price
  simp only [Metric.le,metric,ceiling];omega

theorem antichain {us : List Quote} (pair : us.Pairwise Apart) {x y : Quote}
    (l : x ∈ us) (h : y ∈ us) (le : x.score.le y.score) : x = y := by
  induction us with
  | nil => contradiction
  | cons z zs ih =>
    obtain ⟨fresh,tail⟩ := List.pairwise_cons.mp pair
    rcases List.mem_cons.mp l with rfl|left <;> rcases List.mem_cons.mp h with eq|right
    · exact eq.symm
    · exact False.elim ((fresh _ right).1 le)
    · subst y;exact False.elim ((fresh _ left).2 le)
    · exact ih tail left right

/-- A single emitted representative per distinct minimal price,
    even when the specification admits unbounded filler counts. -/
theorem optimal : (∃ q ∈ routes xs p, q.score = m) ↔ Efficient r xs p m := by
  constructor
  · rintro ⟨q,mem,rfl⟩
    refine ⟨achievable r mem,?_⟩
    intro x alt cheap
    obtain ⟨y,other,paid⟩ := all alt
    have same := antichain ((accurate (xs.map prepare)).apart (residue p)) other mem
      (paid.trans cheap)
    subst y;exact cheap.eq paid
  · rintro ⟨valid,minimal⟩
    obtain ⟨x,mem,le⟩ := all valid
    exact ⟨x,mem,minimal x.score (achievable r mem) le⟩

theorem unique {x y : Quote} (l : x ∈ routes xs p) (h : y ∈ routes xs p)
    (eq : x.score = y.score) : x = y :=
  antichain ((accurate (xs.map prepare)).apart (residue p)) l h (by rw [eq];exact .refl _)

def send (xs : List Chunk) (q : Quote) :=
  (play 0 xs q.commands).map fun path => output path.1

theorem paid (src : Sources r w xs ys) (live : xs ≠ []) (choice : q ∈ routes xs) :
    ∃ bs, send xs q = some bs ∧ Stream r w [] ys bs ∧ bs.length = q.score.bytes := by
  obtain ⟨out,v,found,fee⟩ := realize choice
  obtain ⟨valid,le⟩ := (checked r found).raw src live
  exact ⟨_,by rw [send,found];rfl,valid,by rw [le,fee];rfl⟩

end RCompress.Deflate.Splice.Align
