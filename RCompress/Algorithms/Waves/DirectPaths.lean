import RCompress.Algorithms.Waves.DirectAssignments
import RCompress.Algorithms.CandidateGraph

namespace RCompress.LZ.Wave.Joint

/-- All viable suffix rows at position i. Entries with a rejected
    final coding state remain relevant inside the graph. -/
def Viable {σ τ : Type} (g : Tariff σ τ) (a : Graph) (w cap i : Nat) :=
  Admissible g (a.Route i) w cap

def fits (cap : Nat) : Token → Bool
  | .lit _ => true
  | .copy d _ => decide (d ≤ cap)

theorem split_history {cap : Nat} {t : Token} {ts : List Token} :
    Rebase.required (t::ts) ≤ cap ↔ fits cap t ∧ Rebase.required ts ≤ cap := by
  cases t <;> simp [Rebase.required,fits,Nat.max_le]

variable {σ τ : Type} {g : Tariff σ τ} {a : Graph} {w cap i : Nat} {x : Row σ τ}

theorem sound (a : Graph) (i : Nat) :
    Sound (a.Route i) a.limits (before a.input i) (remaining a.input i) :=
  fun _ route => Graph.legal_route route

theorem Viable.good (ok : Viable g a w cap i x) (wide : 0 < w) :
    Direct.Back.Good w x.back := by
  rw [ok.2.2.2]
  exact Direct.Back.holds (Direct.Back.initial wide) _ _

theorem base (atEnd : a.input.size ≤ i) :
    Viable g a w cap i (Row.empty g) := ⟨atEnd,Nat.zero_le _,.empty,rfl⟩

theorem done (atEnd : a.input.size ≤ i) (ok : Viable g a w cap i x) :
    x = Row.empty g := by
  obtain ⟨ts,code,z⟩ := x
  obtain ⟨route,_,state,eq⟩ := ok
  change a.Route i ts at route
  cases ts with
  | nil =>
    change g.Encodes [] code at state
    obtain rfl := Tariff.nil.mp state
    cases eq
    rfl
  | cons t ts =>
    have span := route.1.1.move
    omega

theorem next {t : Token} {o : Offer σ τ} (edge : a.Allowed i t)
    (room : fits cap t) (ok : Viable g a w cap (i+t.size) x)
    (hit : o ∈ g.offers t x.code.state) :
    Viable g a w cap i (Row.prepend w cap t x o) := by
  refine ⟨⟨edge,ok.1⟩,split_history.mpr ⟨room,ok.2.1⟩,.cons ok.2.2.1 hit,?_⟩
  simp only [Row.prepend,ok.2.2.2,Direct.Back.priceOf,Direct.Back.extend,List.foldr_cons]

theorem unfoldRow (live : i < a.input.size) (ok : Viable g a w cap i x) :
    ∃ t, a.Allowed i t ∧ fits cap t ∧ ∃ y, Viable g a w cap (i+t.size) y ∧
      ∃ o ∈ g.offers t y.code.state, Row.prepend w cap t y o = x := by
  obtain ⟨ts,code,z⟩ := x
  change Admissible g (a.Route i) w cap _ at ok
  obtain ⟨route,room,state,same⟩ := ok
  change a.Route i ts at route
  cases ts with
  | nil => exact (Nat.not_le_of_gt live route).elim
  | cons t ts =>
    have ⟨first,tail⟩ := split_history.mp room
    obtain ⟨old,yes,o,mem,rfl⟩ := Tariff.cons.mp state
    let y : Row σ τ := ⟨ts,old,Direct.Back.priceOf w cap ts⟩
    refine ⟨t,route.1,first,y,⟨route.2,tail,yes,rfl⟩,o,mem,?_⟩
    cases same;rfl

end RCompress.LZ.Wave.Joint

namespace RCompress.LZ.Wave.Joint

def routed (a : Graph) (i : Nat) : List Token → Bool
  | [] => decide (a.input.size ≤ i)
  | t::ts => (a.edges i).any (fun x => decide (x = t)) && routed a (i+t.size) ts

theorem routed_iff {a : Graph} {i : Nat} {ts : List Token} :
    routed a i ts ↔ a.Route i ts := by
  induction ts generalizing i with
  | nil => rw [routed,decide_eq_true_eq,Graph.Route]
  | cons t ts ih =>
    simp only [routed,Bool.and_eq_true,List.any_eq_true,decide_eq_true_eq,exists_eq_right,Graph.edges_iff,ih,Graph.Route]

def paths (a : Graph) (i : Nat) :=
  (LZ.enumerate a.limits (before a.input i) (remaining a.input i)).filter (routed a i)

theorem paths_iff {a : Graph} {i : Nat} {ts : List Token} : ts ∈ paths a i ↔ a.Route i ts := by
  rw [paths,List.mem_filter,LZ.mem_enumerate,routed_iff]
  exact and_iff_right_of_imp (sound a i ts)

end RCompress.LZ.Wave.Joint
