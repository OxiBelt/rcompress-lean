import RCompress.Formats.Zstd.GroupStream
import RCompress.Cost.IndexedBill

namespace RCompress.Zstd.Group
open DP RCompress.Zstd.Seq

/-- Four candidate values are tested for each live label before
    filtering out invalid aliases. Duplicate history slots count. -/
def audit (row : Row) (spent : Nat) : List Request → Row × Nat
  | [] => (row,spent)
  | q :: qs =>
    let price := if qs = [] then Nat.log2 else firstPrice
    audit (advance price row q) (spent+4*row.labels.length) qs

theorem audit_ok (row : Row) (ds : List Request) (prior : Nat) (ok : Coherent row) :
    (audit row prior ds).1 = weighted row ds ∧
    (audit row prior ds).2 ≤ prior + 20*ds.length := by
  induction ds generalizing row prior with
  | nil => simp [audit,weighted]
  | cons q qs ih =>
    have le := ok.1
    let price := if qs = [] then Nat.log2 else firstPrice
    obtain ⟨same,remaining⟩ := ih (advance price row q) (prior+4*row.labels.length)
      (advance_coherent ..)
    rw [audit,weighted,List.length_cons]
    exact ⟨same,Nat.le_trans remaining (by omega)⟩

def checks (r : Repeats) (qs : List Sequence) :=
  match requests r qs with
  | some (ds,_) => (audit (start r) 0 ds).2
  | none => 0

theorem checks_bound {c : Context} {r t : Repeats} {h a xs : Bytes} {qs : List Sequence}
    (run : Executes c r h a qs xs t) :
    checks r qs ≤ 20*qs.length ∧ 3*checks r qs ≤ 20*(xs.length - a.length) := by
  obtain ⟨ds,req,real⟩ := run.erase
  have eq : qs.length = ds.length := by simpa using real.length
  have total := count run
  have bound := (audit_ok _ ds 0 (start_coherent r)).2
  simp only [checks,req]
  omega

theorem greedy_cost (slots depth : Nat) (xs : Bytes) :
    let g := LZ.Graph.indexed limits xs.toArray slots depth
    let ts := (greedy slots depth).tokens xs
    let work := g.measure 0 ts
    work.visits + work.guarded ≤ depth * (xs.length + 4*ts.length) := by
  intro g ts
  have order : g.Ordered := LZ.Graph.order _ _ _ _
  have run : g.Picks 0 ts := LZ.Graph.picks_greedy order _
  obtain ⟨_,visits,compare,bound⟩ := run.cost
  dsimp only
  rw [LZ.Graph.measure_eq]
  change (g.accounting 0 ts).visits ≤ depth * ts.length at visits
  have second := Nat.le_trans compare bound
  have eq : g.input.size = xs.length := List.size_toArray ..
  rw [eq,Nat.sub_zero,show g.extra = 3 by rfl] at second
  refine Nat.le_trans (Nat.add_le_add visits second) ?_
  rw [show g.depth = depth by rfl,← Nat.mul_add]
  exact Nat.mul_le_mul_left _ (by omega)

/-- Each objective is minimized. Ties retain all matching named plans. -/
structure Metrics where
  bytes : Nat
  search : Nat
  tests : Nat
  waves : Nat
  delay : Nat
  cells : Nat
  deriving DecidableEq, Repr, Inhabited

def Metrics.le (a b : Metrics) := a.bytes ≤ b.bytes ∧ a.search ≤ b.search ∧
  a.tests ≤ b.tests ∧ a.waves ≤ b.waves ∧ a.delay ≤ b.delay ∧ a.cells ≤ b.cells

instance (a b : Metrics) : Decidable (a.le b) := by unfold Metrics.le;infer_instance

def survives (xs : List Metrics) (m : Metrics) :=
  xs.all fun a => decide (a.le m → a = m)

theorem survives_iff {xs : List Metrics} {m : Metrics} (member : m ∈ xs) :
    survives xs m = true ↔ m ∈ xs ∧ ∀ a ∈ xs, a.le m → a = m := by
  simp only [survives,List.all_eq_true,decide_eq_true_eq,member,true_and]

end RCompress.Zstd.Group
