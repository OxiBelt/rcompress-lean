import RCompress.Formats.Deflate.SameMenu
import RCompress.Cost.SplitCost

namespace RCompress.Deflate.Split.Shared

variable {h xs : Bytes} {slots depth width span i j : Nat} {actions : List Reprice.Policy}

theorem identical_options (hit : i ∈ Cut.sources span (Cut.grid width h xs).stop j) :
    let a := Cut.grid width h xs
    let x := index a.data slots depth
    options x a actions span j (shared x a span j) i =
      recipes (family (learned slots depth actions)) a i j := by
  let a := Cut.grid width h xs
  obtain ⟨low,lt⟩ := covers hit
  have eq := same_menu (a.sorted low) (a.sorted (Nat.le_of_lt lt))
    (Cut.Grid.end_ok width h xs j) slots depth actions
  have prev : (Cut.grid width h xs).previous 32768 i =
      history a.data (a.boundary i) := by
    unfold history a
    rw [Cut.history,Cut.Grid.hist]
  change _ = choices (a.part i j)
    (learned slots depth actions ((Cut.grid width h xs).previous 32768 i) (a.part i j))
  rw [prev,Cut.Grid.piece]
  exact eq

theorem same_flat {α β : Type} (l : List α) (f g : α → List β)
    (agree : ∀ i ∈ l, f i = g i) : l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons,List.flatMap_cons,agree _ List.mem_cons_self,
      ih (fun i m => agree i (List.mem_cons_of_mem _ m))]

theorem chart_eq (width span slots depth : Nat) (actions : List Reprice.Policy) (h xs : Bytes) :
    let a := Cut.grid width h xs
    graph (index a.data slots depth) a actions span =
      Split.graph (family (learned slots depth actions)) a span := by
  have ext (u v : Cut.Graph Piece) (sources : u.incoming = v.incoming)
      (same : u.advance = v.advance) : u = v := by
    cases u;cases v;dsimp only at *;subst_vars;rfl
  apply ext
  case same => rfl
  funext j
  let a := Cut.grid width h xs
  let x := index a.data slots depth
  let f := family (learned slots depth actions)
  apply same_flat (Cut.sources span a.stop j)
    (fun i => (options x a actions span j (shared x a span j) i).map (Cut.Edge.mk i))
    (fun i => (recipes f a i j).map (Cut.Edge.mk i))
  intro i hit
  exact congrArg (List.map (Cut.Edge.mk i)) (identical_options (actions := actions)
    (slots := slots) (depth := depth) hit)

theorem label_eq (width span slots depth : Nat) (actions : List Reprice.Policy) (h xs : Bytes) :
    let a := Cut.grid width h xs
    solve a slots depth span actions = plan (family (learned slots depth actions)) a span :=
  congrArg (fun g => Cut.solve g (Cut.grid width h xs).stop)
    (chart_eq width span slots depth actions h xs)

theorem identical (slots depth width span : Nat) (actions : List Reprice.Policy) (h xs : Bytes) :
    compress slots depth width span actions h xs =
      Split.compress (learned slots depth actions) width span h xs :=
  congrArg (pick xs) (label_eq width span slots depth actions h xs)

theorem baseline (slots depth width span : Nat) (actions : List Reprice.Policy) (h xs : Bytes) :
    (compress slots depth width span actions h xs).length ≤
      (Reprice.compress slots depth actions (LZ.retain 32768 h) xs).length := by
  rw [identical];exact no_regression ..

theorem deeper {v : Nat} (le : span ≤ v) (slots depth width : Nat)
    (actions : List Reprice.Policy) (h xs : Bytes) :
    (compress slots depth width v actions h xs).length ≤
      (compress slots depth width span actions h xs).length := by
  rw [identical,identical];exact more le _ _ _ _

end RCompress.Deflate.Split.Shared
