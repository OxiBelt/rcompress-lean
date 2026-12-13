import RCompress.Formats.Deflate.SharedPolicy

namespace RCompress.Cut.Grid

theorem sorted (a : Grid) {i j : Nat} (le : i ≤ j) : a.boundary i ≤ a.boundary j := by
  have := Nat.mul_le_mul_right a.width le
  unfold boundary endAt;omega

theorem end_ok (w : Nat) (h xs : Bytes) (j : Nat) :
    (grid w h xs).boundary j ≤ (grid w h xs).data.size := by
  simp [grid,boundary,endAt];omega

theorem hist (w : Nat) (h xs : Bytes) (j : Nat) :
    LZ.before (grid w h xs).data ((grid w h xs).boundary j) = h ++ before w xs j := by
  simp [LZ.before,grid,boundary,endAt,List.take_add,before]

theorem piece (a : Grid) (i j : Nat) :
    a.part i j = LZ.segment a.data (a.boundary i) (a.boundary j) := by
  rw [part,Array.toList_extract,List.extract_eq_take_drop];rfl

end RCompress.Cut.Grid

namespace RCompress.Deflate.Split.Shared
open LZ Bellman

def first (span stop j : Nat) := if j = stop then 0 else j-max 1 span

theorem covers {span stop i j : Nat} (source : i ∈ Cut.sources span stop j) :
    first span stop j ≤ i ∧ i < j := by
  rw [Cut.membership] at source;unfold first;split <;> omega

def menu (x : Index) (actions : List Reprice.Policy) (a : Table) (lo i n : Nat) :=
  let ts := suffix a lo n i
  let s := x.optimize i n actions ts
  let parts := [Piece.fixed ts,s.piece]
  if n-i ≤ 65535 then Piece.plain (x.g.input.extract i n).toList :: parts else parts

def options (x : Index) (grid : Cut.Grid) (actions : List Reprice.Policy)
    (span j : Nat) (table : Table) (i : Nat) :=
  menu x actions table (grid.boundary (first span grid.stop j)) (grid.boundary i) (grid.boundary j)

def shared (x : Index) (grid : Cut.Grid) (span j : Nat) :=
  x.primary.slice (grid.boundary (first span grid.stop j)) (grid.boundary j)

def incoming (x : Index) (grid : Cut.Grid) (actions : List Reprice.Policy) (span j : Nat) :=
  let table := shared x grid span j
  (Cut.sources span grid.stop j).flatMap fun i =>
    (options x grid actions span j table i).map (Cut.Edge.mk i)

variable {x : Index} {grid : Cut.Grid} {actions : List Reprice.Policy}
  {span i j n lo : Nat} {e : Cut.Edge Piece} {p : Piece}

theorem present :
    e ∈ incoming x grid actions span j ↔
    e.src ∈ Cut.sources span grid.stop j ∧
    e.piece ∈ options x grid actions span j (shared x grid span j) e.src := by
  cases e;simp [incoming]

def graph (x : Index) (grid : Cut.Grid) (actions : List Reprice.Policy) (span : Nat) :
    Cut.Graph Piece where
  incoming := incoming x grid actions span
  advance := advance
  earlier _ _ h := (covers (present.mp h).1).2
  total j := by
    have ok : options x grid actions span (j+1) (shared x grid span (j+1)) j ≠ [] := by
      simp only [options,menu];split <;> simp
    obtain ⟨p,hit⟩ := List.exists_mem_of_ne_nil _ ok
    exact List.ne_nil_of_mem ((present (e := ⟨j,p⟩)).mpr
      ⟨(Cut.schedule span grid.stop).neighbor j,hit⟩)
  mono := monotone

theorem allowed (ok : x.Inside i n) (le : lo ≤ i)
    (mem : p ∈ menu x actions (x.primary.slice lo n) lo i n) :
    Valid (LZ.before x.g.input i) (x.text i n) p := by
  let ts := suffix (x.primary.slice lo n) lo n i
  have r : x.route i n ts := (x.primary.suffix_ok ok.valid le ok.live).1
  have first : Valid (LZ.before x.g.input i) (x.text i n) (.fixed ts) := ok.expands r
  have other := (Index.solved ok r actions).1.valid ok
  rw [menu] at mem
  split at mem
  next small =>
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl
    · refine ⟨?_,?_⟩
      · rw [Array.toList_extract,List.extract_eq_take_drop];rfl
      · rw [Index.text,segment_size ok.valid];exact small
    · exact first
    · exact other
  next =>
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl
    · exact first
    · exact other

theorem sound (w : Nat) (h xs : Bytes) (same : x.g.input = (Cut.grid w h xs).data) :
    Sound (graph x (Cut.grid w h xs) actions span) h (Cut.before w xs) := by
  refine ⟨by simp [Cut.before],rfl,?_⟩
  intro j e mem
  obtain ⟨source,hit⟩ := present.mp mem
  obtain ⟨lo,lt⟩ := covers source
  let a := Cut.grid w h xs
  have ok : x.Inside (a.boundary e.src) (a.boundary (j+1)) :=
    ⟨a.sorted (Nat.le_of_lt lt),by rw [same];exact Cut.Grid.end_ok ..⟩
  have valid := allowed ok (a.sorted lo) (actions := actions) (p := e.piece) hit
  refine ⟨a.part e.src (j+1),Cut.partition w h xs (Nat.le_of_lt lt),?_⟩
  rw [Index.text,same,Cut.Grid.hist] at valid
  rw [Cut.Grid.piece];exact valid

end RCompress.Deflate.Split.Shared
