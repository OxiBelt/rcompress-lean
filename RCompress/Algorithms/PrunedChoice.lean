import RCompress.Algorithms.FastPhase
import RCompress.Algorithms.SparsePolicy

namespace RCompress.Zstd.FSE.Sparse.Frontier
open Wire Huffman Literals

def options (ws : List Nat) : List Plan :=
  let plain := if ws.length ≤ 128 then [Plan.direct] else []
  let events := wants ws
  let coded := [5,6].filterMap fun d => (best d events).map (Plan.coded d)
  plain ++ if 2 ≤ ws.length then coded else []

def select (ws : List Nat) := ((options ws).minOn? (Plan.price ws)).getD .direct
def send (ws : List Nat) := Plan.write ws (select ws)

variable {ws ls : List Nat} {d v : Nat} {a : Label} {p : Plan}

theorem plain : Plan.direct ∈ options ws ↔ ws.length ≤ 128 := by
  rw [options,List.mem_append]
  split <;> split <;> simp [List.mem_filterMap, *]

theorem coded : Plan.coded d a ∈ options ws ↔
    2 ≤ ws.length ∧ (5 ≤ d ∧ d ≤ 6) ∧ answer d (wants ws) = some a := by
  have log : d ∈ [5,6] ↔ 5 ≤ d ∧ d ≤ 6 := by simp;omega
  rw [options,List.mem_append]
  have no : Plan.coded d a ∉ (if ws.length ≤ 128 then [.direct] else []) := by split <;> simp
  rw [or_iff_right no]
  split
  next long =>
    rw [and_iff_right long,List.mem_filterMap,← log]
    constructor
    · rintro ⟨_,mem,hit⟩
      obtain ⟨_,found,eq⟩ := Option.map_eq_some_iff.mp hit
      cases eq;rw [best_eq] at found;exact ⟨mem,found⟩
    · rintro ⟨mem,hit⟩;exact ⟨_,mem,by rw [best_eq,hit];rfl⟩
  next => simp [*]

theorem substitute (seen : p ∈ menu true ws) :
    ∃ q ∈ options ws, Plan.price ws q ≤ Plan.price ws p := by
  cases p with
  | direct => exact ⟨_,plain.mpr (direct_mem.mp seen),Nat.le_refl _⟩
  | coded d a =>
    obtain ⟨len,scope,hit⟩ := coded_mem.mp seen
    obtain ⟨valid,eq⟩ := train_sound hit
    obtain ⟨b,best,charge⟩ := optimal valid
    exact ⟨_,coded.mpr ⟨len,scope,best⟩,
      Nat.le_trans charge (Nat.le_of_eq (congrArg (Label.price d) eq).symm)⟩

theorem chosen (ok : Complete ws ls v) :
    select ws ∈ options ws ∧ Plan.price ws (select ws) ≤ Plan.price ws (choose true ws) := by
  obtain ⟨_,mem,le⟩ := substitute (bounded true ok).1
  rw [select,List.minOn?_eq_some_minOn (List.ne_nil_of_mem mem),Option.getD_some]
  exact ⟨List.minOn_mem,Nat.le_trans (List.apply_minOn_le_of_mem mem) le⟩

theorem legal (ok : Complete ws ls v) (seen : p ∈ options ws) (room : Plan.price ws p < 128) :
    Rival ws (Plan.write ws p) ∧ (Plan.write ws p).length = 1+Plan.price ws p := by
  cases p with
  | direct => exact emit (precise := true) ok (direct_mem.mpr (plain.mp seen)) room
  | coded d a =>
    obtain ⟨long,scope,hit⟩ := coded.mp seen
    obtain ⟨valid,eq⟩ := feasible hit
    have price : a.price d = bytes d (wants ws) a.tags := congrArg (Label.price d) eq
    rw [Plan.price,price] at room
    obtain ⟨_,got,_,len⟩ := written valid scope (Dyadic.mass_limit ok).1 long ok.2.2.1 room
    rw [Plan.write,got,Option.getD_some,Plan.price,price]
    exact ⟨compressed valid scope ok.2.2.1 got,len⟩

theorem result (ok : Complete ws ls v) :
    Rival ws (send ws) ∧ (send ws).length = (Sparse.send true ws).length ∧
      (send ws).length = 1+Plan.price ws (select ws) := by
  obtain ⟨mem,le⟩ := chosen ok
  have cap : Plan.price ws (choose true ws) ≤ 107 := (bounded true ok).2
  obtain ⟨valid,sz⟩ := legal ok mem (by omega)
  have lo := Sparse.optimal true ok valid
  have hi := (Sparse.sound true ok).2
  refine ⟨valid,?_,sz⟩
  rw [send,sz,hi]
  simp only [↓reduceIte,Nat.add_zero] at lo
  omega

def install (old : Option Book) (xs : Bytes) :=
  let base := Forward.carry old xs
  if Training.varied xs then
    let b := Training.book xs
    let ws := weights b
    let chosen := select ws
    Forward.install b xs (1+Plan.price ws chosen) (fun _ => some (Plan.write ws chosen)) base
  else base

theorem install_eq (old : Option Book) (xs : Bytes) (many : Training.varied xs) :
    install old xs =
    (Proposal.mk (Training.book xs) (some (send (weights (Training.book xs))))).improve xs
      (carry old xs) := by
  rw [install,ite_eq_left many,Forward.carry_eq]
  exact Forward.install_eq _ _ _ _ _ (result (Training.complete many)).2.2.symm

def scheme : Scheme where
  select := install
  valid := by
    intro old xs cap
    by_cases many : Training.varied xs
    · rw [install_eq old xs many]
      have book := Training.complete many
      exact Proposal.improve_ok ⟨_,(result book).1.valid,book⟩ (carry_ok cap old) cap
    · simp only [install,many,Forward.carry_eq]
      exact carry_ok cap old

end RCompress.Zstd.FSE.Sparse.Frontier
