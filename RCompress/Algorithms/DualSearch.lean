import RCompress.Algorithms.DualGate

namespace RCompress.Brotli.Write.Train.Prune
open PrefixCode

def trial (m : Run.Dual.Mode) (hist : List Nat) (e : Entry) (ws : List Nat) : Entry :=
  let data := PM.pathCost hist ws
  let need := e.total - data
  if need ≤ floor hist.length then e
  else if need ≤ (Run.Dual.assess m hist.length need ws).1 then e
  else match assign hist.length ws with
    | some b => if b.bits.length + data < e.total then ⟨b,data⟩ else e
    | none => e

theorem reuse (m : Run.Dual.Mode) (hist : List Nat) (e : Entry) (ws : List Nat) :
    trial m hist e ws = improve m hist e ws := by
  by_cases cheap : e.total - PM.pathCost hist ws ≤ floor hist.length
  · simp only [trial,improve,screen,cheap,↓reduceIte]
  have nz : ¬ e.total ≤ floor hist.length + PM.pathCost hist ws := by omega
  simp only [trial,improve,screen,cheap,↓reduceIte,decide_eq_true_eq,update,reject,nz]
  split
  · rfl
  · unfold quote;cases assign hist.length ws <;> rfl

def select (m : Run.Dual.Mode) (hist : List Nat) : List (List Nat) → Option Entry
  | [] => none
  | w::ws => do
    let seed ← quote hist w
    return ws.foldl (trial m hist) seed

def search (m : Run.Dual.Mode) (budget n : Nat) (xs : List Nat) :=
  if Uniform xs then some (Entry.mk (.singleton n (xs.headD 0)) 0)
  else
    let hist := histogram n xs
    select m hist (Extension.rows hist budget)

def encode (m : Run.Dual.Mode) (budget : Nat) (xs : Bytes) : Bytes :=
  if fits xs then
    let e := compareFlat xs ((search m budget 256 (symbols xs)).getD (flat xs))
    if prediction xs.length e < storedSize xs.length then packed e.book xs
    else directStore xs
  else directStore xs

variable {n : Nat} {events : List Nat} {rows : List (List Nat)}

theorem same_walk (m : Run.Dual.Mode) (valid : ∀ w ∈ rows, Model n events w) (e : Entry) :
    rows.foldl (trial m (histogram n events)) e = rows.foldl (update (histogram n events)) e := by
  induction rows generalizing e with
  | nil => rfl
  | cons w rows ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp valid
    rw [List.foldl_cons,List.foldl_cons,reuse,same m head,ih tail]

theorem same_search (m : Run.Dual.Mode) (budget : Nat) (src : Source n events) :
    search m budget n events = Extension.search budget n events := by
  rw [search,Extension.search]
  split
  · rfl
  next many =>
    have legal := fun ws (h : ws ∈ Extension.rows (histogram n events) budget) =>
      Extension.all src many h
    dsimp only
    generalize eq : Extension.rows (histogram n events) budget = rows at *
    cases rows with
    | nil => rfl
    | cons w ws =>
      simp only [select,solve,same_walk m (List.forall_mem_cons.mp legal).2]

theorem identical (m : Run.Dual.Mode) (budget : Nat) (xs : Bytes) :
    encode m budget xs = Extension.encode budget xs := by
  simp only [encode,Extension.encode,Extension.select,Extension.result,same_search m budget (input xs)]
  rfl

theorem roundtrip (m : Run.Dual.Mode) (budget : Nat) (s : Standard) {xs : Bytes}
    (room : xs.length ≤ n) : decompress s n (encode m budget xs) = some xs := by
  rw [identical];exact Extension.roundtrip _ _ room

end RCompress.Brotli.Write.Train.Prune
