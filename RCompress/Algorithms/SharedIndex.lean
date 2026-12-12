import RCompress.Algorithms.SharedFocus

namespace RCompress.Shared.Routing
open Brotli

abbrev Index := Array Row

/-- Dispatch for fixed word lengths from 4 through 31. -/
def build (ds : List Dictionary) : Index := ((List.range 28).map fun k => row (k+4) ds).toArray

theorem size (ds : List Dictionary) : (build ds).size = 28 := by simp [build]

theorem slots (ds : List Dictionary) :
    (((build ds).toList.map Array.size).sum) = 28*ds.length := by
  have each (l : List Nat) :
      ((l.map fun k => row (k+4) ds).map Array.size).sum = l.length*ds.length := by
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.map_cons,List.map_cons,List.sum_cons,row_size,ih,List.length_cons,Nat.succ_mul,
        Nat.add_comm]
  rw [build,List.toList_toArray,each,List.length_range]

theorem row_at (ds : List Dictionary) {n : Nat} (lo : 4 ≤ n) (hi : n ≤ 31) :
    (build ds)[n-4]? = some (row n ds) := by
  rw [build,List.getElem?_toArray,List.getElem?_map,List.getElem?_range (by omega)]
  simp [Nat.sub_add_cancel lo]

def choice (s : Sources) (ctx : Nat) : Option (Option Nat) :=
  match s.contexts with
  | none => some none
  | some a => a[ctx]?.map some

def resolve (s : Sources) (index : Index) (n ctx id : Nat) : Option Bytes := do
  let r ← index[n-4]?
  let preferred ← choice s ctx
  (probe n r preferred id).value

theorem resolve_eq {s : Sources} (cap : s.staticLists.length ≤ 64)
    {n : Nat} (lo : 4 ≤ n) (hi : n ≤ 31) (ctx id : Nat) :
    resolve s (build s.staticLists) n ctx id =
      (s.order ctx).bind fun ds => lookup n ds id := by
  simp only [resolve,row_at _ lo hi,Option.bind_eq_bind,Option.bind_some,choice,Sources.order]
  cases s.contexts with
  | none => exact root n cap _
  | some a =>
    dsimp only
    cases a[ctx]? with
    | none => rfl
    | some i =>
      simp only [Option.map_some,Option.bind_some,probe_eq _ cap]
      cases s.staticLists[i]? <;> rfl

theorem resolve_iff {s : Sources} (cap : s.staticLists.length ≤ 64)
    {n : Nat} (lo : 4 ≤ n) (hi : n ≤ 31) (ctx id : Nat) (out : Bytes) :
    resolve s (build s.staticLists) n ctx id = some out ↔
      ∃ ds, s.order ctx = some ds ∧ Static n ds id out := by
  rw [resolve_eq cap lo hi,Option.bind_eq_some_iff]
  simp only [lookup_iff]

def indexedCopy (index : Index) (e : Environment) (h : History) (v : Reference)
    (k : Nat) : Option History :=
  let start := h.available e.window + e.sources.lz.size
  if v.distance ≤ start then copy e h v k
  else if 4 ≤ v.length ∧ v.length ≤ 31 then do
    let out ← resolve e.sources index v.length v.context (v.distance-start-1)
    if out.length ≤ k then some (h.put out) else none
  else none

theorem indexedCopy_eq {e : Environment} (cap : e.sources.staticLists.length ≤ 64)
    (h : History) (v : Reference) (k : Nat) :
    indexedCopy (build e.sources.staticLists) e h v k = copy e h v k := by
  simp only [indexedCopy]
  split
  · rfl
  next beyond =>
    have pos : v.distance ≠ 0 := by omega
    rw [copy]
    simp only [pos,↓reduceIte,beyond]
    split
    next range =>
      rw [resolve_eq cap range.1 range.2]
      simp only [Option.bind_eq_bind,Option.bind_assoc,Nat.sub_sub,Option.pure_def]
    next => rfl

def issue (index : Index) (e : Environment) (h : History) (k : Nat) (op : Instruction) :=
  let after := h.put op.literals
  match op.reference with
  | none => some after
  | some ref => indexedCopy index e after ref (k-op.literals.length)

theorem issue_eq {e : Environment} (cap : e.sources.staticLists.length ≤ 64) :
    issue (build e.sources.staticLists) e = Brotli.issue e := by
  funext h k op
  simp only [issue,Brotli.issue,indexedCopy_eq cap]
  rfl

theorem compiled {large : Bool} {f : File} (ok : f.Valid large) (s : Standard) :
    (f.compile s).staticLists.length ≤ 64 := by
  simp only [File.compile,Tables.dictionaries,List.length_map]
  exact (Bindings.resolved ok.2.2.2).2.1

theorem resources {large : Bool} {f : File} (ok : f.Valid large) (s : Standard) (n : Nat) :
    let ds := (f.compile s).staticLists
    ((build ds).toList.map Array.size).sum ≤ 1792 ∧ mass n ds < 2^29 := by
  have size := compiled ok s
  have bound := limit n (ds := (f.compile s).staticLists) (fun _ mem => Tables.well ok.2 mem)
  dsimp only
  rw [slots]
  omega

end RCompress.Shared.Routing
