import RCompress.Formats.Shared.Search.Trade.StandardCharges

namespace RCompress.Shared.Search.Trade
open Brotli Share

namespace Frozen
open Length

/-- An explicit data boundary prevents a partially applied Lean
    function from postponing table construction until every query. -/
inductive Core where
  | direct (b : Bank) (f : Family) (rs : List Row)
  | indexed (p : Plan)

def Core.ask : Core → Bytes → Option Nat
  | .direct b f rs => product b f rs
  | .indexed p => p.run

inductive Entry where
  | constant (fixed : Bytes) (answer : Option Nat)
  | live (size : Nat) (lead trail : Bytes) (key : Core)

def Entry.ask (e : Entry) (size : Nat) (out : Bytes) :=
  match e with
  | .constant fixed answer => if out = fixed then answer else none
  | .live m lead trail key => if size = m then (peel lead trail out).bind key.ask else none

def prepareCore (b : Bank) (j : Job) (dir : WordTable) : Path → Core
  | .scan => .direct b j.shape.family j.rows
  | .post => .indexed (.words b j.shape.family (ranks j.rows))
  | .project => .indexed (.transforms b.size dir j.shape.family j.rows)

def prepare (b : Bank) (n : Nat) (j : Job) (p : Path) (dir : WordTable) : Entry :=
  if j.shape.family.extent n = 0 then
    .constant (j.shape.lead ++ j.shape.trail) (collapsed b.size j.rows)
  else .live (j.shape.extent n) j.shape.lead j.shape.trail (prepareCore b j dir p)

theorem coreEq (b : Bank) (j : Job) (dir : WordTable) (p : Path) :
    (prepareCore b j dir p).ask = Path.compile b j dir p := by cases p <;> rfl

theorem entryEq (b : Bank) (n : Nat) (j : Job) (p : Path) (dir : WordTable) :
    (prepare b n j p dir).ask = stage b n j p dir := by
  funext m out
  rw [prepare,stage]
  split
  · rfl
  next =>
    simp only [Entry.ask,coreEq]

def batchFor (b : Bank) (n : Nat) (choose : Selection) (js : List Job) (f : Family) :=
  let here := members js f
  let dir := shared b n f choose here
  here.map fun j => prepare b n j (choose j) dir

theorem batchEq (b : Bank) (n : Nat) (choose : Selection) (js : List Job) (f : Family) :
    (batchFor b n choose js f).map Entry.ask = batch b n choose js f := by
  simp [batchFor,batch,List.map_map,Function.comp_def,entryEq]

def install (b : Bank) (n : Nat) (js : List Job) (choose : Selection) : List Entry :=
  (families js).flatMap (batchFor b n choose js)

theorem installed (b : Bank) (n : Nat) (js : List Job) (choose : Selection) :
    (install b n js choose).map Entry.ask = groupPlan b n js choose := by
  rw [install,groupPlan,List.map_flatMap]
  congr 1
  funext f
  exact batchEq ..

def evaluate (es : List Entry) (out : Bytes) :=
  let n := out.length
  reduce es fun e => e.ask n out

theorem exactQuery (b : Bank) (n : Nat) (js : List Job) (choose : Selection) (out : Bytes) :
    evaluate (install b n js choose) out = execute (groupPlan b n js choose) out := by
  rw [← installed,execute,evaluate,reduce,reduce,List.foldl_map]

end Frozen

end RCompress.Shared.Search.Trade
