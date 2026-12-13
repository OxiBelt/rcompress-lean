import RCompress.Algorithms.AdlerBatch
import RCompress.Experiments.HazardSmall
import RCompress.Cost.BatchMinimum
import RCompress.Cost.StageBudget
import RCompress.Algorithms.Demand.DemandBoth

open RCompress LZ LZ.Demand

namespace HazardStudy

def separate (cap slots : Nat) (q : Query) :=
  let cells := (q.needs cap).map (· % slots)
  cells.eraseDups.length == cells.length

def clean (cap slots : Nat) (qs : List Query) : Bool := Id.run do
  let mut busy : List Nat := []
  let mut b := 0
  for q in qs do
    if q.base != b then
      busy := []
      b := q.base
    unless separate cap slots q do return false
    for i in q.needs cap do
      if busy.contains (i%slots) then return false
    busy := finish q%slots :: busy
  return true

def oversub (h : Bytes) (n slots : Nat) (script : Script) :=
  ((Wheel.bank Adler.Pair (slots-1)).summarize Adler.planner (noRestore Adler.start)
    Adler.start (Wheel.new _ Adler.start) h n script).adler

def expand (h : Bytes) (ts : List Token) : Bytes := Id.run do
  let mut a := h.toArray
  for t in ts do
    match t with
    | .lit b => a := a.push b
    | .copy d n => for _ in [:n] do a := a.push a[a.size-d]!
  return (a.extract h.length a.size).toList

def trace (w l d n : Nat) (h : Bytes) : IO (Nat × Nat × Nat) := do
  let ts := Hazard.twin d n
  let limits := Limits.mk w 3 l
  let output := expand h ts
  let expected := Adler.checksum output
  let some (m,s) := prepare limits 0 h.length (n+3) ts | throw <| IO.userError "plan"
  let tight := oversub h m (w+l) s
  let right := oversub h m (w+l+1) s
  let some deferred := phased limits Adler.planner (noRestore Adler.start) Adler.start h (n+3) ts
    | throw <| IO.userError "batch"
  unless right == expected && deferred.adler == expected do throw <| IO.userError "digest"
  return (expected,tight,right)

def oracle : IO Unit := do
  let mut tested := 0
  let mut failed := 0
  let mut pairs := 0
  for w in [3:15] do
    for l in [3:15] do
      for cap in [0,2,4] do
        let mut nearest := 0
        let mut snapshot := 0
        for slots in [1:w+l+2] do
          let mut good := true
          let mut isolated := true
          for d in [1:w+1] do
            for n in [3:l+1] do
              let t := Hazard.twin d n
              let s := solve cap d t (last (d+n+3))
              unless s.plan == Hazard.jobs d n do throw <| IO.userError "trace"
              if !clean cap slots s.plan then good := false
              if !s.plan.all (separate cap slots) then isolated := false
              tested := tested+1
          if good && nearest == 0 then nearest := slots
          if isolated && snapshot == 0 then snapshot := slots
        unless nearest == w+l+1 && snapshot == w+1 do throw <| IO.userError "minimum"
      let h := List.replicate w 0
      let (expected,tight,_) ← trace w l w l h
      if expected != tight then failed := failed+1
      pairs := pairs+1
  IO.println s!"{tested} placement comparisons, {failed} wrong small rings across {pairs} models"

def examples : IO Unit := do
  IO.println "window,length,history_byte,slots_short,actual_short,required_digest"
  for (w,l) in [(3,3),(4,3),(16,16),(32768,258)] do
    for x in [0,1,17,255] do
      let h := List.replicate w (UInt8.ofNat x)
      let (expected,tight,_) ← trace w l w l h
      IO.println s!"{w},{l},{x},{w+l},{tight},{expected}"

end HazardStudy

def main (args : List String) : IO Unit := do
  match args with
  | ["--oracle"] => HazardStudy.oracle
  | ["--examples"] => HazardStudy.examples
  | _ => throw <| IO.userError "HazardStudy --oracle | --examples"
